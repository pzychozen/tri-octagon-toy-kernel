"""Offline TriOcta Lab. Serve only the application assets and this lab's run folders."""
from datetime import datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote, urlsplit
import argparse
import csv
import gzip
import itertools
import json
import mimetypes
import os
import re
import secrets
import shutil
import subprocess
import sys
import threading
import webbrowser

from catalog import TOOLS, validate, catalog

ROOT=Path(__file__).resolve().parent
WEB=ROOT/"web"
RUNS=ROOT/"runs"
RUNS.mkdir(exist_ok=True)
LOCK=threading.RLock()
TOKEN=secrets.token_urlsafe(24)
active=None
mesh=None


def geometry():
    from kernel_physics.geometry import folded_module, CENTROID
    m=folded_module()
    return dict(vertices=[[float(x-c) for x,c in zip(v,CENTROID)] for v in m.vertices],
                faces=m.faces,edges=m.edges,seams=m.seam_edges,loops=m.boundary_loops)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def finish(job):
    global active
    code=job["process"].wait()
    with LOCK:
        status="cancelled" if job.get("stopping") else ("complete" if code==0 else "failed")
        (job["root"]/"status.txt").write_text(status,encoding="ascii")
        active=None


def start(key,raw):
    global active
    p=validate(key,raw)
    with LOCK:
        if active:
            raise ValueError("Another run is active. Wait for it or stop it first.")
        if key=="persistence":
            from observations import source
            p["source"]=source(RUNS,p["source"]).name
        when=datetime.now()
        path=RUNS/(when.strftime("%Y%m%d-%H%M%S-")+secrets.token_hex(3))
        path.mkdir()
        cfg=dict(key=key,params=p,title=TOOLS[key]["title"],created=when.isoformat(timespec="seconds"),
                 kernel="kernel_torment 0.1.0", shared_state=True)
        if key=="srg":
            cfg.update(kernel="November 2025 SRG transfer",shared_state=False)
        if key=="sims_ensemble":
            cfg.update(kernel="kernel_torment 0.1.0 · paired seeds",shared_state=False)
        if key=="water":
            cfg.update(kernel="November 2025 water ring and restoring control",shared_state=False)
        (path/"config.json").write_text(json.dumps(cfg,ensure_ascii=False,indent=2),encoding="utf-8")
        env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1",OPENBLAS_NUM_THREADS="1",
                 MKL_NUM_THREADS="1",OMP_NUM_THREADS="1")
        with (path/"run.log").open("wb") as log:
            proc=subprocess.Popen([sys.executable,"-B","-u",str(ROOT/"worker.py")],
                                  cwd=path,env=env,stdout=log,stderr=subprocess.STDOUT,
                                  creationflags=getattr(subprocess,"CREATE_NO_WINDOW",0))
        active=dict(process=proc,root=path)
        threading.Thread(target=finish,args=(active,),daemon=True).start()
        return path.name


def stop(rid):
    with LOCK:
        job=active
        if not job or job["root"].name!=rid or job["process"].poll() is not None:
            return
        job["stopping"]=True
        if os.name=="nt":
            subprocess.run(["taskkill","/PID",str(job["process"].pid),"/T","/F"],
                           stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        if job["process"].poll() is None:
            job["process"].terminate()


def folder(name):
    if not re.fullmatch(r"\d{8}-\d{6}-[0-9a-f]{6}",name):
        raise ValueError("Unknown run")
    path=(RUNS/name).resolve()
    if not path.is_dir() or path.parent!=RUNS:
        raise ValueError("Run not found")
    return path


def output(path,rel):
    file=(path/rel).resolve()
    if not file.is_file() or not file.is_relative_to(path) or file.suffix.lower() not in (
            ".txt",".log",".json",".csv",".png",".npz",".pdf",".npy",".svg"):
        raise ValueError("Unknown output")
    return file


def info(path,detail=False):
    with LOCK:
        cfg=read_json(path/"config.json")
        status=path/"status.txt"
        live=active and active["root"]==path
        state=("stopping" if active.get("stopping") else "running") if live else (
            status.read_text(encoding="ascii") if status.is_file() else "interrupted")
    item=dict(id=path.name,status=state,**cfg)
    if detail:
        log=path/"run.log"
        if log.exists():
            with log.open("rb") as f:
                f.seek(max(0,log.stat().st_size-6000))
                item["log"]=f.read().decode("utf-8","replace")
        item["files"]=[] if live else sorted(
            [p.relative_to(path).as_posix() for p in path.rglob("*") if p.is_file() and p.name!="status.txt"],
            key=lambda s:(s.count("/"),s!="summary.csv",s))
    return item


def library():
    items=[]
    for path in sorted(RUNS.iterdir(),reverse=True):
        try:
            items.append(info(folder(path.name)))
        except (ValueError,OSError,KeyError):
            continue
    return items


class Handler(BaseHTTPRequestHandler):
    protocol_version="HTTP/1.1"

    def handle_one_request(self):
        try:
            super().handle_one_request()
        except (ConnectionResetError, ConnectionAbortedError, BrokenPipeError):
            # A browser may exit while the keep-alive connection is idle.
            self.close_connection=True

    def log_message(self,*args):
        pass

    def respond(self,data,code=200):
        body=json.dumps(data,ensure_ascii=False,allow_nan=False,separators=(",",":")).encode()
        compress=len(body)>8192 and "gzip" in [s.strip() for s in self.headers.get("Accept-Encoding","").split(",")]
        if compress:
            body=gzip.compress(body,compresslevel=2)
        self.send_response(code)
        if compress:
            self.send_header("Content-Encoding","gzip")
        self.send_header("Content-Type","application/json; charset=utf-8")
        self.send_header("Cache-Control","no-store")
        self.send_header("Content-Length",str(len(body)))
        self.end_headers()
        for i in range(0,len(body),16384):
            self.wfile.write(body[i:i+16384])

    def file(self,path,download=False):
        with path.open("rb") as f:
            self.send_response(200)
            self.send_header("Content-Type",mimetypes.guess_type(path.name)[0] or "application/octet-stream")
            self.send_header("X-Content-Type-Options","nosniff")
            self.send_header("Content-Security-Policy","default-src 'self'; style-src 'self' 'unsafe-inline'; object-src 'none'; frame-ancestors 'none'")
            self.send_header("Cache-Control","no-store")
            if download:
                self.send_header("Content-Disposition",'attachment; filename="'+path.name+'"')
            self.send_header("Content-Length",str(path.stat().st_size))
            self.end_headers()
            shutil.copyfileobj(f,self.wfile,length=16384)

    def local(self):
        addr="127.0.0.1:"+str(self.server.server_port)
        return self.headers.get("Host")==addr and self.headers.get("Origin","http://"+addr)=="http://"+addr

    def do_GET(self):
        if not self.local():
            return self.send_error(403)
        try:
            name=unquote(urlsplit(self.path).path)[1:] or "index.html"
            if name in ("index.html","app.js","style.css","scene.js","mark.svg","observers.js","observers.css","srg.js","srg.css",
                        "water.js","water.css","sheets.js","sims.js","sims.css","sims-plots.js",
                        "flow.js","flow-math.js","flow-plots.js","flow.css",
                        "time-lab.js","time-math.js","time-worker.js","time-plots.js","time.css",
                        "return.js","return-gates.js","return-flow.js","return-identity.js","return-draw.js","return.css","return-results.json",
                        "focus.js","focus.css","focus-field.js","focus-fit.js","focus-run.js","focus-draw.js",
                        "atlas.js","atlas.css","atlas-view.js","atlas-sources.js","atlas-data.json","atlas-mesh.js",
                        "atlas-papers.js","atlas-desktop.js","atlas-research.js","atlas-srg.js","atlas-cover.js",
                        "ordering.js","order-plots.js","ordering.css",
                        "seeds.js","seed-plots.js","seeds.css",
                        "rhythm.js","rhythm-math.js","rhythm-plots.js",
                        "planar.js","planar-math.js","planar-plots.js",
                        "portal.js","portal-math.js","portal-plots.js","portal-worker.js",
                        "cube.js","cube-math.js","cube-codes.js","cube-plots.js","cube.css",
                        "solids.js","solids-math.js","solids-scene.js","solids.css",
                        "rhombic.html","rhombic.js",
                        "listening.html","listening.js",
                        "recovery.html","recovery.js",
                        "harmonics.js","harmonic-plots.js","harmonic-math.js","inner-gate.js",
                        "gate-trial.js","harmonics.css","harmonics-data.json",
                        "portal-gate.js","portal-gate-math.js","portal-gate-worker.js",
                        "portal-gate-plots.js","portal-gate.css","portal-gate-data.json",
                        "portal-return.js","portal-return-data.json",
                        "portal-panel.js","portal-panel-view.js","portal-panel-data.json",
                        "portal-mirror.js","portal-mirror-data.json",
                        "probe.js","probe-math.js","probe-worker.js","probe-plots.js","probe.css"):
                return self.file(WEB/name)
            if name=="api/dual-planes":
                return self.respond(read_json(ROOT/"data"/"dual_planes.json"))
            if name=="api/order-atlas":
                from ordering import atlas
                return self.respond(atlas())
            if name=="api/optics":
                from observations import optics
                return self.respond(optics())
            if name=="api/init":
                return self.respond(dict(catalog=catalog(),token=TOKEN,mesh=mesh,runs=library()))
            if name=="api/runs":
                return self.respond(library())
            route,_,tail=name.partition("/")
            rid,_,rel=tail.partition("/")
            if route=="job":
                return self.respond(info(folder(rid),True))
            if route=="returns":
                from observations import read_returns, source
                data=read_returns(source(RUNS,folder(rid).name))
                return self.respond(None if data is None else {k:v.tolist() for k,v in data.items()})
            if route in ("files","save","preview"):
                f=output(folder(rid),rel)
                if route=="files" and rel=="srg.json":
                    return self.respond(read_json(f))
                if route=="preview":
                    if f.suffix!=".csv": raise ValueError("CSV required")
                    with f.open(encoding="utf-8-sig",errors="replace",newline="") as stream:
                        return self.respond(list(itertools.islice(csv.reader(stream),101)))
                return self.file(f,route=="save")
            self.send_error(404)
        except (BrokenPipeError,ConnectionResetError):
            pass
        except (OSError,ValueError,csv.Error) as ex:
            self.respond(dict(error=str(ex)),400)

    def do_POST(self):
        # A rejected or interrupted local request must not leave unread bytes for a later request.
        self.close_connection=True
        if not self.local() or self.headers.get("X-Lab")!=TOKEN:
            return self.send_error(403)
        try:
            size=int(self.headers.get("Content-Length","0"))
            if not 0<size<=1048576: raise ValueError("Invalid request length")
            data=json.loads(self.rfile.read(size))
            self.close_connection=self.headers.get("Connection","").lower()=="close" or self.request_version!="HTTP/1.1"
            if self.path=="/api/seeds":
                from seed_lab import query as seed_query
                return self.respond(seed_query(data))
            if self.path=="/api/probe":
                from probe import recording
                result=recording(RUNS,data.get("source"))
                self.send_response(200)
                self.send_header("Content-Type","application/octet-stream")
                self.send_header("Content-Length",str(len(result)))
                self.send_header("Cache-Control","no-store")
                self.end_headers()
                self.wfile.write(result)
                return
            if self.path=="/api/order":
                from ordering import query as order_query
                return self.respond(order_query(RUNS,data))
            if self.path=="/api/sims":
                from sims import REFERENCE, query
                name=data.get("source","archive")
                root=REFERENCE if name=="archive" else folder(name)
                if root!=REFERENCE:
                    item=info(root)
                    if item["key"]!="sims_ensemble" or item["status"]!="complete":
                        raise ValueError("Choose a completed SIMS ensemble.")
                return self.respond(query(root,data))
            if self.path=="/api/srg":
                from srg_replay import replay
                return self.respond(replay(data))
            if self.path=="/api/run":
                return self.respond(dict(id=start(data["key"],data["params"])))
            if self.path=="/api/stop":
                stop(data["id"])
                return self.respond(dict(ok=True))
            if self.path=="/api/folder":
                os.startfile(str(folder(data["id"])))
                return self.respond(dict(ok=True))
            if self.path=="/api/exit":
                with LOCK:
                    if active: raise ValueError("Finish or cancel the current run before quitting.")
                self.respond(dict(ok=True))
                return threading.Thread(target=self.server.shutdown,daemon=True).start()
            self.send_error(404)
        except (BrokenPipeError,ConnectionResetError):
            pass
        except (ValueError,KeyError,OSError,TypeError) as ex:
            self.respond(dict(error=str(ex)),400)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--port",type=int,default=0)
    parser.add_argument("--return-lab",action="store_true",help="Open the isolated torus circulation observer")
    parser.add_argument("--focus",action="store_true",help="Open the isolated torus focus workspace")
    parser.add_argument("--solids",action="store_true",help="Open the static Platonic solids viewer")
    parser.add_argument("--no-browser",action="store_true")
    args=parser.parse_args()
    print("Preparing TriOcta Lab...",flush=True)
    from release_data import ensure_reference
    ensure_reference()
    mesh=geometry()
    with ThreadingHTTPServer(("127.0.0.1",args.port),Handler) as server:
        url="http://127.0.0.1:"+str(server.server_port)+"/"
        print(url,flush=True)
        print("Keep this console open. Use Quit in the lab to stop the server.",flush=True)
        if not args.no_browser:
            view = "#return" if args.return_lab else "#focus" if args.focus else "#solids" if args.solids else ""
            webbrowser.open(url+view)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            if active: stop(active["root"].name)
