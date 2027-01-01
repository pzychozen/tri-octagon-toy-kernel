"""Check the two clock laboratories in a temporary offline Firefox profile."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from PIL import Image

BASE = Path(__file__).resolve().parent
ORIGINAL = BASE.parent / "source" / "Where_45_Appears.html"
DIGEST = "4233a980d9fb6105aff87c11738974eb2b9c9ae6c489c50b789f8d506cc57939"
DEFAULT_BROWSER = Path(os.environ.get("ProgramFiles", "")) / "Mozilla Firefox" / "firefox.exe"
PREFS = """user_pref("network.proxy.type",1);
user_pref("network.proxy.http","127.0.0.1");
user_pref("network.proxy.http_port",9);
user_pref("network.proxy.ssl","127.0.0.1");
user_pref("network.proxy.ssl_port",9);
user_pref("network.proxy.share_proxy_settings",true);
user_pref("network.dns.disablePrefetch",true);
user_pref("network.prefetch-next",false);
user_pref("network.captive-portal-service.enabled",false);
user_pref("network.connectivity-service.enabled",false);
user_pref("toolkit.telemetry.enabled",false);
user_pref("datareporting.healthreport.uploadEnabled",false);
user_pref("browser.safebrowsing.downloads.remote.enabled",false);
user_pref("layout.css.devPixelsPerPx","1.0");
"""
HEAD = """<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data:; font-src data:">
<script>window.__probeErrors=[];addEventListener('error',e=>__probeErrors.push(e.message));</script>"""
COMMON = r"""
const get=id=>document.getElementById(id), txt=id=>get(id).textContent, press=id=>get(id).click(),
tab=n=>document.querySelector('nav button[data-n="'+n+'"]').click(),
range=(id,n)=>{get(id).value=n;get(id).dispatchEvent(new Event('input',{bubbles:true}))},
choose=(id,n)=>{get(id).value=n;get(id).dispatchEvent(new Event('change',{bubbles:true}))},
num=s=>Number(s.replaceAll('−','-')), active=id=>get(id).getAttribute('aria-pressed')==='true',
rows=id=>[...get(id).querySelectorAll("tbody tr")].map(t=>[...t.children].map(d=>d.textContent)),
data=(id,i,j)=>rows(id)[i][j], svg=id=>get(id).innerHTML,
onscreen=id=>get(id).getBoundingClientRect().width>1,
visible=n=>!get("p"+n).hidden && document.querySelector('nav button[data-n="'+n+'"]').getAttribute('aria-pressed')==='true',
evidence={ok:false,viewport:innerWidth,assertions:0,notes:[]},
assert=(ok,why)=>{evidence.assertions++; if(!ok)throw Error(why)},
note=m=>evidence.notes.push(String(m)), report=()=>evidence,
clean=id=>assert(svg(id).length>70 && !/NaN|Infinity|undefined/.test(svg(id)),"invalid diagram "+id),
width=()=>assert(document.documentElement.scrollWidth<=innerWidth+1,"page overflow");
"""
# Encode the same visible report as a binary strip. This lets the checker fail
# on an assertion or missing script without any network, driver, or page writes.
END = r"""
  assert(!window.__probeErrors.length,window.__probeErrors.join("; "));
  evidence.ok=true;
} catch(err) {evidence.error=String(err);evidence.where=String(err.stack||'').slice(0,280)}
const bytes=new TextEncoder().encode("UI1"+JSON.stringify(evidence)+"\0");
const ncols=256, pixel=3, canvas=document.createElement("canvas");
canvas.width=ncols*pixel;canvas.height=Math.ceil(bytes.length*8/ncols)*pixel;
canvas.style.cssText="display:block;position:absolute;top:0;left:0;width:auto;max-width:none";
const ctx=canvas.getContext("2d");ctx.fillStyle="white";ctx.fillRect(0,0,canvas.width,canvas.height);
ctx.fillStyle="black";
for(let j=0;j<bytes.length*8;j++)if((bytes[j>>3]>>(j%8))&1)ctx.fillRect((j%ncols)*pixel,Math.floor(j/ncols)*pixel,pixel,pixel);
const message=document.createElement("pre");
message.style.cssText="color:#fff6cf;white-space:pre-wrap;overflow-wrap:anywhere;margin:0 16px;padding-top:"+(canvas.height+16)+"px;font:16px/1.45 monospace";
message.textContent=(evidence.ok?'PASS':'FAIL')+"   "+evidence.assertions+" checks\n"+evidence.notes.join("\n")+"\n"+(evidence.error||"");
document.body.replaceChildren(canvas,message);
"""
def decode(report):
    with Image.open(report) as im:
        im = im.convert("RGB")
        buf = bytearray()
        for j in range((im.height // 3) * 32):
            byte = 0
            for bit in range(8):
                x = ((j % 32) * 8 + bit) * 3 + 1
                y = (j // 32) * 3 + 1
                if sum(im.getpixel((x, y))) < 384:
                    byte |= 1 << bit
            if byte == 0:
                break
            buf.append(byte)
        if not buf.startswith(b"UI1"):
            raise RuntimeError("No browser report. Check HTML and JS syntax.")
        return json.loads(buf[3:].decode("utf8"))


def screen(browser, html, dest, width, height):
    with tempfile.TemporaryDirectory(dir=BASE,prefix="firefox-") as d:
        home=Path(d)
        (home/"user.js").write_text(PREFS,encoding="utf8")
        if isinstance(html,Path):
            path=html.resolve()
        else:
            path=home/"lab.html"
            path.write_text(html,encoding="utf8")
        temporary=home/"result.png"
        subprocess.run([browser,"-no-remote","-headless","-profile",str(home),"--window-size",
                        f"{width},{height}","--screenshot",str(temporary),path.as_uri()],
                       check=True,timeout=85)
        dest.write_bytes(temporary.read_bytes())


def inspect(source):
    # Standalone pages may include inert source links and the SVG namespace.
    external = re.findall(r'(?i)(?:\bsrc\s*=|fetch\s*\(|XMLHttpRequest|WebSocket|@import|url\s*\(|serviceWorker|navigator\.sendBeacon|<link\b|<iframe\b|<object\b|<embed\b)',source)
    if external:
        raise ValueError("Review unexpected resource or network references first: "+str(external[:6]))
    refs=re.findall(r'https?://[^\s"<>]+',source)
    if refs:
        print("URLs in source",refs[:6],flush=True)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--input",type=Path,default=ORIGINAL)
    cli.add_argument("--name",default="original")
    cli.add_argument("--browser",type=Path,default=DEFAULT_BROWSER)
    cli.add_argument("--extra",type=Path,help="Additional JS to test an extended viewer")
    cli.add_argument("--shot",help="Extra JS for desktop and mobile captures, or path to .js")
    cli.add_argument("--no-screens",action="store_true")
    args=cli.parse_args()
    if not re.fullmatch("[A-Za-z0-9_-]+",args.name):
        cli.error("--name should be a simple label")
    source=args.input.resolve()
    raw=source.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if source==ORIGINAL.resolve() and digest!=DIGEST:
        raise SystemExit("Original supplied HTML checksum mismatch")
    doc=raw.decode("utf-8-sig")
    inspect(doc)
    if source==ORIGINAL.resolve():
        doc=doc.replace('<html lang="en">','<html lang="en"><head>').replace('</style>','</style></head><body>').replace('</html>','</body></html>')
    extra=args.extra.read_text(encoding="utf8") if args.extra else ""
    probe=(BASE/("supplied.js" if source==ORIGINAL.resolve() else "probe.js")).read_text(encoding="utf8")
    def with_script(body):
        if "</body>" not in doc or "</head>" not in doc:
            raise RuntimeError("Expected standalone HTML with head and body")
        return doc.replace("</head>",HEAD+"</head>",1).replace("</body>",
            "\n<script>\n(()=>{\n"+COMMON+"\n"+body+"\n})();\n</script>\n</body>",1)
    target=BASE/args.name
    target.mkdir(exist_ok=True)
    manifest={"source":source.name,"sha256":digest,"probe_sha256":hashlib.sha256((probe+extra).encode()).hexdigest()}
    report=target/"report.png"
    screen(args.browser,with_script("try {\n"+probe+"\n"+extra+"\n"+END),report,1150,1200)
    result=decode(report)
    manifest.update(result)
    print(json.dumps(result,indent=2,ensure_ascii=False),flush=True)
    (target/"result.json").write_text(json.dumps(manifest,indent=2,ensure_ascii=False)+"\n",encoding="utf8")
    if not result.get("ok"):
        raise SystemExit("Browser probe failed")
    if not args.no_screens:
        shots=[("home",source,1150,1220),("phone",source,375,1800)]
        if args.shot:
            body=Path(args.shot).read_text(encoding="utf8") if args.shot.endswith(".js") else args.shot
            shots += [("extra",with_script(body),1280,1350),("extra-mobile",with_script(body),375,2200)]
        for key,html,width,height in shots:
            screen(args.browser,html,target/(key+".png"),width,height)
    if source.read_bytes()!=raw:
        raise SystemExit("Input page changed during the test")
    print("Source digest unchanged",digest,flush=True)


if __name__ == "__main__":
    main()
