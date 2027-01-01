"""Offline Firefox check for the original two-panel 3B viewer. Requires Pillow."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
from PIL import Image

BASE = Path(__file__).resolve().parent
DIGEST = "cc13d421f5dc53348948ee2f26fa26fb65f29195c2a0acb848bc0271931869a4"
CHECK = r"""
const keys=['meanA','eqB','meanC','eqA','meanB','eqC'];
const names=['μA','=B','μC','=A','μB','=C'];
const times=[[.4417075526,.4417093344,.4417099493,.4417104491,.4417112123,.4417152890],
             [.4417110713,.4417108106,.4417107207,.4417106475,.4417105359,.4417099393]];
assert(active('eqA')&&active('zoom'),'initial test');
assert(get('keys').children.length===6,'test count');
for (const view of ['wide','zoom']){
  press(view);
  assert(active('zoom')===(view==='zoom')&&active('wide')===(view==='wide'),'view controls');
  for (let j=0;j<6;j++){
    press(keys[j]);
    width();
    assert(keys.every((k,n)=>active(k)===(j===n)),'active button');
    assert(txt('message').includes(j===3?'A is shorter':'opposite rays'),'explanation');
    const panels=[...get('panels').querySelectorAll('.card')];
    assert(panels.length===2,'comparison');
    const boxes=panels.map(p=>p.getBoundingClientRect());
    assert(innerWidth<=730?boxes[1].top>=boxes[0].bottom:boxes[1].left>=boxes[0].right,'layout');
    const vectors=[];
    for (const [i,p] of panels.entries()){
      const nth=i?5-j:j, $=q=>p.querySelector(q), fig=$('svg');
      const order=i?names.slice().reverse():names;
      assert($('.cap').textContent.includes(i?'3.6609%':'3.6608%'),'spread');
      assert($('h2').textContent===(i?'Return':'Exchange'),'outcome');
      assert($('.num').textContent==='Event '+(nth+15),'event number');
      assert($('.mono').textContent==='t = '+times[i][j].toFixed(10),'time');
      assert($('p.mono').textContent===order.join(' → '),'order');
      assert($('.hint').textContent===(i?'4 gold-ray crossings · winding −2':'3 gold-ray crossings · winding −3'),'ray count');
      assert(fig.getBoundingClientRect().height>100&&!/NaN|undefined|Infinity/.test(fig.innerHTML),'diagram');
      assert(fig.querySelectorAll('line').length===7&&fig.querySelectorAll('circle').length===8,'lines and events');
      const samples=$('polyline').points;
      assert(samples.length===241&&samples.getItem(0).y>samples.getItem(240).y,'path direction');
      const mark=$('circle[r="8"]');
      const x=Number(mark.getAttribute('cx'))-220,y=150-Number(mark.getAttribute('cy'));
      assert(Math.abs(x)<140&&Math.abs(y)<140&&Math.hypot(x,y)>2,'highlight visible');
      if(j===3)assert((i?x:-x)>0&&Math.abs(y)<.01,'gold ray');
      vectors.push([x,y]);
    }
    const [[x,y],[u,v]]=vectors;
    assert((x*u+y*v)/(Math.hypot(x,y)*Math.hypot(u,v))<-.99999,'opposite directions');
  }
}
press('eqA');
const details=document.querySelector('details');
for(const shown of [true,false]){
  details.querySelector('summary').click();
  assert(details.open===shown,'explanatory notes');
  width();
}
note('All six tests, both views, both panels and the expandable explanation.');
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=BASE.parent / "Three_Zeros_3B.html")
    parser.add_argument("--exchange", type=Path, default=BASE.parents[1] / "exchange")
    parser.add_argument("--browser", type=Path)
    parser.add_argument("--screens", type=Path, help="Optional new directory for PNG screenshots")
    args = parser.parse_args()
    source = args.input.resolve()
    data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise SystemExit("Unexpected source digest")
    helper = args.exchange.resolve() / "ui" / "browser.py"
    spec = importlib.util.spec_from_file_location("exchange_viewer", helper)
    ui = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ui)
    browser = args.browser or ui.DEFAULT_BROWSER
    doc = data.decode("utf-8-sig")
    ui.inspect(doc)
    # The source uses implicit head and body tags. Add explicit elements
    # only in the temporary test copy. Keep the browser profile outside the tree.
    doc = doc.replace('<html lang="en">','<html lang="en"><head>',1)
    doc = doc.replace('</style>', '</style>'+ui.HEAD+'</head><body>',1)

    def probe(body):
        return doc.replace('</html>', '<script>\n(()=>{\n'+ui.COMMON+'\n'+body+
                           '\n})();\n</script></body></html>',1)

    if args.screens:
        args.screens.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="three-zeros-check-") as tmp:
        ui.BASE = Path(tmp)
        report = ui.BASE / "result.png"
        for name,width,height in (("desktop",1150,1100),("narrow",375,1860)):
            # A one-pixel report strip fits the narrow viewport. Enlarge the
            # report only for the shared three-pixel decoder after the test.
            end = ui.END.replace("pixel=3","pixel=1") if width<768 else ui.END
            ui.screen(browser,probe("try {\n"+CHECK+"\n"+end),report,width,520)
            if width<768:
                with Image.open(report) as im:
                    large = im.resize((im.width*3,im.height*3),Image.Resampling.NEAREST)
                large.save(report)
            result = ui.decode(report)
            print(json.dumps(result,ensure_ascii=False))
            if not result.get("ok") or result["viewport"] != width:
                raise SystemExit("Viewer check failed")
            if args.screens:
                ui.screen(browser,probe("press('eqA');press('wide');"),
                          args.screens/(name+".png"),width,height)
    if source.read_bytes()!=data:
        raise SystemExit("Source changed during the check")
    print("Source digest unchanged",DIGEST)


if __name__ == "__main__":
    main()
