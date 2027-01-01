"""Offline Firefox check for the two-family crossing lab. Requires Pillow."""
import argparse
import csv
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
from PIL import Image

BASE = Path(__file__).resolve().parent
CHECK = r"""
const wordF='MEMEME',wordH='EMEMEM';
const dataSet=[wordF.repeat(2)+wordH.repeat(2),wordF.repeat(3)+wordH,wordF.repeat(4),...@@SCHEDULES@@];
const extended=!!get('orbits'),norm=id=>txt(id).replaceAll('−','-');
const spans=[0,1,2,3,3,3,2,2];
assert(active('p1'),'initial path');
const priorInterval=window.setInterval, priorClear=window.clearInterval;
let pending=null;
window.setInterval=fn=>{pending=fn;return 911};
window.clearInterval=()=>{pending=null};
for(let i=0;i<(extended?8:3);i++){
  if(i===3){press('orbits');assert(active('cw')&&active('orbits'),'published sign')}
  press('p'+i);
  const word=dataSet[i],m=word.length;
  assert(active('p'+i)&&txt('track')===word,'letters on path '+i);
  assert(+get('pos').max===m,'length '+i);
  for(const sense of (extended?[1,-1]:[1])){
    if(extended){
      press(sense===1?'ccw':'cw');
      assert(active(sense===1?'ccw':'cw'),'starting orientation');
    }
    range('pos',0);
    for(let j=0;j<=m;j++){
      if(j>0)get('track').children[j-1].click();
      const part=word.slice(0,j);
      let rest=part;
      while(/EE|MM/.test(rest))rest=rest.replace(/EE|MM/g,'');
      const net=sense*(rest.startsWith('E')?-rest.length:rest.length);
      assert(+get('pos').value===j&&txt('step')===j+' / '+m,'seek '+j);
      assert(norm('net')===(net%12===0?String(net/12):net+' / 12'),'turns at '+j);
      assert(norm('bearing')===(net*15)+'° from start','bearing at '+j);
      assert(get('prev').disabled===(j===0)&&get('next').disabled===(j===m),'bounds');
      assert(txt('out')===(j===0?'Start':j<m?'In progress':spans[i]%2?'Exchanged':'Returned'),'exchange');
      assert(get('track').querySelectorAll('.future').length===m-j,'remaining letters');
      assert(j===0||get('track').children[j-1].classList.contains('active'),'letter selection');
      if(extended){
        const E=[...part].filter(x=>x==='E').length,M=j-E;
        let inv=0;
        for(let k=0;k<j;k++)if(part[k]==='M')inv+=part.slice(k).split('E').length-1;
        const state=((net/sense%2===0?net/sense/2:(1-net/sense)/2)%5+5)%5;
        assert(txt('bits')===(M%2)+''+(inv%2),'two bits');
        assert(+txt('residue')===state,'residue at '+j);
        assert(txt('estimate')===(j===m?String(Math.min(5-state,state)):'—'),'five-state reading');
        assert(get('limit').hidden===(j<m||spans[i]<=2),'promise warning');
        assert(txt('tally').includes(rest.length+' left'),'reduction');
        assert(get('track').querySelectorAll('.back').length===j-rest.length,'cancelled pairs');
      }
      clean('wheel');clean('trace');
    }
    assert(Math.abs(num(txt('net')))===spans[i],'absolute turns');
    width();
    press('prev');assert(+get('pos').value===m-1,'previous');
    press('next');assert(+get('pos').value===m,'next');
    press('play');assert(pending&&+get('pos').value===0&&txt('play')==='Pause','replay');
    pending();press('play');
    assert(!pending&&+get('pos').value===1&&txt('play')==='Play','pause');
    press('play');
    for(let n=1;n<m;n++){assert(!!pending,'timer present');pending()}
    assert(!pending&&+get('pos').value===m&&txt('play')==='Replay','play to end');
    range('pos',m/2);assert(+get('pos').value===m/2,'slider');
    width();
  }
}
window.setInterval=priorInterval;
window.clearInterval=priorClear;
if(extended){press('walks');assert(active('ccw')&&active('walks'),'walk sign')}
for(const elem of document.querySelectorAll('details')){
  const init=elem.open;
  for(const shown of [!init,init]){
    elem.querySelector('summary').click();assert(elem.open===shown,'help');width();
  }
}
note(extended?'Three constructed paths and five 3B schedules in both sign conventions.':'Three supplied 24-event paths.');
note('All letters and prefixes, slider, stepping, play callback sequence, stop and help.');
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=BASE.parent / "Two_Families.html")
    parser.add_argument("--exchange", type=Path, default=BASE.parents[1] / "exchange")
    parser.add_argument("--browser", type=Path)
    parser.add_argument("--screens", type=Path, help="Optional new directory for PNG screenshots")
    args = parser.parse_args()
    source = args.input.resolve()
    data = source.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    helper = args.exchange.resolve() / "ui" / "browser.py"
    spec = importlib.util.spec_from_file_location("exchange_viewer", helper)
    ui = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ui)
    browser = args.browser or ui.DEFAULT_BROWSER
    doc = data.decode("utf-8-sig")
    ui.inspect(doc)
    words = []
    if 'id="orbits"' in doc:
        source_csv = args.exchange.resolve().parent / "zeros" / "progress.csv"
        records = {}
        with source_csv.open(encoding="utf8",newline="") as f:
            for row in csv.DictReader(f):
                records.setdefault(int(row["spread_millionths"]),[]).append(
                    "E" if row["test"].startswith("eq") else "M")
        if sorted(records) != [0,36000,36608,36609,37000]:
            raise SystemExit("Unexpected 3B record list")
        words = ["".join(records[d]) for d in sorted(records)]
        print("Loaded five schedule references from progress.csv")
    check = CHECK.replace("@@SCHEDULES@@",json.dumps(words))
    # Run the controls in a temporary copy under the offline policy.
    if '</head>' not in doc or '</body>' not in doc:
        raise SystemExit("Unexpected viewer layout")
    doc = doc.replace("</head>",ui.HEAD+"</head>",1)

    def probe(body):
        return doc.replace('</body>', '<script>\n(()=>{\n'+ui.COMMON+'\n'+body+
                           '\n})();\n</script></body>',1)

    if args.screens:
        args.screens.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="families-check-") as tmp:
        ui.BASE = Path(tmp)
        report = ui.BASE / "result.png"
        for name,width,height in (("desktop",1150,1510),("narrow",375,2190)):
            # A one-pixel report strip fits the narrow viewport. Enlarge the
            # report only for the shared three-pixel decoder after the test.
            end = ui.END.replace("pixel=3","pixel=1") if width<768 else ui.END
            ui.screen(browser,probe("try {\n"+check+"\n"+end),report,width,520)
            if width<768:
                with Image.open(report) as im:
                    large = im.resize((im.width*3,im.height*3),Image.Resampling.NEAREST)
                large.save(report)
            result = ui.decode(report)
            print(json.dumps(result,ensure_ascii=False))
            if not result.get("ok") or result["viewport"] != width:
                raise SystemExit("Viewer check failed")
            if args.screens:
                shots = [("walk",["p1"])]
                if 'id="orbits"' in doc:
                    shots += [("three",["orbits","p5"]),("two",["orbits","p6"])]
                for key,buttons in shots:
                    script = "".join("press("+repr(b)+");" for b in buttons)
                    ui.screen(browser,probe(script),args.screens/(name+"-"+key+".png"),
                              width,height)
    if source.read_bytes()!=data:
        raise SystemExit("Source changed during the check")
    print("Source digest unchanged",digest)


if __name__ == "__main__":
    main()
