"""Offline Firefox check for the Two twelves geometry viewer. Requires Pillow."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
from PIL import Image

BASE = Path(__file__).resolve().parent
CHECK = r"""
const modes=['mode0','mode1','mode2'],groups=['family','rims','mapping'];
const screenMode=n=>{
  press(modes[n]);
  assert(modes.every((k,j)=>active(k)===(j===n)),'mode selection');
  assert(groups.every((k,j)=>get(k).hidden===(j!==n)),'control groups');
  assert(get('readout').hidden===(n===1),'rank controls');
  clean('fig');clean('axis');width();
};
const dots=()=>[...get('fig').querySelectorAll('g[data-j]')];
const polygons=()=>[...get('fig').querySelectorAll('polygon')];
const center=g=>{
  const c=g.lastElementChild;
  return [+c.getAttribute('cx'),+c.getAttribute('cy')];
};
const hit=j=>get('fig').querySelector('g[data-j="'+j+'"]').lastElementChild
  .dispatchEvent(new MouseEvent('click',{bubbles:true}));
const activeMark=(k,angle)=>{
  const all=dots(),g=all.find(u=>+u.dataset.j===k);
  assert(g&&get('pick').value===String(k+1),'rank on slider');
  assert(g.querySelector('circle[stroke="#fff"]')!==null,'selected marker');
  assert(all.filter(u=>u.querySelector('circle[stroke="#fff"]')).length===1,'unique highlight');
  const [x,y]=center(g),theta=angle*Math.PI/180;
  assert(Math.hypot(x-240-165*Math.cos(theta),y-210+165*Math.sin(theta))<1e-7,'angle');
  assert(get('fig').querySelector('.focus').textContent===angle+'°','angle label');
};
const products=[81,153,225,289,297,369,425,441,513,561,585,625,657,697,729,801,825,833,873,945,969,1017,1025,1089];
const marks=[...get('axis').querySelectorAll('line')].slice(1);
assert(marks.length===24,'height count');
marks.forEach((el,j)=>assert(Math.abs(+el.getAttribute('x1')-35-(Math.sqrt(products[j])-9)*850/24)<1e-7,'height position'));
assert(get('pick').min==='1'&&get('pick').max==='24','slider limits');
assert(active('mode0')&&active('side0'),'initial view');
screenMode(0);
const tests=['B = C','2C = A + B','A = C','2A = B + C','A = B','2B = A + C'];
const names=['A','C','B'];
const allSides=()=>assert(dots().length===24&&polygons().length===3&&
  polygons().every(p=>p.points.length===8),'three octagons');
allSides();
for(let j=0;j<24;j++){
  hit(j);activeMark(j,15*j);
  assert(txt('measure')===tests[j%6],'side test at '+j);
  assert(txt('fig').includes((j%2?'Mean ':'Equal ')+names[j%3]),'selected side');
  assert(!!dots()[j].querySelector('path')===!!(j%2),'marker family');
}
for(const [j,k] of [[1,0],[2,2],[3,1]]){
  press('side'+j);
  const initial=+get('pick').value-1;
  assert(initial%3===k,'selected side residue');
  assert(active('side'+j)&&dots().length===8&&polygons().length===1,'side filter');
  assert(dots().every(g=>+g.dataset.j%3===k)&&dots().filter(g=>g.querySelector('path')).length===4,'octagon membership');
  for(let i=0;i<8;i++){
    const m=(initial+3*i)%24;
    activeMark(m,15*m);press('next');
  }
  press('prev');press('next');activeMark(initial,15*initial);
}
press('side0');allSides();width();
note('Verified all 24 directions and the three eight-mark side filters.');
screenMode(1);
for(const [id,n] of [['offset',24],['aligned',22],['offset',24]]){
  press(id);width();
  assert(active(id)&&txt('measure')===n+' distinct locations','rim count');
  assert(dots().length===24,'two labelled rims');
  const unique=new Map();
  for(const [j,g] of dots().entries()){
    const [x,y]=center(g),h=j<12?175.5:304.5;
    const expected=(30*(j%12)+(id==='offset'&&j>=12?15:0))*Math.PI/180;
    assert(Math.hypot(x-h-129*Math.cos(expected),y-210+129*Math.sin(expected))<1e-7,'rim angle');
    const key=x.toFixed(6)+'/'+y.toFixed(6);
    if(unique.has(key))assert(Math.abs(x-240)<1e-6&&Math.abs(Math.abs(y-210)-129*Math.sqrt(3)/2)<1e-6,'shared intersection');
    unique.set(key,j);
  }
  assert(unique.size===n,'distinct plotted locations');
}
note('Recovered 24 offset locations and 22 aligned locations directly from the plots.');
screenMode(2);
for(const id of ['ordered','interleave']){
  press(id);width();
  assert(active(id)&&polygons().length===2&&polygons().every(p=>p.points.length===12),'two dodecagons');
  const angles=new Set();
  for(let j=0;j<24;j++){
    range('pick',j+1);
    const a=15*(id==='ordered'?j:2*(j%12)+Math.floor(j/12));
    angles.add(a);
    activeMark(j,a);
    assert(txt('title')==='Height '+Number(Math.sqrt(products[j]).toFixed(4))+' · rank '+(j+1),'height title');
    assert(txt('measure')==='√'+products[j]+' at '+a+'°','rank mapping');
    const before=j?'Gap from the previous level '+(Math.sqrt(products[j])-Math.sqrt(products[j-1])).toFixed(5):'Lowest attainable height';
    assert(txt('detail').includes(before),'level gap');
    const dot=get('axis').querySelector('circle');
    assert(dot&&Math.abs(+dot.getAttribute('cx')-(35+(Math.sqrt(products[j])-9)*850/24))<1e-7,'active level');
    assert(get('fig').querySelector('g[data-j="'+j+'"]').nextElementSibling.textContent===String(j+1),'rim label');
    if(j===23)assert(txt('detail').includes('9 × 121 = 33 × 33'),'both splits');
    width();
  }
  assert(angles.size===24,'bijection');
  for(const [key,n] of [['first',1],['lower',12],['upper',13],['last',24],['next',1],['prev',24]]){
    press(key);assert(+get('pick').value===n,'rank jump '+key);
  }
  hit(12);assert(+get('pick').value===13,'direct click in height mode');
}
screenMode(0);allSides();
note('Checked both assignments, all ranks, labels, gaps, split pairs, controls and wraparound.');
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=BASE.parent / "Two_Twelves.html")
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
    # Run the controls in a temporary copy under the offline policy.
    if '</head>' not in doc or '</body>' not in doc:
        raise SystemExit("Unexpected viewer layout")
    doc = doc.replace("</head>",ui.HEAD+"</head>",1)

    def probe(body):
        return doc.replace('</body>', '<script>\n(()=>{\n'+ui.COMMON+'\n'+body+
                           '\n})();\n</script></body>',1)

    if args.screens:
        args.screens.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="dials-check-") as tmp:
        ui.BASE = Path(tmp)
        report = ui.BASE / "result.png"
        for name,width,height in (("desktop",1150,1280),("narrow",375,1560)):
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
                for key,buttons in [("sides",["mode0"]), ("rims",["mode1","aligned"]),
                                    ("ranks",["mode2","interleave","upper"])]:
                    script = "".join("press("+repr(b)+");" for b in buttons)
                    ui.screen(browser,probe(script),args.screens/(name+"-"+key+".png"),
                              width,height)
    if source.read_bytes()!=data:
        raise SystemExit("Source changed during the check")
    print("Source digest unchanged",digest)


if __name__ == "__main__":
    main()
