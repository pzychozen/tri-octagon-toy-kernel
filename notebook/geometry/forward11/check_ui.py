"""Check clock arithmetic with exact fractions, optionally exercising offline Firefox.

Run python -B check_ui.py --browser. Supply --notebook PATH to point at an
external copy of the notebook. Omit --browser for the standard-library checks.
"""
from pathlib import Path
import sys, argparse, json, csv, tempfile
from fractions import Fraction
from itertools import product
assert __debug__
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--notebook',type=Path)
parser.add_argument('--browser',action='store_true')
parser.add_argument('--screenshots',type=Path,help='Keep the three reference screenshots here')
args=parser.parse_args()
here=Path(__file__).resolve().parent
def find():
    if args.notebook:return args.notebook.resolve()
    for parent in here.parents:
        for q in [parent,parent/'notebook',parent/'tri-octagon-toy-kernel'/'notebook']:
            if (q/'043_Monster_Cube/flags.csv').is_file():return q
    raise SystemExit('Supply --notebook PATH to the notebook directory.')
base=find()
with (base/'043_Monster_Cube/flags.csv').open(encoding='utf-8-sig') as f:
    flags={row['label']:row for raw in csv.DictReader(f) for row in [{k:int(v) for k,v in raw.items()}]}
assert len(flags)==24
even={r['historical_angle_deg']//30:r for r in flags.values() if r['gray_slot']%2==0}
assert len(even)==12
assert {r['reverse_label'] for r in even.values()}==set(flags)-{r['label'] for r in even.values()}
assert all(r['historical_angle_deg']==30*k for k,r in even.items())
cases=[]
for sign,n in product([1,-1],range(13)):
    a,b=Fraction(n,3),sign*Fraction(n,4)
    d=12*(a-b)
    assert d.denominator==1
    k=int(d%12)
    r=even[k]
    j,l=n%3,-sign*n%4
    assert (r['channel'],r['gray_slot'])==(j,2*l)
    assert (a.denominator==b.denominator==1)==(k==0)==(n%12==0)
    assert k==(n if sign==1 else 7*n)%12
    if n==11:assert (k,r['label'])==((11,19) if sign==1 else (5,21))
    cases.append([sign,n,k,r['label'],j,r['start'],r['end'],int(a*360%360),int(b*360%360)])
for speed in (1,7):
    assert [min(n for n in range(1,13) if speed*n%12==v%12) for v in (1,11,12)]==([1,11,12] if speed==1 else [7,5,12])
    for k in (1,11,12):
        t=Fraction(k,speed)
        assert 12*(t/3-((1 if speed==1 else -1)*t/4))==k
print('Verified both spin conventions, 26 whole-tick observations, all 12 cube positions and first arrivals.')
if args.browser:
    from PIL import Image
    sys.path.insert(0,str(base/'geometry/exchange/ui'))
    import browser
    doc=(here/'Forward11.html').read_text(encoding='utf8')
    browser.inspect(doc)
    tests="""<script>
    try{
    function req(x){if(!x)throw Error('check failed')}
    function click(id){$(id).click()}
    for(const [s,n,k,f,j,v,w,a,b] of CASES){
      click(s===1?'same':'opp');click('integer');
      $('slider').value=n;$('slider').oninput({target:$('slider')});
      req($('alpha').textContent==='α  '+a+'°'&&$('beta').textContent==='β  '+b+'°');
      req($('match').textContent==='F'+f+'  ·  C'+j+'  ·  V'+v+' → V'+w+'  ·  '+(k*30)+'°');
      const cell=document.querySelector('button[data-k].active');req(+cell.dataset.k===k);
      cell.click();req(t===(n||12));
      req(document.documentElement.scrollWidth<=innerWidth);
    }
    for(const mode of ['same','opp']){
       click(mode);
       let times=mode==='same'?['1','1','11','11','12','12','12','12']:['1/7','7','11/7','5','12/7','12','12','12'];
       Array.from(document.querySelectorAll('#arr button')).forEach((btn,i)=>{
        req(btn.textContent===times[i]);btn.click();
        req($('time').textContent==='t = '+times[i]);
        req(fluid===(i%2===0));
        req(+document.querySelector('[data-k].active').dataset.k===[1,1,11,11,0,0,0,0][i]);
        req(document.documentElement.scrollWidth<=innerWidth);
       });
    }
    click('same');click('eleven');click('fluid');click('play');req(running);
    cancelAnimationFrame(frame);animate(startTime+600);req(near(t,11.5));click('play');req(!running);
    click('next');req(t===12);click('back');req(t===11);
    click('integer');click('play');cancelAnimationFrame(frame);animate(startTime+1300);req(t===12&&!running);
    click('play');req(t===0&&running);click('play');req(!running);
    document.body.innerHTML='';document.body.style.background='#00ff00'
    }catch(e){document.body.style.background='#ff0000'}</script>""".replace('CASES',json.dumps(cases))
    with tempfile.TemporaryDirectory() as d:
        browser.BASE=Path(d)
        dest=args.screenshots or Path(d)
        dest.mkdir(parents=True,exist_ok=True)
        for w,h in ((1060,1480),(375,2650)):
            p=Path(d)/'status.png'
            browser.screen(browser.DEFAULT_BROWSER,doc.replace('</body>',tests+'</body>'),p,w,h)
            with Image.open(p) as im:assert im.getpixel((2,2))[:3]==(0,255,0)
            print('All browser checks passed',w,h)
            if args.screenshots:
                browser.screen(browser.DEFAULT_BROWSER,doc,dest/f'forward{w}.png',w,h)
        if args.screenshots:
            event="""<script>$('opp').click();document.querySelectorAll('#arr button')[4].click()</script>"""
            browser.screen(browser.DEFAULT_BROWSER,doc.replace('</body>',event+'</body>'),dest/'meeting.png',1060,1480)
