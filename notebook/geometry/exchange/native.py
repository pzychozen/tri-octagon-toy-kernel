"""Offline display only. The two independent interval checks validate the results."""
from pathlib import Path
import json,math
import numpy as np
P=Path(__file__).resolve().parent
data=json.loads((P/'native/cycles.json').read_text())
host=np.array(data['host'])
chi=np.exp(2j*np.pi/3)
basis=np.array([[1,chi,chi.conjugate()],[1,chi.conjugate(),chi]]).T/3
def complexarray(a):
    x=np.array(a);return x[:,:,0]+1j*x[:,:,1]
def gauge(z):
    h=z@host
    return z*(h.conjugate()/abs(h))[:,None]
def one(case,stage):
    states=complexarray(case['states'])
    pre=complexarray(case['pre'])
    kicks=np.array(case['kicks'])
    g=gauge(states)
    n=case['period']
    series=[]
    offset=0.
    for i in range(n):
        for half in ([0,1] if stage else [0]):
            for power in (13,16,19):
                t=np.linspace(0,1,2**power+1)[:,None]
                if not stage:rows=g[i]+t*(g[i+1]-g[i])
                elif not half:rows=states[i]+t*(pre[i]-states[i])
                else:rows=pre[i]*np.exp(1j*t*kicks[i])
                f=rows@basis
                da=np.angle(f[1:]/f[:-1])
                if abs(da).max()<.09:break
            assert abs(da).max()<.09
            dt=(da[:,0]-da[:,1])/(2*np.pi)
            u=np.r_[0,np.cumsum(dt)]
            dist=np.r_[0,np.cumsum(abs(dt))]+.1*t[:,0]
            sampled=np.interp(np.linspace(0,dist[-1],97),dist,u)+offset
            series.extend(sampled[:-1])
            offset+=u[-1]
    series.append(offset)
    r=case['staged' if stage else 'chord']
    assert abs(offset-r['shape'])<1e-8
    events=[]
    # Each negative-real crossing is certified clockwise in cross/quarter.py.
    for j in range(-r['shape']):
        target=-.5-j
        js=[i for i in range(len(series)-1) if series[i]>=target>series[i+1]]
        assert len(js)==1
        i=min([js[0],js[0]+1],key=lambda k:abs(series[k]-target))
        assert i%96!=0 and abs(series[i]-target)<.02
        series[i]=target
        events.append(i)
    return dict(path=[round(a,7) for a in series],w=r['shape'],d=r['discriminant'],events=events)
models=[dict(N=c['period'],alpha=round(c['angle'],8),I=round(c['intensity'],3),
             paths=[one(c,True),one(c,False)]) for c in data['cases']]
html=(P/'source/Vesica_Mirrors.html').read_text(encoding='utf8')
def replace(a,b):
    global html
    assert html.count(a)==1,a
    html=html.replace(a,b)
replace('</nav>','<button data-n="5"><b>05</b>Native returns</button></nav>')
replace('for(let k=1;k<=4;k++)','for(let k=1;k<=5;k++)')
replace('[axis,motion,steps,path][i-1]();','[axis,motion,steps,path,orbit5][i-1]();')
replace('The fourth tab is a closed deformation with a proposed fold. Whether the unforced update generates such a circuit remains open.',
        'Tab 04 is a constructed loop. Tab 05 follows genuine relative returns of the unchanged update. The three examples are unstable and lie outside the forward-invariant region of the ordinary launches.')
replace('Offline edition &nbsp; / &nbsp; 01','Geometry edition &nbsp; / &nbsp; 02')
replace('</style>',"""
#p5 .picks button{flex:1;white-space:nowrap}
#p5 .value5{font:23px/1.35 var(--m)}
#p5 .vals{display:grid;grid-template-columns:1fr 1fr;gap:12px;padding:15px 0;border-block:1px solid var(--edge)}
#p5 .vals p{margin-bottom:3px}
#p5 .below5{margin-top:15px}
#p5 .metric{font:normal 29px/1.25 Georgia,serif}
#p5 .legend{justify-content:center}
#p5 .note{font-size:14px}
#p5 .half5{display:grid;grid-template-columns:1fr 1fr;gap:20px;margin-top:10px}
#p5 h2{font-size:25px}
#p5 .h5{font:600 13px var(--m);letter-spacing:.3px;margin-bottom:6px}
#d5{max-height:354px}#p5 .ctl{gap:13px}#p5 .focus{min-height:47px}
@media(max-width:820px){#p5 .half5{grid-template-columns:1fr}#p5 .value5{font-size:19px}#p5 .picks button{padding-inline:5px}}
</style>""")
replace('<details><summary>Why the square moves',"""
<details><summary>Can the right angle emerge without choosing a square?</summary>
<p>Look along the hinge. The four origins enclose projected area 2 sin²θ |sin φ|. At any off-axis point this is largest only at a right angle between the planes. Try Halfway and change the fold. At 90° both sides measure √2 and both diagonals measure 2.</p>
<p>A different question gives a different optimum. Averaging the squared area in the rectangle’s own plane over four 45° directions gives a maximum at cos φ = 1/3, about 70.53°. Neither measurement chooses which side folds inward.</p></details>
<details><summary>Why the square moves""")
replace('<details><summary>What about the other mirror axis?',"""
<section id="p5" hidden>
<div class="grid">
 <figure class="card">
  <div class="bt"><span class="cap">Shape and origin</span><span class="k" id="stage5"></span></div>
  <svg id="d5" viewBox="0 0 520 340" role="img" aria-label="The outer point records shape phase and the two inner points mark maximizing origins."></svg>
  <div class="legend"><span class="a">Shape phase</span><span class="g">Followed origin</span><span class="b">Partner</span></div>
  <figcaption>Angles are relative to the start. Radii only separate the tracks. At a shape return, gold on the left means the two origins exchanged.</figcaption>
 </figure>
 <div class="card ctl">
  <div class="picks"><button id="cy0">3A · swap</button><button id="cy1">3B · test</button><button id="cy2">4 · swap</button></div>
  <div class="picks"><button id="stages5">Follow both stages</button><button id="chord5">Straight chords</button></div>
  <div><div class="k">After a complete cycle</div><div class="metric g" id="result5"></div></div>
  <div><div class="bt"><label for="travel5">Follow gold</label><output id="counter5"></output></div>
   <input type="range" id="travel5" min="0" max="1000" step="1" value="1000">
   <div class="picks"><button id="start5">Start</button><button id="step5">Next tick</button><button id="quarter5">Find 90°</button><button id="finish5">Return</button></div>
  </div>
  <div class="vals">
    <div><p class="k">Shape turns now</p><div class="value5 a" id="shape5"></div></div>
    <div><p class="k">Origin turns now</p><div class="value5 g" id="halfturn5"></div></div>
    <div><p class="k">Ticks per cycle</p><div class="value5" id="period5"></div></div>
    <div><p class="k">Common rotation</p><div class="value5" id="rotation5"></div></div>
  </div>
  <p class="note focus" id="scope5"></p>
 </div>
</div>
<div class="card below5">
 <div class="bt"><h2>What changes when you follow the stages?</h2><span class="cap">Relative returns</span></div>
 <div class="half5"><div><div class="h5 a">Try 3B, then switch paths</div>
 <p class="note">Each update goes to a prestage and then applies all phase kicks together. Following both stages gives a swap on 3B. Joining the same committed triangles by straight lines after phase alignment returns both labels. Matching the closest points only at ticks in that chart returns both labels on all three examples.</p></div>
 <div><div class="h5 g">What the usual launch can reach</div>
 <p class="note">These cycles are unstable. Each has at least one amplitude above 5 at every tick. A launch with all amplitudes at most 5 always stays inside that bound. The attracting two-cycle reached from the original triangle returns the two observers on both paths.</p></div></div>
</div>
<details><summary>How to read the two tracks</summary>
<p>Let a and b be the two nonconstant Fourier coefficients of the three labelled vertices. The outer angle follows a/b. In coordinates centered at the centroid and divided by b, each maximizing origin squares to −2a/b. Its phase turns half as far. This removes common rotation without permuting any labels.</p>
<p>Find 90° jumps to a perpendicular crossing. A vector moving continuously from its initial direction to the opposite must become perpendicular along the way. The square compares two moments. Its points are directions at equal radius. The angle is measured in the frame of the triangle. No planes were folded.</p>
<p>The slider spends extra samples where the angles move quickly. Whole ticks retain their order. Intermediate positions are illustrative. Two interval calculations independently check the relative returns, the absence of mergers and the turn counts. A case name gives the number of updates per cycle. Neither path is a new update law.</p></details>
</section>
<details><summary>What about the other mirror axis?""")
replace("function go(i){",r"""
const examples5=VALUES5;
let mode5=0,pick5=0;
function orbit5(){
 const model=examples5[pick5], d=model.paths[mode5], path=d.path, stride=mode5===0?192:96;
 const max=path.length-1;const slider=$('travel5');slider.max=max;
 const i=+slider.value,n=path[i],hit=d.events.includes(i);
 $('quarter5').disabled=!d.events.length;
 $('quarter5').textContent=d.events.length?(hit&&d.events.length>1?'Next 90°':'Find 90°'):'No 90°';
 function pt(r,u){return [260+r*Math.cos(2*pi*u),170-r*Math.sin(2*pi*u)]}
 const sub=i===max?'Closed':(i%stride===0?'Tick '+i/stride:mode5?'Between ticks':(i%stride<96?'Amplitude':'Phase kicks'));
 set('stage5',sub);set('counter5',Math.round(100*i/max)+'%');
 let a=line([93,170],[427,170],L,1,'3 5')+line([260,17],[260,323],L,1,'3 5');
 for(const r of [133,84])a+=dot([260,170],r,L,'none',1.5);
 for(let j=0;j<24;j++)a+=line(pt(138,j/24),pt(j%6===0?150:142,j/24),L,1.3);
 const track=(r,scale,col,offset=0)=>'<polyline points="'+path.slice(Math.max(0,i-30),i+1).map(t=>pt(r,t*scale+offset).join(',')).join(' ')+'" fill="none" stroke="'+col+'" stroke-width="3" opacity=".58"/>';
 if(hit){
   let v=[0,n/2,.5,n/2+.5,0].map(u=>pt(84,u));
   for(let k=0;k<4;k++)a+=line(v[k],v[k+1],G,1.7,'5 4');
   for(let k of [0,2])a+=dot(v[k],6,G,bg,2);
 }
 a+=track(133,1,A)+track(84,.5,G)+track(84,.5,B,.5);
 for(const [r,t,c] of [[133,n,A],[84,n/2,G],[84,n/2+.5,B]])a+=dot(pt(r,t),11,c,bg,2)+dot(pt(r,t),6,c,c);
 a+=txt([260,166],hit?'90°':i===max?'RETURN':i===0?'START':'PATH',D)+txt([260,188],i===max?(d.w%2?'SWAP':'SAME'):Math.round(100*i/max)+'%',G);
 a+=txt([412,176],'Start',D,'start')+txt([108,176],'Opposite',D,'end');
 html('d5',a);
 set('shape5',n.toFixed(3));set('halfturn5',(n/2).toFixed(3));set('period5',model.N);
 set('rotation5',(180*model.alpha/pi).toFixed(3)+'°');
 set('result5',d.w%2?'Origins exchanged':'Both labels return');
 set('scope5',hit?'Crossing '+(d.events.indexOf(i)+1)+' of '+d.events.length+'. The hollow dots mark the starting pair. Together the two pairs form a square of directions.':'Shape winding '+d.w+'. '+(pick5===1?'The two paths disagree for this orbit.':'Both paths exchange the labels.')+' Initial intensity '+model.I+'.');
 for(let j=0;j<3;j++)act('cy'+j,j===pick5);
 act('stages5',!mode5);act('chord5',mode5===1);
}
function choose5(k,m){pick5=k;mode5=m;let s=$('travel5');s.max=examples5[k].paths[m].path.length-1;s.value=s.max;orbit5()}
for(let j=0;j<3;j++)click('cy'+j,()=>choose5(j,mode5));
click('chord5',()=>choose5(pick5,1));click('stages5',()=>choose5(pick5,0));
click('start5',()=>{$('travel5').value=0;orbit5()});
click('finish5',()=>{$('travel5').value=$('travel5').max;orbit5()});
click('step5',()=>{let v=$('travel5'),s=mode5?96:192;v.value=Math.min(+v.max,(1+Math.floor(+v.value/s))*s);orbit5()});
click('quarter5',()=>{let e=examples5[pick5].paths[mode5].events,s=$('travel5');if(!e.length)return;s.value=e.find(j=>j>+s.value)??e[0];orbit5()});
$('travel5').oninput=orbit5;
function go(i){""".replace("VALUES5",json.dumps(models,separators=(',',':'))))
out=P/'Diamond_Reviewed.html'
out.write_bytes(html.encode())
print(out.name,out.stat().st_size)
