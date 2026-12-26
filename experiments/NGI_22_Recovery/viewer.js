const $=s=>document.getElementById(s),PI=Math.PI,circle=2*PI,rad=PI/180
const gold='#ffc381',green='#65e7cd',pink='#ff88aa',muted='#a5bacd',blue='#7bafff',paper='#ecf3ff'
const az=i=>90+120*i,mod=(a,n)=>(a%n+n)%n,dist=(a,b)=>Math.abs(mod(a-b+180,360)-180)

const n=x=>Number(x).toLocaleString("en-US")
const $all=key=>[...document.querySelectorAll(key)]
const set=(k,x)=>$(k).textContent=x
const arcColor='#2f5067',idle='#40596e'
function canvas(id){
 const c=$(id),w=c.clientWidth,h=c.clientHeight,d=Math.min(2,window.devicePixelRatio||1)
 c.width=Math.round(w*d);c.height=Math.round(h*d)
 const b=c.getContext('2d');b.setTransform(d,0,0,d,0,0);b.lineCap='round'
 return {b,w,h}
}
function line(b,p,q,color,z=1){
 b.beginPath();b.moveTo(...p);b.lineTo(...q);b.strokeStyle=color;b.lineWidth=z;b.stroke()
}
function arc(b,p,r,color,z=1,a=0,e=circle){
 b.beginPath();b.arc(...p,r,a,e);b.strokeStyle=color;b.lineWidth=z;b.stroke()
}
function dot(b,p,r,c){
 b.beginPath();b.arc(...p,r,0,circle);b.fillStyle=c;b.fill()
}
function text(b,p,s,c=muted,z=12,align='center'){
 b.font='500 '+z+'px "Segoe UI",sans-serif';b.textAlign=align;b.textBaseline='middle';b.fillStyle=c;b.fillText(s,...p)
}
const pos=([x,y],a,r)=>[x+r*Math.cos(a),y+r*Math.sin(a)]

let t=914,delay=14,tab='blackout',timer
const evidence={calibrated:'Pins + mirrored packets',pins:'Pins alone',accepted:'Pins + accepted packets'}
const notes={calibrated:'Use the three signed areas of each arriving triad before any rejection. The lower clock uses its own bearing to infer the phase registration.',pins:'Only lower contact times, nearest pins and pole changes survive. Both starting signs are hidden.',accepted:'The pin clocks still hear every contact. The triad is available only when the lower comparison accepts it.'}
const letter=x=>x<0?'Undecided':'ABC'[x]
const index=(id,key)=>$(id).value===key
const choose=(field,v)=>$all('[data-'+field+']').forEach(el=>el.classList.toggle('active',+el.dataset[field]===v))
function diagram(s){
 const {b,w,h}=canvas('paths'),x=j=>w*(j+.5)/3,y=73,z=h-56,a=+s.arrival,j=+s.exit
 const pin=(u,v,c,m)=>{
    dot(b,[u,v],24,c+'24');arc(b,[u,v],22,c,1.4)
    for(let i=0;i<15;i++){
       const q=circle*i/15-PI/2;line(b,pos([u,v],q,26),pos([u,v],q,29),c,1.5)
    }
    text(b,[u,v],m,c,17)
 }
 text(b,[w/2,17],'UPPER  ·  '+n(t-15)+'  ·  HIDDEN',muted,11)
 text(b,[w/2,h-10],'LOWER  ·  '+n(t)+'  ·  OBSERVED',green,11)
 for(let i=0;i<3;i++){
    line(b,[x(i),y+30],[x(i),z-30],arcColor)
    if(i===a||(j!==-1&&i!==j))continue
    const c=j===i?gold:blue
    b.beginPath();b.setLineDash(j===-1?[6,7]:[])
    b.moveTo(x(i),y+30);b.bezierCurveTo(x(i),h*.57,x(a),h*.49,x(a),z-30)
    b.lineWidth=j===i?3:1.8;b.strokeStyle=c;b.stroke();b.setLineDash([])
 }
 for(let i=0;i<3;i++){
    pin(x(i),y,j===i?gold:i===a||j>=0?idle:blue,'ABC'[i])
    pin(x(i),z,i===a?green:idle,'ABC'[i])
 }
 const p=[x(a),z-32];line(b,p,[p[0]-5,p[1]-8],green,2);line(b,p,[p[0]+5,p[1]-8],green,2)
}
function outage(){
 const mode=$('input').value,cohort=$('cohort').value
 const s=data.examples.find(r=>+r.t===t&&+r.deadline===delay&&r.mode===mode)
 const selected=data.tests.filter(r=>r.cohort===cohort&&+r.deadline===delay)
 const row=selected.find(r=>r.mode===mode)
 choose('delay',delay);choose('contact',t)
 set('now','Tick '+n(t));set('pin','Lower '+letter(+s.arrival))
 set('exit',+s.exit<0?'Undecided':'Upper '+letter(+s.exit));set('change',['Open question','Held','Reversed'][+s.change+1])
 $('prev').disabled=t===data.times[0];$('next').disabled=t===data.times.at(-1)
 set('target','Upper tick '+n(s.k)+' · readings through '+n(t+delay))
 const cone=+s.cone>=0?'The packet by itself constrains the exit to '+letter(+s.cone)+'. ':mode==='pins'?'No packet was read. ':'No unique pin came from this packet alone. '
 set('exampleNote',cone+(+s.exit<0?'Both routes remain possible for this reader.':+s.cone<0?'With the surrounding contact history, only upper '+letter(+s.exit)+' remains.':'The pin history is consistent with this route.'))
 $('truth').hidden=!$('grade').checked
 set('truth','Grader · Upper '+letter(+s.gradeExit)+' · pole '+(+s.gradeTurn?'reversed':'held'))
 diagram(s)
 set('what',notes[mode]);set('timeHint',delay?'Allow up to '+delay+' ticks of later lower observations.':'Stop as soon as this return arrives.')
 set('cohortLabel',cohort==='fresh'?'128 fresh preparations':'256 original preparations')
 const pct=100*row.exits/row.seen
 set('percentage',pct.toFixed(2)+'%');$('bar').style.width=pct+'%'
 set('heard',n(row.seen));set('flips',n(row.flips)+' / '+n(row.actualFlips));set('holds',n(row.holds))
 $('rows').innerHTML=Object.keys(evidence).map(k=>{
    const a=selected.find(r=>r.mode===k)
    return '<tr class="'+(k===mode?'on':'')+'"><td><button data-mode="'+k+'">'+evidence[k]+'</button></td><td>'+n(a.exits)+'</td><td>'+n(a.seen-a.exits)+'</td><td>'+n(a.flips)+'</td><td>'+n(+a.wrong + +a.badEvent)+'</td></tr>'
 }).join('')
 const inv=data.model.find(r=>r.cohort===cohort&&r.mode==='angle'&&+r.wait===14)
 set('own',n(inv.exits)+' / '+n(inv.seen));set('ownNote','Exits identified using up to 14 extra ticks, with '+n(inv.wrong)+' wrong calls. This comparison always uses the full wait.')
}
function trace(i){
 const {b,w,h}=canvas('timeline22'),x=u=>24+(w-48)*(u-894)/32,y=u=>u%2?49:107
 for(const k of [894,895])line(b,[x(894),y(k)],[x(926),y(k)],idle)
 for(const k of [894,898]){
    const a=k+15
    if(i<a)continue
    const c=k===894?green:gold
    line(b,[x(k),y(k)],[x(a),y(a)],c,2)
 }
 for(const r of data.tape.rows){
    if(r.t<894||r.t>i)continue
    const a=r.t,c=a===896?pink:a%2?blue:green
    dot(b,[x(a),y(a)],r.observation?5:2.4,r.observation?c:idle)
    if([894,896,898,909,913].includes(a)){
       const offset=a%2?-20:20
       text(b,[x(a),y(a)+offset],a,c,10)
       text(b,[x(a),y(a)+offset*1.83],a===896?'?':r.observation.nearest+' / '+r.observation.arrival,c,10)
    }
 }
 line(b,[x(i),35],[x(i),121],paper,1)
 arc(b,[x(896),y(896)],8,pink,2)
}
function branch(v){
 const {b,w,h}=canvas('branches')
 const x=45,z=w-45,y=t=>t>0?46:h-35
 text(b,[x,13],'BEFORE',muted,11);text(b,[z,13],'AFTER',muted,11)
 for(const q of v.before)for(const p of v.after)if(v.flip.includes(+(q!==p))){
     line(b,[x,y(q)],[z,y(p)],p===q?blue:gold,2.4)
 }
 for(const [which,u] of [[v.before,x],[v.after,z]])for(const s of [-1,1]){
   dot(b,[u,y(s)],17,which.includes(s)?green:idle)
   text(b,[u,y(s)],s===1?'+':'−','#081420',21)
 }
 text(b,[w/2,h-9],'Hold',blue,11,'right');text(b,[w/2+7,h-9],'Reversal',gold,11,'left')
}
function missed(){
 const i=+$('cursor').value,r=data.tape.rows.find(v=>v.t===i),v=r.belief
 set('tick','Tick '+i);choose('time',i);trace(i);branch(v)
 set('sample',r.observation?(r.end==='L'?'Lower':'Upper')+' · nearest '+r.observation.nearest+' · heard '+r.observation.arrival+' · '+(r.observation.flip?'reversed':'held'):'No visible contact at this tick')
 const known=v.flip.length===1
 set('event',known?'Reversal established':'Hold or reversal')
 $('event').style.color=known?green:gold
 const signs=ss=>ss.map(x=>x>0?'+':'−').join(' or ')
 set('before',signs(v.before));set('after',signs(v.after));set('possible',v.launch.join(' · '))
 set('why',known?'Only the lower opportunity at tick 896 can account for the change of sign. The exact exit is still unresolved.':i>=909?'The earlier sign is known. The later sign has two possibilities.':'The contact at 896 is absent. A blank reading alone cannot tell us whether the pole changed.')
 set('first',i>=909?'At 894 the nearest pin was C. At 909 the upper clock heard B. The lower launch sign at 894 was C − B = +1.':'Waiting for evidence of the earlier sign.')
 set('second',i>=913?'At 898 the nearest pin was A. At 913 the upper clock heard C, giving A − C = +1 modulo 3. The observed flip at 898 means the sign was −1 just before it.':'The second link is still incomplete.')
 const g=data.tape.grader
 $('hidden').hidden=!$('reveal').checked
 set('hidden','Grader · pole '+(g.flip?'reversed':'held')+' · launch '+g.launch+' · message '+g.verdict)
 $('back').disabled=i===896;$('forward').disabled=i===926
}
function stop(){clearInterval(timer);timer=null;set('play','▶ Replay')}
function render(){if(tab==='blackout')outage();else missed()}
function page(v){
 stop();tab=v
 $('blackout').hidden=v!=='blackout';$('missing').hidden=v!=='missing'
 $('outage').setAttribute('aria-pressed',String(v==='blackout'));$('lost').setAttribute('aria-pressed',String(v==='missing'))
 render()
}
$('outage').onclick=()=>page('blackout');$('lost').onclick=()=>page('missing')
$('prev').onclick=()=>{t=data.times[data.times.indexOf(t)-1];render()}
$('next').onclick=()=>{t=data.times[data.times.indexOf(t)+1];render()}
$('input').oninput=$('cohort').oninput=$('grade').oninput=render
for(const b of $all('[data-delay]'))b.onclick=()=>{delay=+b.dataset.delay;render()}
for(const b of $all('[data-contact]'))b.onclick=()=>{t=+b.dataset.contact;render()}
$('rows').onclick=e=>{const q=e.target.closest('button');if(q){$('input').value=q.dataset.mode;render()}}
function setTime(v){stop();$('cursor').value=v;render()}
$('cursor').oninput=()=>setTime(+$('cursor').value)
$('reveal').oninput=render
$('back').onclick=()=>setTime(+$('cursor').value-1)
$('forward').onclick=()=>setTime(+$('cursor').value+1)
for(const b of $all('[data-time]'))b.onclick=()=>setTime(+b.dataset.time)
$('play').onclick=()=>{
 if(timer)return stop()
 setTime(896);set('play','Ⅱ Pause')
 timer=setInterval(()=>{const k=+$('cursor').value+1;$('cursor').value=k;render();if(k>=913)stop()},300)
}
$('coverage').innerHTML=[0,2,4,8,15].map(j=>'<tr><td>'+j+' ticks</td><td>'+n(data.pilot['at'+j])+'</td><td>'+n(data.pilot.seen-data.pilot['at'+j])+'</td><td>'+data.pilot.wrong+'</td></tr>').join('')
window.addEventListener('resize',render)
page(location.hash==='#896'?'missing':'blackout')
