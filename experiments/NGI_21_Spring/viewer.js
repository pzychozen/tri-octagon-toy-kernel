const $=s=>document.getElementById(s),PI=Math.PI,circle=2*PI,rad=PI/180
const gold='#ffc381',green='#65e7cd',pink='#ff88aa',muted='#a5bacd',blue='#7bafff',paper='#ecf3ff'
const az=i=>90+120*i,mod=(a,n)=>(a%n+n)%n,dist=(a,b)=>Math.abs(mod(a-b+180,360)-180)
const sign=x=>x>0?'+':'−',name=p=>p?(p[0]==='U'?'Upper ':'Lower ')+p[1]:'—',n=x=>Number(x).toLocaleString('en-US')
function label(k,x){$(k).textContent=x}
let t=2204,model=null,timer=null,view='listen'
const {sensor,grade}=data.tape
// This function has no grader, departure, due-flight or caller identity inputs.
function decode(inputs,mode){
 const poles={L:1,U:1},held=[],obs=[]
 let previous=null
 for(const v of inputs){
    if(!v){previous=null;held.push({...poles});obs.push(null);continue}
    const [end,a,old,current]=v,flip=old!==current
    const changed=mode==='stale'?previous===end:mode==='reverse'?!flip:flip
    previous=flip?end:null
    const nearest=mod(Math.floor((a-30+1e-10)/120),3)
    const avail=[0,1,2].filter(j=>dist(az(j),a)<=82+1e-9).sort((i,j)=>+(j===nearest)-+(i===nearest))
    const index=avail.length===1||mode==='nearest'||changed?0:1
    const vpin=mode==='sure'&&avail.length===2?'':end+'ABC'[avail[index]]
    if(changed)poles[end]*=-1
    obs.push({vpin,end,avail,changed,a})
    held.push({...poles})
 }
 return {held,obs}
}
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
function mark(i,j){
 if(i<0)return ''
 if(j===2)return model.obs[i]?.vpin||''
 return $('blind').checked?'':grade[i][j]
}
function clocks(){
 const {b,w,h}=canvas('pins'),R=Math.min(w/6.95,h*.39),show=!$('blind').checked
 for(let j=0;j<3;j++){
   const o=[(j+.5)*w/3,h*.48]
   dot(b,o,R+7,'#0b1724')
   for(let a=0;a<15;a++){
      const angle=circle*a/15-PI/2
      line(b,pos(o,angle,R*.43),pos(o,angle,R*1.03),a===0?'#8299ab':'#25384b',a===0?2:1)
   }
   for(let row=0;row<3;row++){
      if(!show&&row<2)continue
      const r=R*(!show?.88:1-row*.226),c=[gold,green,pink][row]
      arc(b,o,r,c+'5c',1.25)
      for(let age=14;age>=0;age--){
         const a=circle*age/15-PI/2,p=pos(o,a,r),v=mark(t-age,row)
         if(v[1]!=='ABC'[j])continue
         if(!age){dot(b,p,Math.max(6,R*.10),c+'47');line(b,pos(o,a,R*.35),p,c,2)}
         dot(b,p,Math.max(2.8,R*.045),c)
         if(R>75)text(b,pos(o,a,r+11),v[0],c,9)
      }
   }
   text(b,o,'ABC'[j],paper,Math.min(30,R*.42))
   text(b,[o[0],o[1]+R+21],['90°','210°','330°'][j],muted,12)
 }
 $('steps').innerHTML=Array.from({length:15},(_,i)=>{
  const k=t-14+i
  return '<button data-go="'+k+'" '+(k<0?'disabled':'')+' class="'+(k===t?'active':'')+'">'+['gold','green','rose'].map((c,j)=>'<b '+(j===2?'':'data-grade')+' class="'+c+'">'+(mark(k,j)||'·')+'</b>').join('')+'<small>'+(k>=0?k:'')+'</small></button>'
 }).join('')
}
function wheel(){
 const {b,w,h}=canvas('sweep'),o=[w/2,h/2+4],r=Math.min(h*.38,w*.32)
 for(let j=0;j<3;j++){
   const a=-az(j)*rad,color=[green,gold,blue][j],p=pos(o,a,r)
   arc(b,o,r-6*j,color+'b0',4,a-82*rad,a+82*rad)
   line(b,o,p,color+'70')
   text(b,pos(o,a,r+15),'ABC'[j],color,14)
 }
 const k=model.obs[t]
 if(k){const p=pos(o,-k.a*rad,r);line(b,o,p,pink,2.5);dot(b,p,5,pink)}
 dot(b,o,4,paper)
}
function inverse(i){
 const x=model.obs[i],method=$('source').value
 if(!x)return {v:'',message:'No observed arrival. A blank cannot distinguish a blocked flight from no launch.'}
 if(!x.vpin)return {v:'',message:'The reader abstained in the overlap.'}
 const side=x.end==='U'?'L':'U'
 if(method==='times'||method==='later'){
   const a=data.letters[i][+(method==='later')]
   return {v:a?side+a:'',message:(method==='later'?'Retrospective. This uses later returns. ':'Only evidence through this tick. ')+(a?'One source letter remains.':'Two source letters remain possible.')}
 }
 const s=method==='current'?i:i-15,p=model.held[s][side]
 const letter='ABC'[mod('ABC'.indexOf(x.vpin[1])+p,3)]
 return {v:side+letter,message:'At '+n(s)+' the reconstructed '+(side==='U'?'upper':'lower')+' pole was '+sign(p)+'. '+(method==='current'?'This control uses the current sign, which may have changed.':'Add that sign to the arrival letter, wrapping A, B, C.')}
}
function scores(){
 model=decode(sensor,$('sensor').value)
 const disabled=$('sensor').value!=='local'
 for(const op of $('source').options)if(['times','later'].includes(op.value))op.disabled=disabled
 if(disabled&&$('source').selectedOptions[0].disabled)$('source').value='delay'
 let good=0,bad=0,decline=0
 model.obs.forEach((x,i)=>{if(x){if(!x.vpin)decline++;else if(x.vpin===grade[i][1])good++;else bad++}})
 label('good',n(good));label('bad',n(bad));label('decline',n(decline))
}
function render(){
 if(view==='spring')return wire()
 const x=model.obs[t],src=inverse(t),blind=$('blind').checked
 $('listen').classList.toggle('noOuter',blind)
 $('time').value=t;label('tValue',n(t))
 for(const v of document.querySelectorAll('[data-at]'))v.classList.toggle('active',+v.dataset.at===t)
 clocks();wheel()
 label('heard',x?name(x.vpin)||'—':'No pulse')
 label('pole',x?sign(sensor[t][2])+' → '+sign(sensor[t][3]):'—')
 label('eligible',x?x.avail.map(j=>'ABC'[j]).join(' and '):'—')
 label('degrees',x?x.a.toFixed(8)+'°':'—')
 label('verdict',grade[t][2]||'—');label('actual',x?name(grade[t][3]):'—')
 label('sensorRoute',src.v?name(src.v)+' · tick '+n(t-15):'No unique source')
 label('logic',src.message)
 label('tip',x?(x.avail.length===2?'Two pins overlap. ':'Only one pin is in reach. ')+
   ('The nearest is '+'ABC'[x.avail[0]]+'. ')+(x.vpin?'The reader recorded '+name(x.vpin)+'.':'The reader left the slot blank.'):'No contact pulse at this tick.')
 $('witness').innerHTML=[2204,2258].map(i=>'<tr class="'+(t===i?'chosen':'')+'"><td><button data-go="'+i+'">'+n(i)+'</button></td><td>'+sensor[i][1].toFixed(6)+'°</td><td>'+sign(sensor[i][2])+' → '+sign(sensor[i][3])+'</td><td class="rose">'+(model.obs[i].vpin||'—')+'</td><td>'+ (inverse(i).v||'—')+'</td><td data-grade>'+grade[i][3]+'</td></tr>').join('')
}
function stats(){
 const sel=$('stress').value,k=$('kind').value
 const q=data.summary.find(x=>x.kind===k&&x.arm+x.loss===sel)
 label('outcome',q.hit+' of 128 synchronized')
 $('resultsBar').innerHTML=['hit','wrong','wait'].map((name,i)=>'<span style="width:'+100*q[name]/128+'%;background:'+ [green,pink,'#455d70'][i]+'"></span>').join('')
 $('results').innerHTML=Object.entries({'Wrong corrections':q.wrong,'Unresolved':q.wait,'Median successful tick':q.med||'—','Reports sent':q.reports,'Reports decoded':q.decoded,'Replies decoded':q.valid,'Spring contacts':n(q.on),'Residual reads':n(q.samples)}).map(([k,v])=>'<div class="row line"><span>'+k+'</span><b>'+v+'</b></div>').join('')
}
function wire(){
 const k=$('kind').value,s=data.clocks[k],a=s.trace,t0=+$('cursor').value
 const i=Math.min(t0,a.length-1),r=a[i],{b,w,h}=canvas('packets')
 label('method',k==='duration'?'Each sweep carries two bits in one to four spring contacts. The reply uses the same spring in reverse.':'Each permitted opening can carry one bit. Silence means zero, a spring pulse means one. The end masks keep their original cadence.')
 const x=i=>10+i*(w-20)/a.length
 for(let j=0;j<2;j++){
   const y=46+70*j,c=j?gold:green
   text(b,[10,y-27],j?'Outer → inner · reply':'Inner → outer · pin report',c,12,'left')
   for(const [m,row] of a.entries()){
     const on=+row[j?'readAtInner':'readAtOuter']
     b.fillStyle=on?c:'#25394d';b.fillRect(x(m),y+(on?0:9),Math.max(1,x(m+1)-x(m)-.5),on?21:3)
   }
 }
 for(let j=0;j<=4;j++){const k=Math.floor((a.length-1)*j/4);text(b,[x(k),153],k,muted,11)}
 line(b,[x(i),30],[x(i),140],whiteColor,1.4)
 label('clock','Tick '+i);label('inside',r.innerSlot);label('outside',r.outerSlot);label('survivors',i>=s.first?1:r.candidates)
 label('packetInfo',i>=s.ack?'Reply decoded. Add '+s.answer+' slots to the inner dial, modulo 15.':i>=s.first?'The outer reader found a single offset. The inner clock is waiting for its answer.':'No completed report yet. The inner clock records 15 slots at tick 29.')
 const p=data.pulses[+$('slot').value]
 label('slotRead',p.slot+' / 14')
 $('symbol').innerHTML=Array.from({length:35},(_,j)=>'<i style="flex:1;border-radius:2px;background:'+(j>=+p.first&&j<=+p.last?green:'#23394e')+'"></i>').join('')
 label('symbolText','Scale '+(+p.scale).toFixed(6)+' gives '+p.count+' contacts. Halve the count and subtract one to recover slot '+p.slot+'.')
 stats()
}
const whiteColor='#ffffff'
function stop(){clearInterval(timer);timer=null;label('play','▶ Play')}
function go(i){stop();t=Math.min(4999,Math.max(0,i));render()}
function page(v){
 stop();view=v;$('listen').hidden=v!=='listen';$('spring').hidden=v!=='spring'
 $('observe').setAttribute('aria-pressed',String(v==='listen'));$('link').setAttribute('aria-pressed',String(v==='spring'))
 render()
}
$('observe').onclick=()=>page('listen');$('link').onclick=()=>page('spring')
$('play').onclick=()=>{if(timer)return stop();label('play','Ⅱ Pause');timer=setInterval(()=>{t=(t+1)%5000;render()},220)}
$('prev').onclick=()=>{let i=t-1;while(i>0&&!sensor[i])i--;go(i)}
$('next').onclick=()=>{let i=t+1;while(i<4999&&!sensor[i])i++;go(i)}
$('time').oninput=()=>go(+$('time').value)
$('sensor').oninput=()=>{scores();render()}
$('source').oninput=$('blind').oninput=render
$('listen').onclick=e=>{const q=e.target.closest('[data-go],[data-at]');if(q)go(+(q.dataset.at||q.dataset.go))}
function seek(pos){$('cursor').value=pos;wire()}
$('kind').oninput=()=>{const s=data.clocks[$('kind').value];$('cursor').max=s.ack;seek(s.first)}
$('cursor').oninput=$('stress').oninput=$('slot').oninput=wire
$('prevBit').onclick=()=>seek(+$('cursor').value-1);$('nextBit').onclick=()=>seek(+$('cursor').value+1)
$('first').onclick=()=>seek(data.clocks[$('kind').value].first)
$('reply').onclick=()=>seek(data.clocks[$('kind').value].ack)
window.addEventListener('resize',render)
scores();page(location.hash==='#spring'?'spring':'listen')
