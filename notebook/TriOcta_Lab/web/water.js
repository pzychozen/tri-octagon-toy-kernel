import {setup,plot,palette} from './scene.js'
import {arrows,sheet,cycle,estimate,stages,lift,detector} from './sheets.js'
const $=id=>document.getElementById('wt'+id)
const tau=2*Math.PI,[mint,gold,blue,pink]=palette,dim='#9aafc7'
const colors=[['#789cfc','#ffffff','#ff7e85'],['#112333',gold,mint],['#15253c',mint],['#ffb464','#21384d','#66d8c4']]
const keys=[['−1','Neutral','+1'],['Polar','Face A','Face B'],['0','1'],['Eightfold','Middle','Sixfold']]
const series=[['net','|M| / 3',blue],['S','|S|',mint],['contrast','A − B',gold]]
const fmt=(n,d=3)=>n==null?'—':n.toFixed(d), percent=n=>fmt(100*n,2)+'%'
const count=n=>n.toLocaleString('en-US')
const clamp=(v,l,h)=>Math.max(l,Math.min(h,v))
const swatch=(label,col)=>'<span><i style="background:'+col+'"></i>'+label+'</span>'
const row=(k,v,c='')=>'<div class="row"><span>'+k+'</span><b style="color:'+c+'">'+v+'</b></div>'
const line=(a,b,c)=>row(a,percent(b),c)+'<div class="wtRail"><div style="background:'+c+';width:'+100*b+'%"></div></div>'

// The phase statistics always use three unit phasors. Only optics accepts amplitudes.
export function probe(ph,w=[1,1,1]){
  if(!ph||ph.some(v=>!Number.isFinite(v)))return null
  let x=0,y=0,sx=0,sy=0,c6=0,c8=0
  for(const t of ph){
    x+=Math.cos(t);y+=Math.sin(t);sx+=Math.cos(3*t);sy+=Math.sin(3*t)
    c6+=Math.cos(6*t);c8+=Math.cos(8*t)
  }
  const M=Math.hypot(x,y),d6=1-c6/3,d8=1-c8/3
  const r=Math.max(...w)
  if(!(r>0)||!isFinite(r))return null
  const v=w.map(n=>n/r),den=3*v.reduce((a,b)=>a+b*b,0)
  const [center,A,B]=[0,1,-1].map(sign=>{
    let re=0,im=0
    for(let j=0;j<3;j++){
      const t=ph[j]-sign*j*tau/3
      re+=v[j]*Math.cos(t);im+=v[j]*Math.sin(t)
    }
    return (re*re+im*im)/den
  })
  return {M,net:M/3,S:Math.hypot(sx,sy)/3,P:M<.3?0:x>0?1:-1,d6,d8,
    regime:d6<.2?2:d8<.2&&d6>.2?0:1,center,A,B,contrast:A-B}
}
function maps(data,meta,rule,metric){
  const {domains:n,steps:T}=meta
  const surface=document.createElement('canvas')
  surface.width=T;surface.height=n
  const ctx=surface.getContext('2d'),im=ctx.createImageData(T,n)
  const rgb=colors[metric].map(s=>[1,3,5].map(i=>parseInt(s.slice(i,i+2),16)))
  const neutral=[]
  for(let k=0;k<T*n;k++){
    const j=3*(k+rule*T*n),a=data[j],b=data[j+1],c=data[j+2]
    const x=Math.cos(a)+Math.cos(b)+Math.cos(c),y=Math.sin(a)+Math.sin(b)+Math.sin(c)
    const zero=x*x+y*y<.09
    if(zero)neutral.push(k)
    let color
    if(metric===0)color=rgb[zero?1:x>0?2:0]
    if(metric===1)color=rgb[zero?(Math.sin(b-a)+Math.sin(c-b)+Math.sin(a-c)>0?1:2):0]
    if(metric===2){
      const u=Math.hypot(Math.cos(3*a)+Math.cos(3*b)+Math.cos(3*c),Math.sin(3*a)+Math.sin(3*b)+Math.sin(3*c))/3
      color=rgb[0].map((x,l)=>x+(rgb[1][l]-x)*u*u)
    }
    if(metric===3){
      const d6=1-(Math.cos(6*a)+Math.cos(6*b)+Math.cos(6*c))/3
      const d8=1-(Math.cos(8*a)+Math.cos(8*b)+Math.cos(8*c))/3
      color=rgb[d6<.2?2:d8<.2&&d6>.2?0:1]
    }
    const i=4*((k%n)*T+Math.floor(k/n))
    im.data[i]=color[0];im.data[i+1]=color[1];im.data[i+2]=color[2];im.data[i+3]=255
  }
  ctx.putImageData(im,0,0)
  return {surface,neutral}
}
function drawMaps(meta,tiles,rule,time,site,metric){
  const {c,w,h}=setup($('Canvas')),l=40,r=w-15,W=r-l,H=(h-94)/2
  const {steps:T,domains:n}=meta
  if(H<1||W<1)return []
  c.font='12px Consolas,monospace'
  return tiles.map(({surface,neutral},k)=>{
    const y=30+k*(H+40),active=rule===k
    c.fillStyle=active?mint:'#c0ccdc';c.textAlign='left'
    c.fillText((active?'● ':'○ ')+meta.rules[k]+(k?'  −0.12':'  +0.12'),l,y-11)
    c.textAlign='right';c.fillStyle=dim
    c.fillText(count(neutral.length)+' neutral',r,y-11)
    c.imageSmoothingEnabled=metric!==1
    c.drawImage(surface,l,y,W,H)
    if(metric===1){
      // Cache the sparse overlay. Individual events can be smaller than one display pixel.
      const tile=tiles[k]
      if(!tile.dots||tile.dots.width!==Math.ceil(W)||tile.dots.height!==Math.ceil(H)){
        const dots=document.createElement('canvas')
        dots.width=Math.ceil(W);dots.height=Math.ceil(H)
        const dc=dots.getContext('2d')
        dc.imageSmoothingEnabled=false
        for(const i of neutral){
          const t=Math.floor(i/n),d=i%n
          dc.drawImage(surface,t,d,1,1,W*(t+.5)/T-.75,H*(d+.5)/n-.75,1.5,1.5)
        }
        tile.dots=dots
      }
      c.drawImage(tile.dots,l,y)
    }
    for(const d of [0,Math.floor(n/2),n-1])c.fillText(d,l-7,y+5+(H-8)*d/(n-1))
    c.strokeStyle=active?mint:'#3c5268';c.strokeRect(l-.5,y-.5,W+1,H+1)
    const X=l+W*(time+.5)/T,Y=y+H*(site+.5)/n
    c.save();c.globalAlpha=active?1:.62
    for(const [color,width] of [['#08121e',3],['#fff',1]]){
      c.strokeStyle=color;c.lineWidth=width;c.beginPath()
      c.moveTo(X,y);c.lineTo(X,y+H);c.moveTo(l,Y);c.lineTo(r,Y);c.stroke()
      c.beginPath();c.arc(X,Y,5,0,tau);c.stroke()
    }
    c.restore()
    if(k===1)for(let j=0;j<=4;j++){
      c.textAlign=j===0?'left':j===4?'right':'center'
      c.fillText(1+Math.round(j*(T-1)/4),l+W*j/4,y+H+18)
    }
    return {l,y,W,H}
  })
}
export function waterLab({api,notice,save,current,inspect,locate}){
  const root=document.getElementById('water'),viewport=root.querySelector('.viewport')
  const menus=[...root.querySelectorAll('[data-wview]')]
  let source='',requested='',meta,data,balanced,live,view='maps',frame=0,site=0,rule=0,T=0,n=0
  let tiles=[],boxes=[],trace,playing=false,then=0,serial=0,drag=null,loaded=false
  let cam={az:-.65,el:.58}
  let profile=false,degree=0
  const angular=()=>view==='sheet'&&profile
  const amp=()=>source==='live'&&$('Weights').selectedIndex===1
  function pause(){playing=false;$('Play').textContent='▶'}
  function refresh(runs){
    const wanted=requested||source||$('Source').value
    const pairs=runs.filter(r=>r.key==='water'&&r.status==='complete')
    const options=pairs.map(r=>new Option(r.params.preset+' · '+r.params.seed+' · '+r.created.slice(11),r.id))
    options.push(new Option('Balanced SRG · flip off','srg'))
    if(current().run)options.push(new Option('Recorded Ω · Observatory','live'))
    $('Source').replaceChildren(...options)
    if(options.some(x=>x.value===wanted))$('Source').value=wanted
    document.querySelector('[data-tab=water]').disabled=false
  }
  function settings(){
    const p=$('Preset').value
    const [size,noise,lam,eps]=p==='Low noise'?['200 × 2,000',.04,.05,0]:p==='High noise'?['200 × 1,500',.15,.07,0]:['100 × 1,000',.08,.15,.05]
    $('Params').textContent=size+' · σ '+noise+' · λ '+lam+' · ε '+eps
  }
  function configure(tool){
    $('Preset').replaceChildren(...tool.choices.preset.map(p=>new Option(p,p)))
    settings()
  }
  function metric(){
    const m=$('Metric').selectedIndex
    if(meta)tiles=[0,1].map(k=>maps(data,meta,k,m))
    $('MapLegend').innerHTML=keys[m].map((s,k)=>swatch(s,colors[m][k])).join('')+'<span>Domain ↓ &nbsp; Update →</span>'
  }
  function stats(){
    if(!meta)return
    const a=meta.summary[rule]
    $('Rule').value=rule
    $('Stats').innerHTML=row('Neutral / total',count(a.neutral)+' / '+count(a.samples))+
      row('Face A / B',count(a.A)+' / '+count(a.B))+row('Lowest neutral |S|',fmt(a.min_neutral_S,4))+
      row('Sixfold gate',percent(a.hexagonal/a.samples))+row('Direct flips',count(a.direct))+row('Via neutral',count(a.via_neutral))
    $('NextZero').disabled=$('PrevZero').disabled=!tiles[rule].neutral.length
  }
  function transform(i){
    let ph,w=[1,1,1]
    if(meta){
      const j=((rule*T+i)*n+site)*3
      ph=[data[j],data[j+1],data[j+2]]
    }else if(source==='srg'){
      const a=balanced.real[4*i],b=balanced.imag[4*i]
      ph=[0,1,2].map(k=>Math.atan2(b[k],a[k]))
    }else{
      const s=live.run.series
      const mags=[s.mag0[i],s.mag1[i],s.mag2[i]]
      ph=[s.arg0[i],s.arg1[i],s.arg2[i]]
      if(mags.some(x=>!(x>0)||!isFinite(x))||ph.some(x=>!Number.isFinite(x)))return {ph:null,w}
      if(amp())w=mags
    }
    if($('Swap').checked){[ph[1],ph[2]]=[ph[2],ph[1]];[w[1],w[2]]=[w[2],w[1]]}
    if($('Rotate').checked)ph=ph.map(t=>t+Math.PI/3)
    return {ph,w}
  }
  function traceData(){
    trace={t:[],net:[],S:[],contrast:[],all:[]}
    for(let i=0;i<T;i++){
      const {ph,w}=transform(i),v=probe(ph,w)
      trace.t.push(source==='live'?live.run.series.t[i]:meta?i+1:i)
      for(const [k] of series)trace[k].push(v?.[k]??null)
      trace.all.push({ph,v})
    }
  }
  function values({ph,v}){
    arrows($('Arrows'),ph)
    detector($('Triangle'),v)
    if(!v){
      $('Values').textContent='Phase undefined at a missing or zero channel.'
      $('Faces').textContent=$('Bound').textContent=''
      return
    }
    $('Values').innerHTML=row('Polarity P',v.P===0?'Neutral':v.P>0?'+1':'−1',v.P===0?mint:'')+
      row('Phase sum |M|',fmt(v.M,4))+row('Coherence |S|',fmt(v.S,4),mint)+
      row('d₆ / d₈',fmt(v.d6)+' / '+fmt(v.d8))+row('Regime',keys[3][v.regime])
    $('Faces').innerHTML=line('Center',v.center,blue)+line('Face A',v.A,gold)+line('Face B',v.B,mint)+
      row('A − B',fmt(v.contrast,4),v.contrast>0?gold:mint)
    $('Bound').textContent=amp()?'Recorded amplitudes · phase-only face bound off':v.P===0?
      'Neutral · |S| > 0.901 · '+(v.A>v.B?'A':'B')+' > 97.76%':'Unit phases · x = 1, y = 0'
  }
  function draw(){
    if(root.hidden||!loaded)return
    const item=trace.all[frame]
    if(view==='maps'){
      boxes=drawMaps(meta,tiles,rule,frame,site,$('Metric').selectedIndex)
    }else if(view==='sheet'){
      const m=$('Surface').selectedIndex,N=+$('N').value
      sheet($('Canvas'),item.ph,m,N,cam,angular()?degree*Math.PI/180:null)
      $('Rank').textContent=(N===6?'Rank 1':'Rank 2')+(item.ph?' · mean S error '+estimate(item.ph,N).toExponential(1):'')
    }else{
      const k=$('Stage').selectedIndex,d=+$('Blur').value
      cycle($('Canvas'),item.ph,k,d)
      $('Explanation').textContent=stages[k][1]
      $('Blur').disabled=k<3;$('Degree').textContent=k<3?'':d+'° blur'
    }
    $('Domain').value=site;$('Site').textContent=site+' / '+(n-1)
    $('Time').value=frame;$('Num').textContent=meta?'u '+(frame+1):'#'+frame
    values(item)
    if(angular()){
      const t=Array.from({length:361},(_,j)=>j-180)
      const mode=$('Surface').selectedIndex
      const scalar=mode>0&&mode<4
      const h=t.map(a=>item.ph?lift(item.ph,.244+a*Math.PI/180,scalar?mode:0):null)
      const sq=t.map((a,j)=>item.ph?(scalar?2*h[j]**2:lift(item.ph,.244+a*Math.PI/180,4)):null)
      const j=degree+180
      $('Track').textContent='Angle '+degree+'°'
      $('Legend').innerHTML=swatch((scalar?'h':'Mean h')+' '+fmt(h[j]),mint)+swatch((scalar?'2h²':'2 mean(h²)')+' '+fmt(sq[j]),gold)
      plot($('Plot'),{t,h,sq},[['h','',mint],['sq','',gold]],new Set(),j)
    }else{
      $('Track').textContent=meta?meta.rules[rule]+' · domain '+site:source==='srg'?'SRG transfer':'Ω · time'
      plot($('Plot'),trace,series,new Set(),frame)
    }
  }
  function rebuild(){if(!loaded)return;traceData();stats();draw()}
  function display(name){
    view=name
    $('Axis').hidden=view!=='sheet'
    $('History').classList.toggle('on',!profile)
    $('Profile').classList.toggle('on',profile)
    if(!angular())$('Legend').innerHTML=series.map(([,k,c])=>swatch(k,c)).join('')
    menus.forEach(b=>{b.classList.toggle('on',b.dataset.wview===view);b.disabled=b.dataset.wview==='maps'&&!meta})
    for(const [key,active] of Object.entries({Metric:'maps',MapLegend:'maps',Surface:'sheet',SheetBar:'sheet',Stage:'cycle',CycleBar:'cycle'}))$(key).hidden=view!==active
    $('Canvas').style.cursor=view==='maps'?'crosshair':view==='sheet'?'grab':'default'
    draw()
  }
  async function open(){
    pause()
    const id=requested||$('Source').value
    requested=''
    if(!id)return
    if(loaded&&id==='live'&&id===source&&live.shown===current().shown){position(current().index);return}
    if(loaded&&id===source&&source!=='live'){draw();return}
    const token=++serial
    loaded=false
    viewport.dataset.loading='Reading phase history…'
    $('CSV').disabled=true
    try{
      let info=null,a=null
      if(id==='srg'){
        if(!balanced)balanced=(await api('api/srg',{launch:'Balanced',sector:'Positive',steps:24,half_life:3})).off
      }else if(id!=='live'){
        const base='files/'+id+'/'
        info=await api(base+'water.json')
        const res=await fetch('/'+base+'angles.npy')
        if(!res.ok)throw Error('Could not read the angle history.')
        const buf=await res.arrayBuffer()
        a=new Float64Array(buf,info.header)
        if(info.dtype!=='<f8'||a.length!==6*info.domains*info.steps)throw Error('Invalid water history.')
      }
      if(serial!==token)return
      meta=info;data=a;source=id;live=current();tiles=[]
      $('Source').value=id
      $('Ring').hidden=!meta;$('Other').hidden=!!meta
      $('WeightLabel').hidden=$('Locate').hidden=id!=='live'
      $('Rotate').checked=$('Swap').checked=false
      $('Speed').value=id==='srg'?'1':'50'
      $('Weights').selectedIndex=0
      if(meta){
        n=meta.domains;T=meta.steps;rule=0
        $('Preset').value=meta.preset;$('Seed').value=meta.seed;settings()
        $('Domain').max=n-1
        metric()
        const list=tiles[0].neutral
        const k=list[Math.floor(list.length/2)]??Math.floor(n*T/2)
        frame=Math.floor(k/n);site=k%n
      }else{
        n=1;site=0
        T=id==='srg'?25:live.run.series.t.length
        frame=id==='srg'?4:Math.min(T-1,live.index)
        $('Origin').textContent=id==='srg'?'Balanced launch · positive row. Compare transfers 4 and 5 with the flip off.':
          'Loaded Ω · seed '+live.run.params.seed+' · g '+live.run.params.g+' · λ '+live.run.params.lambda_phase
      }
      $('Time').max=T-1
      loaded=true;$('CSV').disabled=false
      traceData();stats()
      display(meta?'maps':'sheet')
      delete viewport.dataset.loading
    }catch(e){
      if(token===serial){
        viewport.dataset.loading='History unavailable. Choose another source.'
        notice(e.message)
      }
    }
  }
  function position(i){frame=clamp(Math.round(i),0,T-1);draw()}
  function jump(dir){
    if(!loaded||!meta)return
    pause()
    const pts=tiles[rule].neutral,ix=frame*n+site
    const k=dir>0?pts.find(i=>i>ix)??pts[0]:pts.findLast(i=>i<ix)??pts.at(-1)
    if(k==null)return
    frame=Math.floor(k/n);site=k%n
    rebuild()
  }
  function animate(t){
    if(!playing)return
    const steps=Math.floor((t-then)*$('Speed').value/1000)
    if(steps>0){
      then+=steps*1000/$('Speed').value
      position(frame+steps)
      if(frame>=T-1)pause()
    }
    if(playing)requestAnimationFrame(animate)
  }
  function exportTrace(){
    if(!loaded)return
    const name=source==='live'?live.shown:source
    const prefix=[name,meta?meta.rules[rule]:'',meta?site:'',amp()?'recorded':'unit',+$('Swap').checked,+$('Rotate').checked]
    const rows=['source,rule,domain0,weights,swap23,rotate60,index0,update_or_transfer_or_time,theta1,theta2,theta3,P,M_abs,S_abs,d6,d8,regime,center,A,B,A_minus_B']
    trace.all.forEach(({ph,v},i)=>rows.push([...prefix,i,trace.t[i],...(v?[...ph,v.P,v.M,v.S,v.d6,v.d8,keys[3][v.regime],v.center,v.A,v.B,v.contrast]:Array(13).fill(''))].join(',')))
    const a=document.createElement('a')
    a.href=URL.createObjectURL(new Blob([rows.join('\n')],{type:'text/csv'}))
    a.download='phase-'+name+(meta?'-'+meta.rules[rule]+'-'+site:'')+'.csv'
    a.click();setTimeout(()=>URL.revokeObjectURL(a.href),10000)
  }
  $('Source').onchange=open
  $('Preset').onchange=settings
  $('Form').onsubmit=e=>{e.preventDefault();pause();save({preset:$('Preset').value,seed:+$('Seed').value})}
  $('Files').onclick=()=>{if(meta)inspect(source)}
  $('Locate').onclick=()=>locate(frame)
  $('Metric').onchange=()=>{if(loaded){metric();draw()}}
  $('Rule').onchange=()=>{rule=+$('Rule').value;pause();rebuild()}
  $('Domain').oninput=()=>{site=+$('Domain').value;pause();rebuild()}
  $('NextZero').onclick=()=>jump(1);$('PrevZero').onclick=()=>jump(-1)
  $('Play').onclick=()=>{
    if(!loaded||playing)return pause()
    if(frame===T-1)position(0)
    playing=true;then=performance.now();$('Play').textContent='Ⅱ';requestAnimationFrame(animate)
  }
  $('Time').oninput=()=>{pause();position(+$('Time').value)}
  $('Left').onclick=()=>{pause();position(frame-1)}
  $('Right').onclick=()=>{pause();position(frame+1)}
  $('Plot').onpointerdown=e=>{
    pause()
    const t=clamp((e.offsetX-56)/Math.max(1,$('Plot').clientWidth-72),0,1)
    if(angular()){degree=Math.round(360*t)-180;draw()}
    else position(t*(T-1))
  }
  $('Canvas').onpointerdown=e=>{
    if(!loaded)return
    if(view==='sheet'){
      $('Canvas').setPointerCapture(e.pointerId)
      drag=[e.clientX,e.clientY,cam.az,cam.el]
    }else if(view==='maps'){
      boxes.forEach(({l,y,W,H},k)=>{
        const u=(e.offsetX-l)/W,v=(e.offsetY-y)/H
        if(u<0||u>=1||v<0||v>=1)return
        pause();rule=k;site=Math.floor(v*n);frame=Math.floor(u*T)
        if($('Metric').selectedIndex===1){
          let near=36
          for(const i of tiles[rule].neutral){
            const d=((Math.floor(i/n)+.5-u*T)*W/T)**2+((i%n+.5-v*n)*H/n)**2
            if(d<near){near=d;site=i%n;frame=Math.floor(i/n)}
          }
        }
        rebuild()
      })
    }
  }
  $('Canvas').onpointermove=e=>{
    if(!drag)return
    cam.az=drag[2]+(e.clientX-drag[0])*.01;cam.el=clamp(drag[3]+(e.clientY-drag[1])*.01,-1.48,1.48)
    draw()
  }
  $('Canvas').onlostpointercapture=()=>drag=null
  $('Camera').onclick=()=>{cam={az:-.65,el:.58};draw()}
  $('Profile').onclick=()=>{profile=true;degree=0;display('sheet')}
  $('History').onclick=()=>{profile=false;display('sheet')}
  $('CSV').onclick=exportTrace
  menus.forEach(b=>b.onclick=()=>display(b.dataset.wview))
  for(const k of ['Swap','Rotate','Weights'])$(k).onchange=rebuild
  $('Stage').replaceChildren(...stages.map(([name],i)=>new Option('S'+i+' · '+name,i)))
  $('Stage').selectedIndex=3
  for(const k of ['N','Surface','Stage'])$(k).onchange=draw
  $('Blur').oninput=draw
  for(const [key,inc] of [['Back',-1],['Forward',1]])$(key).onclick=()=>{
    $('Stage').selectedIndex=($('Stage').selectedIndex+inc+7)%7;draw()
  }
  $('Help').onclick=()=>{pause();$('Guide').showModal()}
  $('Close').onclick=()=>$('Guide').close()
  const resize=new ResizeObserver(()=>draw())
  for(const k of ['Canvas','Plot','Arrows','Triangle'])resize.observe($(k))
  return {configure,refresh,open,pause,busy:on=>$('Run').disabled=on,select:id=>requested=id}
}
