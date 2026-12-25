import {plot} from "./scene.js"
import {ordering} from "./ordering.js"
import {threeBody} from "./probe.js"
import {instruments} from "./seeds.js"
import {cubeWorkspace} from "./cube.js"
const $=id=>document.getElementById(id), TAU=2*Math.PI, colors=['#5be2cd','#ffb372']
const fmt=x=>x==null?'—':Math.abs(x)<1e-12?'0.00000':Math.abs(x)<1e-4?x.toExponential(2):x.toFixed(5)
const signed=x=>(x>1e-12?'+':'')+fmt(x)
const dot=(x,y)=>x.reduce((v,a,i)=>v+a*y[i],0)
const pairs=[[0,1],[1,2],[2,0]]
const w=469,h=315
function csv(name,cols){
  const keys=Object.keys(cols)
  const text=[keys.join(','),...cols[keys[0]].map((_,i)=>keys.map(k=>cols[k][i]).join(','))].join('\r\n')
  const link=document.createElement('a')
  link.href=URL.createObjectURL(new Blob([text],{type:'text/csv'}))
  link.download=name+'.csv';link.click();setTimeout(()=>URL.revokeObjectURL(link.href),4000)
}

// Orient the actual mapper vertices along q1, q2 and the body diagonal.
// The historical six triangles have two base planes and three shared apices.
export function construction(vertices,hinge){
  if(!hinge){
    const basis=[[0,1,-1],[2,-1,-1],[1,1,1]].map(b=>b.map(x=>x/Math.hypot(...b)))
    const a=vertices.map(v=>basis.map(d=>dot(d,v)/Math.hypot(...v)))
    return [a,a.map(v=>v.map(x=>-x))]
  }
  const rise=Math.sqrt(3/2),r=2/Math.sqrt(3)
  return [-1,1].map(sign=>{
    const base=[0,1,2].map(j=>[r*Math.cos(TAU*j/3),r*Math.sin(TAU*j/3),sign*rise])
    const tops=pairs.map(([i,j])=>[0,1].map(d=>(base[i][d]+base[j][d])*(.5+rise/r)).concat(0))
    return base.concat(tops).map(v=>v.map(x=>x/(r/2+rise)))
  })
}
function diagram(data,az,el){
  const canvas=$('shape'),dpr=window.devicePixelRatio||1, W=canvas.clientWidth,H=canvas.clientHeight
  const hinge=$('geometry').value==='hinge', size=Math.min(W,H)*.397
  canvas.width=W*dpr;canvas.height=H*dpr
  const c=canvas.getContext('2d')
  c.scale(dpr,dpr);c.translate(W/2,H/2)
  function project([x,y,z]){
    const u=x*Math.cos(az)-y*Math.sin(az),v=x*Math.sin(az)+y*Math.cos(az)
    return [u*size,-size*(v*Math.cos(el)-z*Math.sin(el)),v*Math.sin(el)+z*Math.cos(el)]
  }
  c.strokeStyle='#2a4257';c.lineWidth=1
  for(const r of [.5,1]){
    c.beginPath();c.arc(0,0,r*size,0,TAU);c.stroke()
  }
  const layers=construction(data.vertices,hinge).map(layer=>layer.map(project))
  for(const [n,points] of layers.entries()){
    const faces=hinge?pairs.map(([i,j],k)=>[i,j,k+3]):[[1,2,3],[0,1,2],[0,2,3],[0,3,1]]
    for(const [i,ids] of faces.entries()){
      c.beginPath()
      for(const j of ids)c.lineTo(points[j][0],points[j][1])
      c.closePath()
      c.fillStyle=colors[n]+(hinge?'17':i?'04':'20');c.fill()
      c.lineWidth=hinge||!i?1.8:.8
      c.strokeStyle=colors[n]+(hinge||!i?'ff':'50');c.stroke()
    }
    points.forEach(([x,y],j)=>{
      c.beginPath();c.arc(x,y,j===0&&!hinge?2.3:3.3,0,TAU)
      c.fillStyle=hinge&&j>=3?'#fff':colors[n];c.fill()
      if(!hinge&&j){
        c.font="12px Consolas,monospace";c.textAlign="center"
        const f=1+13/Math.max(15,Math.hypot(x,y))
        c.fillText('AB'[n]+j,x*f,y*f+4)
      }
    })
  }
  $('geoNote').textContent=hinge?'20 Nov 2025 · Three shared tips. The plane reflection leaves one opening along the axis.':'24 Nov 2025 · Inversion through the center. The two faces oppose along (1, 1, 1).'
}
const reference=u=>-u.imag.reduce((a,b)=>a+b,0)/Math.sqrt(3)
function triad(s,i,input,flip){
  const mag=[0,1,2].map(j=>input==='run'?s['mag'+j][i]:1)
  const angle=[0,1,2].map(j=>(flip?-1:1)*(input==='run'?s['arg'+j][i]:input==='aligned'?0:TAU*j/3))
  const norm=Math.hypot(...mag)
  if(!norm||!isFinite(norm)||mag.concat(angle).some(x=>x==null||!isFinite(x)))return null
  const re=mag.map((m,j)=>m/norm*Math.cos(angle[j])),im=mag.map((m,j)=>m/norm*Math.sin(angle[j]))
  return {angle,real:pairs.map(([i,j])=>2*(re[i]*re[j]+im[i]*im[j])),
    imag:pairs.map(([i,j])=>2*(im[i]*re[j]-re[i]*im[j]))}
}
export function screen(data,a=$('faceA'),b=$('faceB')){
  const coords=new Float32Array(w*h*3),pixels=new ImageData(w,h)
  for(let y=0,k=0;y<h;y++)for(let x=0;x<w;x++){
    const p=data.phase.map(([a,b])=>a*(x-(w-1)/2)/90+b*((h-1)/2-y)/90)
    for(const [i,j] of pairs)coords[k++]=100*(p[i]-p[j])
  }
  // The sign and magnitude of a delay are sufficient for a complex lookup.
  const table=data.lookup
  const lut=Uint8Array.from({length:8193},(_,i)=>{
    const t=i/8192
    return Math.round(255*(t<=.0031308?12.92*t:1.055*t**(1/2.4)-.055))
  })
  const tone=v=>lut[Math.max(0,Math.min(8192,Math.round(v*.85*8192/3)))]
  a.width=b.width=w;a.height=b.height=h
  const c=a.getContext('2d'),d=b.getContext('2d')
  return ({real,imag},x)=>{
    const bytes=pixels.data
    for(let i=0,k=0,off=0;i<w*h;i++){
      let [X,Y,Z]=table[0]
      for(let j=0;j<3;j++){
        const p=coords[k++],u=Math.abs(p),v=u|0,t=u-v,row=table[v],q=table[v+1]
        const mr=real[j],mi=p<0?imag[j]:-imag[j]
        X+=mr*(row[0]+t*(q[0]-row[0]))+mi*(row[3]+t*(q[3]-row[3]))
        Y+=mr*(row[1]+t*(q[1]-row[1]))+mi*(row[4]+t*(q[4]-row[4]))
        Z+=mr*(row[2]+t*(q[2]-row[2]))+mi*(row[5]+t*(q[5]-row[5]))
      }
      bytes[off++]=tone(12831/3959*X-329/214*Y-1974/3959*Z)
      bytes[off++]=tone(-851781/878810*X+1648619/878810*Y+36519/878810*Z)
      bytes[off++]=tone(705/12673*X-2585/12673*Y+705/667*Z)
      bytes[off++]=255
    }
    c.putImageData(pixels,0,0)
    // I_B(q) = I_A(-q) before marking the same detector point on both.
    d.save();d.translate(w,h);d.scale(-1,-1);d.drawImage(a,0,0);d.restore()
    for(const ctx of [c,d]){
      ctx.save();ctx.translate(w/2,h/2)
      ctx.beginPath();ctx.moveTo(-6,0);ctx.lineTo(6,0);ctx.moveTo(0,-6);ctx.lineTo(0,6)
      ctx.moveTo(x*90+7,0);ctx.arc(x*90,0,7,0,TAU)
      ctx.strokeStyle='#051320';ctx.lineWidth=3.5;ctx.stroke()
      ctx.strokeStyle='white';ctx.lineWidth=1.5;ctx.stroke();ctx.restore()
    }
  }
}
export function detector(data,x){
  const kernels=data.nm.map(nm=>{
    const p=pairs.map(([i,j])=>x*(data.phase[i][0]-data.phase[j][0])*550/nm)
    return {cos:p.map(Math.cos),sin:p.map(Math.sin)}
  })
  const ySin=[0,1,2].map(j=>kernels.reduce((v,k,i)=>v+data.xyz[i][1]*k.sin[j],0))
  const yCos=[0,1,2].map(j=>kernels.reduce((v,k,i)=>v+data.xyz[i][1]*k.cos[j],0))
  function point(u){
    const A=[],B=[],a=[0,0,0],b=[0,0,0]
    kernels.forEach(({cos,sin},i)=>{
      const even=1+dot(u.real,cos),odd=dot(u.imag,sin)
      A.push(Math.max(0,(even+odd)/3));B.push(Math.max(0,(even-odd)/3))
      for(let j=0;j<3;j++){a[j]+=A[i]*data.xyz[i][j];b[j]+=B[i]*data.xyz[i][j]}
    })
    return {A,B,a,b,t:data.nm}
  }
  function luminance(u){
    const even=(1+dot(u.real,yCos))/3,odd=dot(u.imag,ySin)/3
    return [even+odd,even-odd]
  }
  return {point,luminance}
}
const xy=v=>{
  const sum=v[0]+v[1]+v[2]
  return sum>1e-14?[v[0]/sum,v[1]/sum]:null
}
const traces=[['A','A',colors[0]],['B','B',colors[1]]]
function choose(canvas,e,n){return Math.round((e.offsetX-56)/(canvas.clientWidth-72)*(n-1))}
function least(a){return a.reduce((i,x,j)=>x<a[i]?j:i,0)}

export function observers({api,seek,index,tab,scan,notice,mesh}){
  const cube=cubeWorkspace(mesh,view=>open(id,run,view))
  const order=ordering({api,notice})
  const receiver=threeBody({api,notice,components:link=>open(id,run,'order',link)})
  const lab=instruments({api,notice,index})
  $('odProbe').onclick=()=>open(id,run,'probe',order.cursor())
  let data,fields,probe,run,id,fb,cached,az=0,el=0,mode='opt',history=false,playing=0,step=0,request=0
  const optical=()=>mode==='opt'
  const recorded=()=>$('optInput').value==='run'
  const sample=i=>triad(run.series,i,$('optInput').value,$('conjugate').checked)
  const offset=()=>+$('offset').value
  function pause(){clearInterval(playing);playing=0;$('optPlay').textContent='▶';order.pause();receiver.pause();lab.pause();cube.pause()}
  function series(){
    if(cached)return cached
    const t=run.series.t,A=[],B=[]
    let max=-1,peak=null
    for(let i=0;i<t.length;i++){
      const u=sample(i),[a,b]=u?probe.luminance(u):[null,null]
      A.push(a);B.push(b)
      if(u&&Math.abs(a-b)>max){max=Math.abs(a-b);peak=i}
    }
    cached={t,A,B,peak}
    return cached
  }
  function paint(){
    if(!run||!probe||$('optics').hidden||$('observations').hidden)return
    const i=index(),u=sample(i),x=offset(),live=recorded()
    $('optIndex').value=i
    $('optClock').textContent='#'+i+'  ·  t '+Number(run.series.t[i].toPrecision(6))
    $('probeValue').textContent=Number.isInteger(x*100)?x.toFixed(2):Number(x.toPrecision(5))
    $('probeValue').title='x = '+x
    $('optTime').hidden=!live
    $('historyMode').disabled=!live
    $('historyMode').classList.toggle('on',history)
    $('specMode').classList.toggle('on',!history)
    $('detectors').hidden=$('optPlot').hidden=$('saveOpt').disabled=!u
    $('plotTitle').textContent=history?'Relative luminance Y · time t':'Intensity · wavelength (nm)'
    $('plotKey').innerHTML='<i></i>A &nbsp; <em class="warm"></em>B'
    if(!u){
      $('triadAngles').textContent='Undefined input'
      $('plotTitle').textContent='A nonzero finite Ω is required for this sample.'
      for(const key of ['chiralRef','monoGap','lumGap','xyGap'])$(key).textContent='—'
      return
    }
    $('triadAngles').innerHTML=u.angle.map((a,j)=>'<span>Ω'+(j+1)+'<b>'+Math.round(Math.atan2(Math.sin(a),Math.cos(a))*360/TAU)+'°</b></span>').join('')
    const obs=probe.point(u),m=data.nm.indexOf(550)
    fields(u,x)
    const a=xy(obs.a),b=xy(obs.b)
    for(const key of ['a','b']){
      const coord=xy(obs[key])
      $('y'+key).textContent='Y '+fmt(obs[key][1])
      $(key+'Data').innerHTML='<span>550 nm &nbsp;'+fmt(obs[key.toUpperCase()][m])+'</span><span>xy &nbsp;'+(coord?coord.map(v=>v.toFixed(4)).join(' · '):'—')+'</span>'
    }
    $('chiralRef').textContent='Reference  '+signed(reference(u))
    $('monoGap').textContent='ΔI₅₅₀  '+signed(obs.A[m]-obs.B[m])
    $('lumGap').textContent='ΔY  '+signed(obs.a[1]-obs.b[1])
    $('xyGap').textContent='Distance xy  '+fmt(a&&b?Math.hypot(a[0]-b[0],a[1]-b[1]):null)
    plot($('optPlot'),history?series():obs,traces,new Set(),history?i:m)
  }
  function move(i){seek(i);paint()}
  function setProbe(x,snap=true){
    $('offset').value=snap?Math.round(x*100)/100:x
    probe=detector(data,offset());cached=null;paint()
  }
  function drawShape(){if(data&&!$('optics').hidden)diagram(data,az,el)}
  $('axis').onclick=()=>{az=el=0;drawShape()}
  $('geometry').onchange=()=>$('axis').click()
  $('shape').onpointerdown=e=>$('shape').setPointerCapture(e.pointerId)
  $('shape').onpointermove=e=>{
    if(!$('shape').hasPointerCapture(e.pointerId))return
    az+=e.movementX*.011;el+=e.movementY*.011;drawShape()
  }
  for(const key of ['faceA','faceB'])$(key).onpointerdown=e=>{
    const {clientWidth:W,clientHeight:H}=$(key)
    const scale=Math.min(W/w,H/h),dx=e.offsetX-W/2
    if(Math.abs(dx)<=scale*w/2&&Math.abs(e.offsetY-H/2)<=scale*h/2)setProbe(dx/(90*scale))
  }
  $('center').onclick=()=>setProbe(0)
  $('matched').onclick=()=>setProbe(1)
  $('offset').oninput=()=>setProbe(offset())
  $('optInput').onchange=$('conjugate').onchange=()=>{
    pause();cached=null;if(!recorded())history=false;paint()
  }
  $('specMode').onclick=()=>{history=false;paint()}
  $('historyMode').onclick=()=>{history=true;paint()}
  $('optIndex').oninput=()=>{pause();move(+$('optIndex').value)}
  $('optBack').onclick=()=>{pause();move(index()-1)}
  $('optNext').onclick=()=>{pause();move(index()+1)}
  $('optPlay').onclick=()=>{
    if(playing)return pause()
    const last=run.series.t.length-1
    if(index()>=last)move(0)
    $('optPlay').textContent='Ⅱ'
    playing=setInterval(()=>{move(index()+1);if(index()>=last)pause()},60)
  }
  $('peak').onclick=()=>{pause();const peak=series().peak;if(peak!=null)move(peak)}
  $('optPlot').onpointerdown=e=>{if(history){pause();move(choose($('optPlot'),e,run.series.t.length))}}
  $('saveOpt').onclick=()=>{
    const name=id+'_'+$('optInput').value+($('conjugate').checked?'_conjugate':'')+'_x'+offset()
    if(history){
      const {t,A,B}=series()
      csv(name+'_Y',{t,Y_A:A,Y_B:B})
    }else{
      const {t,A,B}=probe.point(sample(index()))
      csv(name+'_'+index(),{nm:t,I_A:A,I_B:B})
    }
  }
  $('goObs').onclick=()=>tab('observe')
  $('goScan').onclick=scan

  function showFB(i){
    if(!fb||$('returns').hidden||$('observations').hidden)return
    const n=fb.rsb_step.length
    step=Math.max(0,Math.min(n-1,i))
    $('fbIndex').max=n-1;$('fbIndex').value=step
    $('fbClock').textContent='Step '+step+' / '+(n-1)
    for(const [j,key] of ['long','short'].entries()){
      const cross=fb[key+'_cross'],v=cross[step],base=fb[key+'_without_cross'][step],actual=fb[key+'_actual'][step]
      const pos=cross.filter(a=>a>1e-12).length,neg=cross.filter(a=>a< -1e-12).length
      const mode=v>1e-12?'Constructive':v< -1e-12?'Destructive':'Near zero'
      const data=[['Without cross term',fmt(base)],['Cross term',signed(v)],['Combined power',fmt(actual)]]
      $(key).innerHTML='<div class="bar"><h2><i style="background:'+colors[j]+'"></i>'+['Long','Short'][j]+' return</h2><span class="tag">'+mode+'</span></div>'+
        '<div class="equation">'+data.map(([label,value])=>'<span>'+label+'<b>'+value+'</b></span>').join('')+'</div>'+
        '<div class="fbTrack"><span style="width:'+100*pos/n+'%"></span><span style="width:'+100*neg/n+'%"></span></div>'+
        '<div class="bar"><span>'+pos+' constructive</span><span>'+neg+' destructive</span><span>'+(n-pos-neg)+' near zero</span></div>'
    }
    plot($('fbPlot'),{t:fb.rsb_step,A:fb.long_cross,B:fb.short_cross},traces,new Set(),step)
  }
  $('fbBack').onclick=()=>showFB(step-1)
  $('fbNext').onclick=()=>showFB(step+1)
  $('fbIndex').oninput=()=>showFB(+$('fbIndex').value)
  $('minLong').onclick=()=>showFB(least(fb.long_cross))
  $('minShort').onclick=()=>showFB(least(fb.short_cross))
  $('fbPlot').onpointerdown=e=>showFB(choose($('fbPlot'),e,fb.rsb_step.length))
  $('saveFB').onclick=()=>csv(id+'_return_interference',fb)
  new ResizeObserver(()=>{drawShape();paint()}).observe($('optPlot'))
  new ResizeObserver(()=>showFB(step)).observe($('fbPlot'))
  async function open(rid,record,view,link){
    pause()
    if(view==='order'||view==='probe')mode=view
    if(lab.views.includes(view))mode='seeds'
    if(cube.views.includes(view))mode='cube'
    const generation=++request
    if(id!==rid){
      step=0;cached=fb=null
      $('conjugate').checked=false;$('optInput').value='run'
    }
    run=record;id=rid
    $('optMode').classList.toggle('on',optical());$('fbMode').classList.toggle('on',mode==='fb')
    $('orderMode').classList.toggle('on',mode==='order')
    $('settling').hidden=$('odBack').hidden=mode!=='order'
    $('probeMode').classList.toggle('on',mode==='probe')
    $('probe').hidden=mode!=='probe'
    for(const k of ['seed','rhythm','planar','portal'])$(k+'Mode').classList.toggle('on',mode==='seeds'&&lab.group(view)===k)
    $('seedLab').hidden=mode!=='seeds'
    $('cubeLab').hidden=mode!=='cube'
    $('cubeMode').classList.toggle('on',mode==='cube')
    $('goScan').hidden=['order','probe','seeds','cube'].includes(mode)
    $('optics').hidden=$('returns').hidden=true
    const status=$('obsStatus')
    if(mode==='cube'){
      status.hidden=true
      $('obsSource').textContent='043 · Independent geometry'
      $('obsSource').title='Local display only'
      cube.open(view)
      return
    }
    if(mode==='seeds'){status.hidden=true;lab.open(id,run,view,link);return}
    if(mode==='order'){status.hidden=true;order.open(id,run,link);return}
    if(mode==='probe'){status.hidden=true;receiver.open(id,run,link);return}
    status.hidden=false
    $('goScan').disabled=!run
    if(!run){status.textContent='Open a completed shared state in Run library to start.';return}
    const p=run.params
    $('obsSource').textContent='Seed '+p.seed+'  ·  g '+p.g+'  ·  ε '+p.eps+'  ·  λ '+p.lambda_phase
    $('obsSource').title=id
    status.textContent='Reading the saved state…'
    try{
      if(optical()){
        if(!data){
          const result=await api('api/optics')
          if(generation!==request)return
          data=result;fields=screen(data);probe=detector(data,offset())
        }
        $('optIndex').max=run.series.t.length-1
        $('optics').hidden=false;drawShape();paint()
      }else{
        if(!fb&&run.rsb){
          const result=await api('returns/'+id)
          if(generation!==request)return
          fb=result
        }
        if(!fb){
          status.textContent=run.rsb_error?'No finite RSB recording. '+run.rsb_error:
            'No RSB state was saved. In Observatory, enable Run RSB under Spectral branching and record a trajectory.'
          return
        }
        $('returns').hidden=false;showFB(step)
      }
      status.hidden=true
    }catch(e){if(generation===request)status.textContent=e.message+' Select this view again to retry.'}
  }
  $('optMode').onclick=()=>{mode='opt';open(id,run)}
  $('fbMode').onclick=()=>{mode='fb';open(id,run)}
  $('orderMode').onclick=()=>open(id,run,'order')
  $('probeMode').onclick=()=>open(id,run,'probe')
  $('cubeMode').onclick=()=>open(id,run,'cube')
  $('pgJump').onclick=()=>open(id,run,'portal-gate')
  for(const [k,first] of Object.entries({seed:'fingerprint',rhythm:'harmonics',planar:'matching',portal:'portal'})){
    $(k+'Mode').onclick=()=>{mode='seeds';open(id,run,lab.group()===k?undefined:first)}
  }
  $('odBack').onclick=()=>tab('timeLab')
  // Reopen a scan on its recorded phases and sample grid, even after a control experiment.
  async function inspect(rid,record,x,{stride,threshold},flip){
    mode='opt';history=false;cached=null
    $('optInput').value='run';$('conjugate').checked=false
    await open(rid,record)
    if(!probe||rid!==id)return
    setProbe(x,false)
    let pick=null,best=-1
    for(let i=0;i<run.series.t.length;i+=stride){
      const u=sample(i)
      if(!u)continue
      const [a,b]=probe.luminance(u),d=a-b,ref=reference(u)
      if(flip){
        if(Math.abs(ref)>threshold&&Math.abs(d)>threshold&&d*ref<0){pick=i;break}
      }else if(Math.abs(d)>best){best=Math.abs(d);pick=i}
    }
    if(pick==null)throw Error('No qualifying sample at this threshold. Check the scan CSV for boundary values.')
    move(pick);tab('observations')
  }
  return {open,pause,inspect}
}
