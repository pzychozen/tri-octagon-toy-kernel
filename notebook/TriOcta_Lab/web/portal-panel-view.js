import {pen} from './cube-plots.js'
import {geometry} from './cube-math.js'
import {teal,blue,gold,ink,muted,pink} from './harmonic-plots.js'
import {byIndex} from './portal-gate-plots.js'
import {panelTrial,outputs,probes,delays,sendPanel,randomInput} from './portal-panel.js'
import {portalPhysics as P} from './portal-math.js'
import {wrapped,predict} from './portal-mirror.js'
import {returnRows,windows} from './portal-return.js'

const tones=[blue,teal,gold],fixed=x=>x.toFixed(9),tiny=x=>x==null?'—':x===0?'0':x.toExponential(3)
const help={
  p1:'Broadcast |u₁| through the existing bounded amplitude formula. Panel 1 uses the +120° weight.',
  p2:'Broadcast |u₂|. The −120° quadrature reverses the slope. It has its own calibrated reader.',
  p0:'Broadcast |u₀|. Near this preparation the cosine barely changes. Check how much survives the return.',
  native:'Original one-to-one links. Each face sends only its own bounded norm and proximity.',
  norm:'Broadcast the first original face norm to both receivers, holding return proximity at one.',
  sum:'Broadcast the square root of total panel power. Summing cancels the interference terms.',
  parallel:'Both faces use the same frame. Their relative weight stays at one, equivalent to panel 0.',
  flip:'Assign the two balanced amplitudes to a single SRG corridor. Broadcast one output of its historical helicity flip. This assignment is experimental.'
}
export const panelOptions={port:'p1',experiment:'clean',counters:'sync',cohort:'test',metric:'late',plot:'delay'}
export function panelControls(o,{select,number,signs,note,tile}){
  const noisy=o.plot!=='delay'
  const main=['p1','native'].includes(o.port)
  return select('port','Return signal',outputs)+
    (main?select('experiment','Intervention',probes):'')+
    select('counters','Counters',{sync:'Synchronized',ind:'Independent'})+
    (o.experiment==='clean'&&o.port==='p1'?select('plot','Sweep',{delay:'Closed ticks',bearing:'Reset bearing σ',measurement:'Readout error σ',broadcast:'Broadcast error σ'}):'')+
    (noisy?note('Noise sweeps use the repeat at +4,096 and read 256 updates after the return.'):
      select('cohort','Preparations',{test:'Held out',repeat:'Fresh repeat'})+select('metric','Read the inner pair',{close:'At return closure',late:'After 256 free updates'}))+
    number('sample','Pair slot · 256–767',o.sample,256,767)+select('sign','Original sign',signs)+
    tile('Isolated experiment')+note(help[o.port])+
    note('The panel normals supply the three directions. The experiment registers two face frames at panel 0 and combines amplitudes before power. Only one bounded scalar is sent in the broadcast tests.')+
    note('All four accumulators stay at zero. Each sign changes the initial inner norm by 1%. Both inner faces are replaced before return.')
}
export function panelData(F,o,data){
  const plan=windows(F),cfg=data.archive.filter(r=>r.clock===o.counters&&r.mode===o.port)
  const noisy=o.plot!=='delay',cohort=noisy?'repeat':o.cohort,metric=noisy?'late':o.metric
  const seed=cohort==='test'?data.seed:data.fresh,pair=o.sample-(cohort==='test'?0:256)
  const rows=returnRows(seed)[pair]
  const q=panelTrial(F,plan,rows,o.counters,o.sign,4096,o.port,o.experiment)
  const trial=noisy?[q]:delays.map(t=>t===4096?q:panelTrial(F,plan,rows,o.counters,o.sign,t,o.port,o.experiment))
  const scores=noisy?cfg[2].noise[o.plot]:cfg.map(x=>x.probes[o.experiment][cohort][metric])
  const ticks=noisy?scores.map(x=>x.sigma):delays
  const original=data.archive.filter(r=>r.clock===o.counters&&r.mode==='native').map(x=>x.probes[o.experiment][cohort][metric])
  const draw=noisy?randomInput(976123+2*pair+(o.sign===1?1:0)):null
  const values=noisy?ticks.map(sigma=>{
    if(o.plot==='measurement')return wrapped(q.late+sigma*draw.meter)
    const dest=q.reset.map(P.copy)
    if(o.plot==='bearing'){
      P.transform(dest[0],'turn',sigma*draw.u);P.transform(dest[1],'turn',sigma*draw.v)
    }
    return sendPanel(q.src,dest,plan,q.map,'p1',{random:draw,noise:o.plot==='broadcast'?sigma:0}).late
  }):trial.map(r=>r[metric])
  return {cfg,plan,noisy,cohort,metric,seed,pair,trial,scores,ticks,original,values,draw}
}
function instrument(canvas,F,t,port){
  const {w,h,line,dot,label}=pen(canvas),small=w<505
  const cx=w*.24,cy=h*.47,R=Math.min(w*.176,h*.35)
  const circle=(f,col,alpha)=>line(Array.from({length:121},(_,i)=>[cx+R*f*Math.cos(i*Math.PI/60),cy-R*f*Math.sin(i*Math.PI/60)]),col,1,alpha)
  circle(1,muted,.38);circle(.62,blue,.20)
  for(let i=0;i<60;i++){
    const at=r=>[cx+R*r*Math.cos(i*Math.PI/30),cy-R*r*Math.sin(i*Math.PI/30)]
    line([at(1),at(i%5?.97:.92)],muted,1,.55)
  }
  const layer=geometry(F,'contact',.84,90,.5).layers[0]
  for(const [j,ids] of [[6,5,3,6],[1,2,4,1]].entries()){
    const points=ids.map(k=>[cx+layer.points[k][0]*R*.66/layer.r,cy-layer.points[k][1]*R*.66/layer.r])
    line(points,j?gold:teal,1.5,.9,[],j?'#ffb36a17':'#62e8ce1c')
    for(const p of points)dot(p,2.6,j?gold:teal)
  }
  const L=.51*w,B=.945*w
  for(const [i,[x,y]] of t.map.axes.entries()){
    const selected=port==='p'+i,col=tones[i]
    const spot=(r,offset=0)=>[cx+R*(x*r-y*offset),cy-R*(y*r+x*offset)]
    line([spot(.08),spot(1)],col,1.1,.8,[3,4])
    line([spot(1,-.28),spot(1,.28)],col,selected?4:2.2)
    dot(spot(1),selected?5:3,col,'#0b1622',selected?10:1)
    label('P'+i,spot(1+15/R),col,small?10:12)
    const ty=h*(.205+.27*i)
    label(['P₀   0°','P₁ +120°','P₂ −120°'][i],[L+(small?25:31),ty-15],col,small?10:12)
    label(fixed(t.read.powers[i]),[B-(small?37:46),ty-15],ink,small?10:12)
    line([[L,ty],[B,ty]],'#283f55',6,.8)
    const x1=L+(B-L)*t.read.powers[i]/t.read.sum
    line([[L,ty],[x1,ty]],col,selected?7:5,selected?1:.76)
    if(selected)dot([x1,ty],4.4,col,ink,7)
  }
  dot([cx,cy],3.1,ink)
  label('ΣP '+fixed(t.read.sum),[(L+B)/2,h*.91],muted,small?10:12)
}
export function panelDraw(F,o,D,index,a,b,tools){
  const {tile,big,row,pct,note,results,decisions,colors}=tools
  const {scores,trial,noisy,ticks,cfg,metric}=D,k=noisy?2:index,t=trial[noisy?0:index],r=scores[index]
  const s=cfg[k].probes[o.experiment][D.cohort],wait=delays[k],swap=o.experiment==='swap'
  const y=predict(D.values[index],cfg[k].rules[metric])
  instrument(a,F,t,o.port)
  const labels=noisy?ticks.map(x=>x?x.toExponential(0):'0'):ticks
  const series=[{color:gold,y:noisy?scores.map(()=>.5):D.original.map(x=>x.accuracy)},{color:teal,y:scores.map(x=>x.accuracy)}]
  byIndex(b,labels,series,index,{percent:true,lo:0,hi:1})
  const axis={delay:'Closed ticks',bearing:'Bearing σ · rad',broadcast:'Broadcast σ · ρ',measurement:'Readout σ · rad'}
  const heads=['Three panel directions','Outer pair  ·  +'+wait,axis[o.plot]+'  /  original sign',colors('Selected',noisy?'Chance':'Original links')]
  const stats=tile('Inner pair · '+(metric==='close'?'at closure':'+256'))+big(pct(r.accuracy),swap?pink:teal)+
    results(r)+(swap?row('Followed exchanged sign',r.wrong+' / 1024')+note('Scored against the original sign. A reversal is the predicted outcome of exchanging D.'):'')+
    row('Median |margin|',tiny(r.median))+row('Minimum |margin|',tiny(r.min))+
    tile('Pair slot '+o.sample+' · '+(D.cohort==='test'?'held out':'repeat'))+
    row('Original message',decisions(o.sign))+row('Inner decision',decisions(y))+
    row('Current D inner',D.values[index].toPrecision(12))+
    row('D outer · rad',t.read.phase?.toPrecision(11)??'Undefined')+
    row('D from powers',t.read.fromPower?.toPrecision(11)??'Undefined')+
    row('Cross term error',tiny(t.read.crossError))+
    tile('Median gaps · clean path')+row('Outer D',tiny(s.D.gap))+row('First available ρ',tiny(s.first.gap))+
    row('At closure',tiny(s.close.gap))+row('Inner D at +256',tiny(s.late.gap))+
    note('Gaps compare paired signs before optional noise. The classifier sees only one current inner angle. Each cohort has 512 pairs. Unresolved trials count half. A constant decision has no cut margin.')+
    note('The panel readings are displayed for every route, including controls that ignore them. The chart uses equally spaced test points.')
  return {stats,heads,read:String(labels[index])}
}
