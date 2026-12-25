// Archive units throughout. No native update or inferred field solver.
export const angles=[0,45,90], couplings=[.02,.05,.08,.11,.14,.17,.20,.23]
export const fields={SpecPeak_tr:'Spectral peak',E_tr:'Energy',Tr_rms:'Trace RMS',CTT_max:'CTT maximum',CTT_rms:'CTT RMS',H_tr:'H (archive)'}
const labels=['stable','amplified','runaway']
export const projection=(a,deg)=>deg===90?0:a*Math.cos(deg*Math.PI/180)
const finite=Number.isFinite
const log=v=>v>0?Math.log10(v):null
const sorted=a=>a.filter(finite).sort((a,b)=>a-b)
export function quantile(a,q=.5){
  const b=sorted(a)
  if(!b.length)return null
  const j=q*(b.length-1),k=Math.floor(j)
  return b[k]+(j-k)*(b[Math.ceil(j)]-b[k])
}
function band(a){return [.1,.5,.9].map(q=>quantile(a,q))}
const sum=a=>a.reduce((x,y)=>x+y,0)
export function prepare(pack){
  if(pack.rows.length!==2400)throw Error('Incomplete March archive.')
  const cells=[]
  for(const deg of angles)for(const a of couplings){
    const start=cells.length*100
    const runs=pack.rows.slice(start,start+100).map((v,i)=>{
      const h=Object.fromEntries(pack.columns.map((s,j)=>[s,v[j]]))
      if(h.alpha!==a||h.degrees!==deg||h.seed!==i+1||!labels.includes(h.regime))throw Error('Unexpected March archive key.')
      const valid=h.E_tr_100>0
      return {...h,valid,score:labels.indexOf(h.regime),Q50:h.E_tr_50/h.E_tr_0/250000**2,
        Q100:valid?h.E_tr_100/h.E_tr_0/500000**2:null,K:valid?h.E_tr_100/a**2:null,
        late:valid?h.E_tr_100/h.E_tr_50/4:null,logE:log(h.E_tr_100)}
    })
    const counts=labels.map((_,j)=>runs.filter(r=>r.score===j).length)
    const info={a,deg,runs,counts,invalid:runs.filter(h=>!h.valid).length}
    for(const k of ['Q50','Q100','K','late','logE','logEtr100'])info[k]=band(runs.map(h=>h[k]))
    cells.push(info)
  }
  return {cells,source:pack.source,columns:pack.columns,cell:(deg,a)=>cells.find(c=>c.deg===deg&&c.a===a)}
}
export function threshold(cells,event,level){
  const hits=cells.map(c=>event==='runaway'?c.counts[2]:100-c.counts[0])
  const j=hits.findIndex(v=>v>=level)
  if(j<1)return [null,null,null]
  const a=cells[j-1].a,b=cells[j].a
  return [a,b,a+(b-a)*(level-hits[j-1])/(hits[j]-hits[j-1])]
}
const summary=['degrees','alpha','alpha_cos','stable','amplified','runaway','invalid_E100','stored_log_median','positive_log_median',
  ...['Q50','Q100','K','late'].flatMap(k=>['q10','median','q90'].map(v=>k+'_'+v))]
function cellRow(c){
  return [c.deg,c.a,projection(c.a,c.deg),...c.counts,c.invalid,c.logEtr100[1],c.logE[1],...c.Q50,...c.Q100,...c.K,...c.late]
}
function scan(d,p){
  const current=d.cell(p.deg,p.alpha)
  const curves=angles.map(deg=>{
    const points=d.cells.filter(c=>c.deg===deg)
    const [lo,hi,mid]=threshold(points,p.event,50)
    return {points,deg,lo,hi,mid,q10:threshold(points,p.event,10)[2],q90:threshold(points,p.event,90)[2]}
  })
  const projected=p.axis==='cos'
  const columns=['seed','label_index','log_E100','log_Tr100','log_CTTmax100',...d.columns.filter(k=>k!=='seed')]
  const rows=current.runs.map(h=>[h.seed,h.score,h.logE,log(h.Tr_rms_100),log(h.CTT_max_100),...columns.slice(5).map(k=>h[k])])
  const detail={columns:[...summary,'event','alpha10','alpha50','alpha90','low50','high50','projected50'],
    rows:d.cells.map(c=>{
      const {q10,q90,mid,lo,hi}=curves.find(x=>x.deg===c.deg)
      return [...cellRow(c),p.event,q10,mid,q90,lo,hi,mid==null?null:projection(mid,c.deg)]
    })}
  return {columns,rows,detail,current,curves,projected,cells:d.cells}
}
function growth(d,p){
  const current=d.cell(p.deg,p.alpha)
  const columns=['seed','log_late','log_Q50','log_Q100','log_K100','stored_logE100','positive_logE100',
      'invalid_E100','late','Q50','Q100','K100','E0','E50','E100','regime','degrees','alpha']
  const rows=current.runs.map(h=>[h.seed,log(h.late),log(h.Q50),log(h.Q100),log(h.K),h.logEtr100,h.logE,
    +!h.valid,h.late,h.Q50,h.Q100,h.K,h.E_tr_0,h.E_tr_50,h.E_tr_100,h.regime,p.deg,p.alpha])
  const detail={columns:summary,rows:d.cells.map(cellRow)}
  return {current,cells:d.cells,columns,rows,detail}
}

// Rank only distinguishable values. An effectively flat observable gives no seed ordering.
function ranks(a){
  const order=a.map((v,i)=>[v,i]).filter(([v])=>finite(v)).sort((x,y)=>x[0]-y[0])
  const r=a.map(()=>null)
  if(!order.length||order.at(-1)[0]-order[0][0]<=order.at(-1)[0]*1e-10)return r
  for(let i=0;i<order.length;){
    let j=i+1
    while(j<order.length&&order[j][0]===order[i][0])j++
    for(let k=i;k<j;k++)r[order[k][1]]=(i+1+j)/2
    i=j
  }
  return r
}
function correlation(x,y){
  const n=x.length,a=sum(x)/n,b=sum(y)/n
  const denom=Math.sqrt(sum(x.map(t=>(t-a)**2))*sum(y.map(t=>(t-b)**2)))
  return denom?sum(x.map((v,j)=>(v-a)*(y[j]-b)))/denom:null
}
function paired(x,y){
  const good=x.map((v,j)=>v>0&&y[j]>0)
  const rx=ranks(x.map((v,i)=>good[i]?v:null)),ry=ranks(y.map((v,i)=>good[i]?v:null))
  const ids=x.map((_,i)=>i).filter(i=>good[i])
  const ordered=ids.filter(i=>rx[i]!=null&&ry[i]!=null)
  const ratio=x.map((v,j)=>good[j]?y[j]/v:null),scale=quantile(ratio)
  const error=ratio.map(v=>v==null?null:v/scale-1)
  return {x,y,rx,ry,ratio,scale,error,ids,ordered,
    rho:correlation(ordered.map(j=>rx[j]),ordered.map(j=>ry[j])),
    same:ordered.length?ordered.filter(j=>rx[j]===ry[j]).length:null,
    common:ids.filter(j=>Math.abs(error[j])<=1e-12).length}
}
function random(seed){
  let state=seed>>>0
  return ()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296}
}
function permute(a,rng){
  const b=a.slice()
  for(let i=b.length-1;i>0;i--){
    const j=Math.floor(rng()*(i+1))
    ;[b[j],b[i]]=[b[i],b[j]]
  }
  return b
}
function calibration(pair,digits,split,seed){
  const {ids,x,y}=pair
  if(!pair.ordered.length)return {flat:true,train:[],answers:[],trials:[]}
  const rng=random(seed)
  const read=v=>v<=0?null:Math.log10(digits?+v.toPrecision(digits):v)
  const a=x.map(read),b=y.map(read)
  function trial(randomize,record=false){
    const train=randomize?permute(ids,rng).slice(0,20):ids.filter(i=>(i+1)%5===0)
    const test=ids.filter(i=>!train.includes(i)), shuffled=permute(test,rng)
    const offset=quantile(train.map(i=>b[i]-a[i]))
    const prediction=test.map(i=>a[i]+offset)
    let hits=0,control=0
    const answers=record?Array(100).fill(null):null
    for(let j=0;j<test.length;j++){
      const i=test[j]
      let best=Infinity,n=0,first,match,ctrl
      for(let k=0;k<test.length;k++){
        const gap=Math.abs(b[i]-prediction[k])
        if(gap<best){best=gap;n=0;first=test[k];match=false;ctrl=false}
        if(gap===best){n++;match||=i===test[k];ctrl||=shuffled[j]===test[k]}
      }
      const score=match?1/n:0
      hits+=score;control+=ctrl?1/n:0
      if(record)answers[i]=[n===1?first+1:null,score,n]
    }
    return {hits,control,answers,n:test.length,offset,train}
  }
  const base=trial(false,true),trials=Array.from({length:split},()=>trial(true))
  return {...base,mean:sum(trials.map(t=>t.hits))/split,shuffled:sum(trials.map(t=>t.control))/split,
    low:Math.min(...trials.map(t=>t.hits)),high:Math.max(...trials.map(t=>t.hits)),
    trials:trials.map((q,i)=>[i+1,q.n,q.hits,q.control,q.offset])}
}
function matching(d,p){
  const current=d.cell(p.deg,p.alpha),time=p.compare==='time'
  const before=time?current:d.cell(p.deg,p.other)
  const get=k=>paired(before.runs.map(h=>h[k+(time?'_50':'_100')]),current.runs.map(h=>h[k+'_100']))
  const pair=get(p.signal),energy=p.signal==='E_tr'?pair:get('E_tr')
  const cal=calibration(pair,p.precision,p.splits,p.shuffle)
  const columns=['seed','rank_before','rank_after','energy_rank_before','energy_rank_after','multiplier','relative_residual',
    'log_abs_residual','energy_multiplier','before','after','energy_before','energy_after','role','closest_seed','credit','ties',
    'degrees','alpha_before','alpha_after','time_before','time_after','field','common_scale','within_1e_12']
  const rows=pair.x.map((x,i)=>[i+1,pair.rx[i],pair.ry[i],energy.rx[i],energy.ry[i],pair.ratio[i],pair.error[i],
    log(Math.abs(pair.error[i])),energy.ratio[i],x,pair.y[i],energy.x[i],energy.y[i],
    !pair.ids.includes(i)?'invalid':cal.flat?'flat':cal.train.includes(i)?'calibration':'test',...(cal.answers[i]||[null,null,null]),
    p.deg,before.a,current.a,time?50:100,100,p.signal,pair.scale,pair.error[i]==null?null:+(Math.abs(pair.error[i])<=1e-12)])
  // Change only the selected endpoint in a copy. Keep the full-sample median fixed.
  columns.push('if_scaled_after','if_scaled_rank','if_scaled_total_matches')
  for(const [i,row] of rows.entries()){
    if(pair.rx[i]==null||pair.ry[i]==null){row.push(null,null,null);continue}
    const replacement=pair.scale*pair.x[i]
    const after=ranks(pair.y.map((v,j)=>j===i?replacement:pair.ry[j]==null?null:v))
    row.push(replacement,after[i],after[i]==null?null:pair.ordered.filter(j=>after[j]===pair.rx[j]).length)
  }
  const detail={columns:['split','candidates','correct','permuted_correct','log10_multiplier'],rows:cal.trials}
  const companion=p.signal==='E_tr'?get('SpecPeak_tr'):energy
  return {columns,rows,pair,energy,companion,current,before,cal,detail,time}
}

// u=A² solves u' = 2λu − 2γu². Use expm1 for the limit near λ=0.
export function amplitude(t,initial,lambda,gamma){
  const v=initial**2
  if(v===0)return 0
  const x=2*lambda*t
  return Math.sqrt(v*Math.exp(x)/(1+gamma*v*(lambda===0?2*t:Math.expm1(x)/lambda)))
}
export function saturation(p){
  const gain=p.law==='cos'?projection(1,p.deg):p.gain
  const lambda=p.alpha*gain-p.loss
  const limit=Math.sqrt(Math.max(0,lambda)/p.gamma)
  const columns=['index','time','amplitude','positive_limit','threshold','linear_only','growth_rate','distance_to_limit']
  const rows=Array.from({length:401},(_,i)=>{
    const t=i*p.horizon/400,a=amplitude(t,p.initial,lambda,p.gamma)
    return [i,t,a,limit,p.bound,p.initial*Math.exp(lambda*t),a*(lambda-p.gamma*a*a),Math.abs(a-limit)]
  })
  const hit=p.initial>=p.bound?0:!p.initial||limit<=p.bound?-1:rows.findIndex(r=>r[2]>=p.bound)
  let crossing=hit<0?null:0
  if(hit>0){
    let a=rows[hit-1][1],b=rows[hit][1]
    for(let k=0;k<55;k++){const t=(a+b)/2;if(amplitude(t,p.initial,lambda,p.gamma)>=p.bound)b=t;else a=t}
    crossing=b
  }
  const detail={columns:['degrees','alpha','gain','lambda0','gamma','lambda','A0','horizon','threshold','positive_limit','first_at_or_above'],
    rows:[[p.deg,p.alpha,gain,p.loss,p.gamma,lambda,p.initial,p.horizon,p.bound,limit,crossing]]}
  return {rows,columns,gain,lambda,limit,crossing,hit,detail}
}
export function calculate(d,p){
  if(p.view==='saturation')return saturation(p)
  p.archive=d.source
  return {planes:scan,growth,matching}[p.view](d,p)
}
