// March 2026 historical portal. No dependency on the native oscillator or the active run.
export const target=Math.log((1+Math.sqrt(5))/2)
const inv=(Math.sqrt(5)-1)/2, k=[1,1.08,1.24], levels=[.2,.5,.9,1.3,1.8,2.3]
export const defaults={alpha:.03,tk:.30,mk:.10,damping:.8}
const {sin,cos,atan2,abs,sqrt,exp,hypot}=Math
const gate=h=>exp(-2*(h-target)**2)
const norm=s=>sqrt(s.x.reduce((n,x,i)=>n+x*x+s.y[i]**2,0))
const rho=s=>{const v=norm(s);return v/(1+v)}
const J=({x,y})=>(x[0]*x[1]+y[0]*y[1])*y[2]+(y[0]*x[1]-x[0]*y[1])*x[2]
const angle=s=>atan2(s.y[0]+s.y[1]+s.y[2],s.x[0]+s.x[1]+s.x[2])
const intrinsic=({x,y})=>hypot(x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
const ratio=s=>Math.log(hypot(s.x[2],s.y[2])/hypot(s.x[0],s.y[0]))
const identity=(n,w,t)=>levels.filter(x=>n>=x).length+(w>t?1:w< -t?-1:0)
const copy=s=>({...s,x:s.x.slice(),y:s.y.slice()})
const clone=([a,b])=>[copy(a),copy(b)]
function transform(s,op,q){
  for(let i=0;i<3;i++){
    const x=s.x[i],y=s.y[i]
    if(op==='turn'){
      s.x[i]=x*cos(q)-y*sin(q);s.y[i]=x*sin(q)+y*cos(q)
    }else if(op==='scale'){s.x[i]*=1+q;s.y[i]*=1+q}
    else if(op==='mirror')s.x[i]*=-1
    else if(op==='conjugate')s.y[i]*=-1
    else if(op==='half'){s.x[i]*=-1;s.y[i]*=-1}
  }
}
function birth(sign,offset,flip){
  const s={x:flip?[1,0,1]:[.5,.3,.4],y:(flip?[0,1,0]:[.1,-.2,.3]).map(a=>a*sign),
    counter:0,z:0,m:0,h:0,v:0}
  if(offset)transform(s,'turn',sign*offset)
  return s
}
// All three updates use the same original complex triad and the same circular mean.
function step(s,gain,force,d,mode='H',coeff=k){
  const {x,y}=s, sx=x[0]+x[1]+x[2], sy=y[0]+y[1]+y[2]
  let cx=0,cy=0
  for(let i=0;i<3;i++){
    const r=sqrt(x[i]*x[i]+y[i]*y[i])
    cx+=r?x[i]/r:1;cy+=r?y[i]/r:0
  }
  const mean=atan2(cy,cx),u=cos(mean),v=sin(mean)
  for(let i=0;i<3;i++){
    const a=x[i],b=y[i],r2=a*a+b*b,r=sqrt(r2),f=.05*(coeff[i]*(1+gain)-r2)
    x[i]=a+a*f+.2*(sx-3*a)+.001*(r*u-a)
    y[i]=b+b*f+.2*(sy-3*b)+.001*(r*v-b)
  }
  s.counter=(s.counter+1)%12
  const j=J(s)
  s.m=mode==='H'?.99*s.m+.01*j/(1+abs(j)):0
  s.z=inv*rho(s)*cos(3*(s.counter*Math.PI/6-.244))+(mode==='I'?j/(1+abs(j)):s.m)
  s.v=d*s.v+.05*s.z+force
  s.h+=s.v
}
function receive(b,r,p,c=defaults,spring=p){
  step(b,c.alpha*p*gate(b.h)*(r-.5),-(b.h-target)*(c.tk+c.mk*spring),c.damping)
}
function advance([a,b],c=defaults){
  const r=rho(a),p=gate(a.h)
  receive(a,rho(b),gate(b.h),c)
  receive(b,r,p,c)
}
function prepare(c=defaults,x=0,y=0,settle=0,flip=false){
  const q=[birth(1,x,flip),birth(-1,y,flip)]
  for(const s of q){
    if(!flip)for(let j=0;j<500;j++)step(s,0,0,c.damping)
    s.h=target/2;s.v=0
  }
  for(let i=0;i<settle;i++)advance(q,c)
  return q
}
function center([a,b]){
  const pa=gate(a.h),pb=gate(b.h),na=norm(a),nb=norm(b),ja=J(a),jb=J(b)
  const weight=pa+pb+1e-12, n=(pa*na+pb*nb)/weight,j=(pa*ja+pb*jb)/weight
  const cancel=1-abs(ja+jb)/(abs(ja)+abs(jb)+1e-12)
  return {pa,pb,na,nb,ja,jb,n,j,cancel,energy:(na+nb)*cancel*pa*pb,id:identity(n,j,.05)}
}
const average=a=>a.reduce((n,x)=>n+x,0)/a.length
const std=(arr,m)=>sqrt(average(arr.map(v=>(v-m)**2)))
function pairRun(c){
  const [a,b]=prepare(c,0,0,0,c.start==='flip'), rows=[],coords=[]
  for(let i=0;i<=c.steps;i++){
    if(i)advance([a,b],c)
    const t=center([a,b])
    rows.push([i,t.ja,t.jb,a.h,b.h,t.energy,t.cancel,t.id,t.na,t.nb,t.pa,t.pb,
      a.m,b.m,intrinsic(a),intrinsic(b),angle(a),angle(b),t.n,t.j,a.z,b.z,t.ja+t.jb,
      c.alpha*t.pa*t.pb*(rho(b)-.5),c.alpha*t.pa*t.pb*(rho(a)-.5),a.counter])
    coords.push([i,...a.x,...a.y,...b.x,...b.y,a.v,b.v])
  }
  const tail=rows.slice(-Math.min(1000,c.steps)), energies=tail.map(r=>r[5]), mean=average(energies)
  return {columns:'tick J_A J_B h_A h_B center_energy cancellation center_id kappa_A kappa_B p_A p_B memory_A memory_B intrinsic_A intrinsic_B phase_A phase_B center_norm center_J z_A z_B J_sum gain_A_next gain_B_next counter'.split(' '),
    rows,mean,sd:std(energies,mean),s5:rows.slice(1).filter(r=>r[7]===5).length,
    reversal:rows.findIndex(r=>Math.sign(r[1])!==Math.sign(rows[0][1])),
    detail:{columns:'tick Ax0 Ax1 Ax2 Ay0 Ay1 Ay2 Bx0 Bx1 Bx2 By0 By1 By2 velocity_A velocity_B'.split(' '),rows:coords}}
}
export const springs=[0,.02,.05,.1,.15,.2,.3],axes=[[.5,.7,.8,.9,.95],[0,.01,.03,.05,.1],[0,.02,.05,.1,.15]]
export const axisKeys=['damping','alpha','mk'],axisLabels=['Damping','Gain α','Mutual spring']
const cellCache=new Map()
function scanCell(c){
  const key=[c.tk,c.alpha,c.mk,c.damping].join('/')
  if(cellCache.has(key))return cellCache.get(key)
  const q=prepare(c),a=[],b=[],ha=[],hb=[],e=[],tr=[]
  let near=0,sa=0,sb=0,opposed=0
  for(let i=0;i<3000;i++){
    // The source scanner samples before the step, unlike the post-step pair playback.
    if(i>=2000){
      const t=center(q),h=q[0].h,l=q[1].h
      a.push(t.ja);b.push(t.jb);ha.push(h);hb.push(l);e.push(t.energy);tr.push(t.cancel)
      near+=+(abs(h-target)<.3&&abs(l-target)<.3)
      sa+=+(t.ja>0);sb+=+(t.jb<0);opposed+=+(t.ja*t.jb<0)
    }
    advance(q,c)
  }
  const ma=average(a),mb=average(b),da=std(a,ma),db=std(b,mb),fallback=da<=1e-12
  const corr=fallback?-1:db?Math.max(-1,Math.min(1,average(a.map((v,i)=>(v-ma)*(b[i]-mb)))/(da*db))):null
  const energy=average(e),cv=std(e,energy)/(energy+1e-12),cancel=average(tr)
  const good=corr!==null&&corr<-.95&&sa>950&&sb>950
  const regime=!good?(cancel<.3?'CHIRALITY_LEAK':'WEAK_LEAK'):near<=500?'ESCAPE':energy<=.1?'MIXED':cv<.1?'STABLE':'OSCILLATORY'
  const result={...c,key,regime,energy,cancel,cv,near:near/1000,corr,fallback,opposed:opposed/1000,
    hA:average(ha),hB:average(hb),drift:Math.max(abs(average(ha)-target),abs(average(hb)-target)),sa:sa/1000,sb:sb/1000}
  cellCache.set(key,result)
  return result
}
function stability(p){
  const all=axes.flatMap((values,slice)=>values.flatMap((v,y)=>springs.map((tk,x)=>({
    ...scanCell({...defaults,tk,[axisKeys[slice]]:v}),x,y,slice}))))
  const distinct=[...new Map(all.map(c=>[c.key,c])).values()],cells=all.filter(c=>c.slice===p.slice)
  const fields='tk alpha mk damping regime energy cancel cv near corr fallback opposed hA hB drift sa sb'.split(' ')
  const stable=a=>a.filter(c=>c.regime==='STABLE').length
  return {cells,slots:all.length,unique:distinct.length,stable:stable(all),uniqueStable:stable(distinct),
    fallbacks:distinct.filter(c=>c.fallback).length, sliceStable:stable(cells),
    columns:['cell','shared_slots',...fields],rows:cells.map((c,j)=>[j+1,all.filter(v=>v.key===c.key).length,...fields.map(k=>c[k])]),
    detail:{columns:['slice','cell',...fields],rows:all.map((c,i)=>[c.slice+1,1+i%35,...fields.map(k=>c[k])])}}
}

// Compare one isolated intervention with the identical unperturbed pair.
export const routes={both:'Both inputs',blocked:'Blocked',gate:'Proximity only',rho:'Density only',gain:'Gate → gain',spring:'Gate → spring'}
export const changes={turn:'Rotate',mirror:'Reflect −Ω*',conjugate:'Conjugate Ω*',half:'Half-turn',scale:'Rescale'}
function probe(c){
  const q=prepare(defaults,0,0,3000),alt=clone(q),rows=[],details=[]
  transform(alt[0],c.change,c.amount)
  const b=copy(q[1]),initial=angle(q[0]),changed=angle(alt[0])
  const gateGain=['both','gate','gain'].includes(c.route),gateSpring=['both','gate','spring'].includes(c.route)
  const density=['both','rho'].includes(c.route)
  for(let i=0;i<=c.steps;i++){
    const [a,ref]=q,[donor,live]=alt, r=rho(a),p=gate(a.h),incoming=gate(donor.h)
    const du=(density?rho(donor):r)-r, dg=(gateGain?incoming:p)-p, ds=(gateSpring?incoming:p)-p
    const g=coupling(b,r+du,p+dg)-coupling(ref,r,p)
    const dist=sqrt(b.x.reduce((n,x,j)=>n+(x-ref.x[j])**2+(b.y[j]-ref.y[j])**2,0))
    rows.push([i,norm(b)-norm(ref),b.h-ref.h,b.m-ref.m,angle(b)-angle(ref),J(b)-J(ref),
      ratio(b)-ratio(ref),dist,J(donor)-J(a),incoming-p,rho(donor)-r,du,dg,ds,g,angle(a),angle(donor),angle(b)])
    details.push([i,norm(ref),norm(b),norm(live),ref.h,b.h,live.h,rho(donor),incoming,r,p,J(a),J(donor),J(ref),J(b),
      ref.m,b.m,angle(ref),angle(b),a.h,donor.h])
    if(i<c.steps){
      receive(b,density?rho(donor):r,gateGain?incoming:p,defaults,gateSpring?incoming:p)
      advance(q);advance(alt)
    }
  }
  const first=k=>rows.findIndex(r=>abs(r[k])>c.floor)
  return {rows,initial,changed,first:first(7),firstShell:first(2),firstGate:first(9),peak:Math.max(...rows.map(r=>r[7])),
    columns:'tick delta_kappa_B delta_h_B delta_memory_B delta_phase_B delta_J_B delta_log_ratio_B norm_delta_Omega_B delta_J_A delta_p_A delta_rho_A input_delta_rho input_delta_p_gain input_delta_p_spring delta_gain_B_next phase_A_control phase_A_changed phase_B'.split(' '),
    detail:{columns:'tick k_control k_selected k_live h_control h_selected h_live rho_donor p_donor rho_control p_control J_A_control J_A_changed J_B_control J_B_selected m_control m_selected phase_B_control phase_B_selected h_A_control h_A_changed'.split(' '),rows:details}}
}
function coupling(b,r,p){return defaults.alpha*p*gate(b.h)*(r-.5)}

// A tape contains the two donor scalars captured BEFORE each live tick.
function record(pair,bit,amount,n){
  const q=clone(pair),tape=[]
  transform(q[0],'turn',amount*bit)
  for(let i=0;i<n;i++){
    tape.push([rho(q[0]),gate(q[0].h)])
    advance(q)
  }
  return tape
}
function runTape(start,tape,n){
  const b=copy(start)
  for(let j=0;j<n;j++)receive(b,...tape[j])
  return b
}
const offsets=Array.from({length:8},(_,i)=>-.06+.12*i/7)
const median=values=>{
  const a=values.slice().sort((x,y)=>x-y)
  return (a[a.length>>1]+a[(a.length-1)>>1])/2
}
function memory(p){
  const replay=p.suite==='replay',dx=replay?offsets:[-.044,.003,.047],dy=replay?offsets:[-.052,-.019,.018,.054]
  const tail=replay?1024:512, n=p.write, angle0=angle(prepare()[1]),maxDelay=replay?1:4
  const refs=dy.map(y=>angle0-y),trials=[],columns=['donor','receiver','start_delay','assigned','played']
  const originOf=b=>{
    const t=angle(b)
    return refs.reduce((k,v,i)=>abs(v-t)<abs(refs[k]-t)?i:k,0)
  }
  for(let j=0;j<dy.length;j++){
    const group=dx.map(x=>{
      const q=prepare(defaults,x,dy[j],2996),past=[]
      for(let z=0;z<4;z++){past.push(copy(q[1]));advance(q)}
      return {q,past}
    })
    for(let delay=0;delay<maxDelay;delay++){
      const tapes=group.map(({q})=>[-1,0,1].map(bit=>record(q,bit,p.amount,n+(!bit&&replay?tail:0))))
      for(let i=0;i<group.length;i++){
        const {q,past}=group[i],b=q[1],nullTape=tapes[i][1],twin=runTape(b,nullTape,n)
        const local=copy(past.at(-p.age))
        const branches=[]
        for(const bit of [-1,1]){
          for(const played of p.sourceMode==='foreign'?[-1,1]:[p.sourceMode==='blocked'?0:bit]){
            const donor=p.sourceMode==='foreign'?(i+1)%group.length:i
            const state=runTape(b,tapes[donor][played+1],n)
            const trial={info:[i,j,delay,bit,played],bit,state,
              values:Array.from({length:7},()=>new Float64Array(tail+1))}
            branches.push(trial);trials.push(trial)
          }
        }
        for(let lag=0;lag<=tail;lag++){
          if(lag){
            if(replay)receive(twin,...nullTape[n+lag-1])
            else receive(twin,0,0)
            receive(local,0,0)
          }
          for(const {state:s,values:v} of branches){
            if(lag){
              if(replay)receive(s,...nullTape[n+lag-1])
              else receive(s,0,0)
            }
            v[0][lag]=s.m-b.m;v[1][lag]=s.m-local.m;v[2][lag]=s.m-twin.m
            v[3][lag]=norm(s)-norm(twin);v[4][lag]=s.h-twin.h
            v[5][lag]=ratio(s)-ratio(twin);v[6][lag]=originOf(s)
          }
        }
      }
      for(const {q,past} of group){past.push(copy(q[1]));advance(q)}
    }
  }
  const rows=[],N=trials.length
  const modes=['frozen','free','twin','norm','shell','ratio']
  let last=-1
  // Sign rules are fixed at writing. A reversal can invert the score.
  for(let lag=0;lag<=tail;lag++){
    const hits=[0,0,0,0,0,0],ties=hits.slice(),pos=[],neg=[]
    let origins=0,joint=0
    for(const {values:v,bit,info} of trials){
      const own=v[6][lag]===info[1]
      origins+=+own
      for(let k=0;k<6;k++){
        const y=v[k][lag]
        if(abs(y)<=p.floor)ties[k]++
        else if(Math.sign(y)*(k>=3?-1:1)===bit){hits[k]++;if(k===p.reading&&own)joint++}
        if(k===p.reading)(bit>0?pos:neg).push(y)
      }
    }
    if(replay){hits[1]=null;ties[1]=null}
    if(hits[p.reading]===N)last=lag
    const count=hits[p.reading],unresolved=ties[p.reading]
    rows.push([lag,count,unresolved,N-count-unresolved,origins,joint,median(pos),median(neg),
      Math.min(...pos),Math.max(...pos),Math.min(...neg),Math.max(...neg),...hits,...ties,N,p.floor])
  }
  return {rows,N,last,tail,replay,modes,
    columns:['lag','correct','unresolved','wrong','origin_correct','joint','positive_median','negative_median','positive_min','positive_max','negative_min','negative_max',
      ...modes.map(k=>k+'_correct'),...modes.map(k=>k+'_unresolved'),'trials','threshold'],
    trials:trials.map(({info,values})=>({info,values})),trialColumns:[...columns,'lag',...modes.map(k=>'delta_'+k),'origin_decoded']}
}
// Targeted 042 studies. Each no-turn branch serves both signs of one preparation.
function preparations(action){
  for(let i=0;i<3;i++)for(let j=0;j<4;j++){
    const q=prepare(defaults,[-.044,.003,.047][i],[-.052,-.019,.018,.054][j],2996),past=[]
    for(let t=0;t<4;t++){past.push(copy(q[1]));advance(q)}
    for(let delay=0;delay<4;delay++){
      action(q,past,[i,j,delay])
      past.push(copy(q[1]));advance(q)
    }
  }
}
const freeStep=b=>receive(b,0,0)
function freeAt(start,lag){
  const b=copy(start)
  for(let i=0;i<lag;i++)freeStep(b)
  return b
}
const tie=Number.EPSILON*16
function alignment(p){
  const rows=[],samples=Array.from({length:16},()=>[])
  let wins=0,ties=0
  preparations((q,past,info)=>{
    const saved=[1,2,3,4].map(k=>freeAt(past.at(-k),p.lag).m)
    const states=[clone(q),clone(q),clone(q)]
    transform(states[1][0],'turn',-p.amount);transform(states[2][0],'turn',p.amount)
    for(let w=1;w<p.base+4;w++){
      for(const s of states)advance(s)
      if(w<p.base)continue
      const [twin,minus,plus]=states.map(s=>freeAt(s[1],p.lag).m)
      const errors=saved.map(x=>abs(x-twin)),low=Math.min(...errors)
      const best=errors.map(e=>e<=low+tie),multiple=best.filter(Boolean).length>1
      if(multiple)ties++
      else if(best[(3-w%4+4)%4])wins++
      for(let k=1;k<=4;k++){
        const index=(w-p.base)*4+k-1
        for(const bit of [-1,1]){
          const delta=(bit>0?plus:minus)-saved[k-1]
          samples[index].push([...info,w,k,bit,saved[k-1]-twin,delta,+best[k-1],+multiple])
        }
      }
    }
  })
  samples.forEach((a,i)=>{
    const w=p.base+Math.floor(i/4),k=i%4+1
    const err=a.map(r=>abs(r[6])),ok=a.filter(r=>r[5]*r[7]>p.floor).length,blank=a.filter(r=>abs(r[7])<=p.floor).length
    rows.push([i+1,w,k,w+k,+((w+k)%4===0),median(err),maxValue(err),a.filter(r=>r[8]).length/2,a.filter(r=>r[9]).length/2,
      ok,blank,96-ok-blank,p.lag,p.floor])
  })
  return {rows,wins,ties,columns:'cell W age gap aligned median_abs_error max_abs_error best_of_48 tied_of_48 correct unreadable wrong lag threshold'.split(' '),
    detail:{columns:'donor receiver delay W age bit copy_minus_twin B_minus_copy best tied'.split(' '),rows:samples.flat()}}
}
const maxValue=a=>Math.max(...a)
const resetKeys=['intact','once','repeated','memory_and_omega']
function regeneration(p){
  const trials=[],rows=[]
  let residual=0
  preparations((q,past,info)=>{
    const pre=runTape(q[1],record(q,0,0,p.write),p.write)
    for(const bit of [-1,1]){
      const twin=copy(pre),live=runTape(q[1],record(q,bit,p.amount,p.write),p.write)
      const once=copy(live);once.m=twin.m
      const held=copy(once),both=copy(once)
      both.x=twin.x.slice();both.y=twin.y.slice()
      const branches=[live,once,held,both],values=Array.from({length:10},()=>new Float64Array(257))
      let expected=0
      for(let lag=0;lag<=256;lag++){
        if(lag){
          held.m=twin.m
          freeStep(twin)
          for(const b of branches)freeStep(b)
        }
        const j=J(once),u=J(twin)
        values[8][lag]=j/(1+abs(j))-u/(1+abs(u))
        if(lag)expected=.99*expected+.01*values[8][lag]
        values[9][lag]=expected
        for(let k=0;k<4;k++){
          values[2*k][lag]=branches[k].m-twin.m
          values[2*k+1][lag]=branches[k].h-twin.h
        }
        residual=Math.max(residual,abs(values[2][lag]-expected))
      }
      trials.push({info:[...info,bit],values})
    }
  })
  const columns=['lag',...resetKeys.map(k=>k+'_correct'),...resetKeys.map(k=>k+'_unresolved'),
    ...resetKeys.map(k=>k+'_median_abs'),...resetKeys.map(k=>k+'_plus'),...resetKeys.map(k=>k+'_minus'),
    'threshold','measure']
  for(let lag=0;lag<=256;lag++){
    const ok=[],blank=[],size=[],plus=[],minus=[]
    for(let k=0;k<4;k++){
      const y=trials.map(t=>t.values[2*k+p.measure][lag])
      ok.push(y.filter((z,i)=>z*trials[i].info[3]*(p.measure?-1:1)>p.floor).length)
      blank.push(y.filter(z=>abs(z)<=p.floor).length)
      size.push(median(y.map(abs)))
      plus.push(median(y.filter((_,i)=>trials[i].info[3]===1)))
      minus.push(median(y.filter((_,i)=>trials[i].info[3]===-1)))
    }
    rows.push([lag,...ok,...blank,...size,...plus,...minus,p.floor,p.measure?'shell':'memory'])
  }
  const full=rows.filter(r=>r[2]===96).map(r=>r[0])
  return {rows,columns,residual,full,reset:true,trials,
    trialColumns:['donor','receiver','delay','bit','lag',...resetKeys.flatMap(k=>[k+'_memory',k+'_shell']),'delta_J_normalized','convolution']}
}
// Research 042. Only B's oscillator factors cross the one-time reset.
// The twin always supplies memory, counter, shell state and velocity.
export const carrierNames=['Twin only','Total norm','Relative magnitudes','All magnitudes',
  'Common phase','Norm + common phase','Ratios + common phase','Magnitudes + common phase',
  'Relative phases','Norm + relative phases','Relative geometry','Magnitudes + relative phases',
  'All phases','Norm + phases','Normalized state','Full oscillators','Unit norm control','Scale removal control']
const grids=[
  [[-.044,.003,.047],[-.052,-.019,.018,.054]],
  [[-.053,-.008,.056],[-.047,-.025,.009,.049]]
]
const trialInfo=['grid','trial','donor_rad','receiver_offset','delay','turn_sign']
function cutPairs(p,visit){
  for(const grid of p.grid==='both'?[0,1]:[p.grid==='fresh'?1:0]){
    let trial=0
    for(const x of grids[grid][0])for(const y of grids[grid][1]){
      const q=prepare(defaults,x,y,3000)
      for(let delay=0;delay<4;delay++){
        const write=bit=>runTape(q[1],record(q,bit,p.amount,p.write),p.write)
        const twin=write(0)
        for(const sign of [-1,1])visit(write(sign),twin,q[1],[grid?'fresh':'original',trial++,x,y,delay,sign])
        advance(q)
      }
    }
  }
}
function mix(live,twin,mask){
  const s=copy(twin),scale=mask&1?live:twin,shape=mask&2?live:twin
  const base=mask&4?live:twin,relative=mask&8?live:twin
  // Q0 and Qi/Q0 are unit complex phases. Preserve intact components exactly.
  const common=z=>atan2(z.y[0],z.x[0])
  const shift=base===relative?0:common(base)-common(relative)
  const factor=scale===shape?1:norm(scale)/norm(shape)
  for(let j=0;j<3;j++){
    const x=relative.x[j],y=relative.y[j]
    const f=shape===relative?factor:factor*hypot(shape.x[j],shape.y[j])/hypot(x,y)
    s.x[j]=f*(x*cos(shift)-y*sin(shift))
    s.y[j]=f*(y*cos(shift)+x*sin(shift))
  }
  return s
}
function unit(s){
  const n=norm(s),out=copy(s)
  for(const a of [out.x,out.y])for(let j=0;j<3;j++)a[j]/=n
  return out
}
const seriesOf=n=>Array.from({length:n},()=>new Float64Array(257))
const signMedian=(trials,key,t)=>median(trials.map(a=>a.info[5]*a.values[key][t]))

function carrierStudy(p){
  const trials=[],m=p.mask
  cutPairs(p,(live,twin,before,info)=>{
    const b=copy(twin),neutral=unit(twin)
    const parts=Array.from({length:16},(_,mask)=>mix(live,twin,mask))
    parts.push(unit(parts[2]),mix(parts[1],twin,2))
    const baseline=ratio(live)-ratio(before),vsTwin=ratio(live)-ratio(twin)
    const values=seriesOf(22)
    for(let t=0;t<=256;t++){
      if(t){
        freeStep(b);freeStep(neutral)
        for(const s of parts)freeStep(s)
      }
      const ref=m===16?neutral:b
      for(let k=0;k<18;k++)values[k][t]=parts[k].m-(k===16?neutral:b).m
      values[18][t]=J(parts[m])-J(ref)
      values[19][t]=ratio(parts[m])-ratio(ref)
      values[20][t]=norm(parts[m])-norm(ref)
      values[21][t]=ratio(parts[15])-ratio(b)
    }
    trials.push({info:[...info,baseline,vsTwin,m],values})
  })
  const N=trials.length,rows=[],map=[],full=[],reverse=[]
  let error=0,total=0
  for(let t=0;t<=256;t++){
    // The map encodes the count in each direction separately, even for mixed signs.
    const cells=carrierNames.map((_,k)=>{
      let same=0,opposite=0
      const signed=trials.map(({info,values})=>{
        const x=values[k][t]*info[5]
        if(x>p.floor)same++
        if(x< -p.floor)opposite++
        return x
      })
      return [median(signed),same,opposite]
    })
    map.push(cells)
    const [mid,ok,opp]=cells[m]
    if(ok===N)full.push(t)
    if(opp===N)reverse.push(t)
    const y=trials.map(({values})=>{
      error+=(values[m][t]-values[15][t])**2
      total+=values[15][t]**2
      return values[m][t]
    })
    rows.push([t,mid,ok,opp,N-ok-opp,median(y.map(abs)),signMedian(trials,18,t),
      signMedian(trials,19,t),signMedian(trials,20,t),signMedian(trials,21,t),
      cells[15][0],cells[1][0],cells[2][0],p.floor,m,...cells.map(c=>c[0])])
  }
  const cutScore=index=>trials.filter(a=>-a.info[5]*a.info[index]>1e-9).length
  return {N,trials,rows,map,full,reverse,cutPre:cutScore(6),cutTwin:cutScore(7),
    error:total?sqrt(error/total):null,
    columns:[...'lag signed_memory same opposite unresolved median_abs_memory signed_J signed_log_ratio signed_norm full_log_ratio full_memory norm_memory shape_memory threshold mask'.split(' '),
      ...carrierNames.map((_,k)=>'signed_M_'+k)],
    trialColumns:[...trialInfo,'log_cut_minus_before','log_cut_minus_twin','mask','lag',
      ...carrierNames.map((_,k)=>'delta_M_'+k),'delta_J','delta_log_ratio','delta_norm','full_delta_log_ratio']}
}
function swap02(s){
  const r=copy(s)
  r.x.reverse();r.y.reverse()
  return r
}
// Accumulate M differences before adding the common memory back. This avoids
// subtracting two numbers around 0.1 to locate a maximum of order 1e-13.
function difference(j,k){
  return j*k>=0?(j-k)/((1+abs(j))*(1+abs(k))):j/(1+abs(j))-k/(1+abs(k))
}
function peaks(a){
  let best=-1,next=-1,ticks=[]
  for(let i=0;i<a.length;i++){
    const v=abs(a[i])
    if(v>best){next=best;best=v;ticks=[i]}
    else if(v===best){ticks.push(i);next=best}
    else if(v>next)next=v
  }
  return {ticks,gap:best-next,best}
}
function channelSwap(p){
  const trials=[],rows=[],paired=p.precision==='paired'
  let stronger=0
  cutPairs(p,(live,twin,before,info)=>{
    const a=mix(live,twin,2),u=copy(twin),b=swap02(a),v=swap02(u)
    const values=seriesOf(16)
    let da=0,db=0
    for(let t=0;t<=256;t++){
      if(t)for(const z of [a,u,b,v])freeStep(z)
      const ja=J(a),ju=J(u),jb=J(b),jv=J(v)
      if(t){
        da=.99*da+.01*difference(ja,ju)
        db=.99*db+.01*difference(jb,jv)
      }
      const directA=a.m-u.m,directB=b.m-v.m
      const normal=paired?da:directA,swapped=paired?db:directB
      if(t&&normal*swapped>0&&abs(swapped)>abs(normal))stronger++
      const row=[normal,swapped,swapped-normal,ja-ju,jb-jv,ratio(a)-ratio(u),ratio(b)-ratio(v),
        v.m-u.m,jv-ju,ratio(v)-ratio(u),directA,directB,directB-directA,da,db,db-da]
      for(let k=0;k<row.length;k++)values[k][t]=row[k]
    }
    const timing=values.slice(0,3).map(peaks)
    trials.push({info:[...info,...timing.flatMap(x=>[x.ticks.join('|'),x.gap])],values,timing})
  })
  const N=trials.length
  for(let i=0;i<=256;i++){
    const signed=Array.from({length:7},(_,k)=>signMedian(trials,k,i))
    const raw=[7,8,9].map(k=>median(trials.map(t=>t.values[k][i])))
    const gain=trials.filter(t=>t.values[0][i]!==0).map(t=>t.values[1][i]/t.values[0][i])
    const above=[0,1,2].map(k=>trials.filter(t=>abs(t.values[k][i])>p.floor).length)
    const counts=[0,1,2].map(k=>trials.filter(t=>t.timing[k].ticks.includes(i)).length)
    rows.push([i,...signed,...raw,gain.length?median(gain):null,...above,...counts,p.floor])
  }
  const timing=[0,1,2].map(k=>{
    const medianPeak=peaks(rows.map(r=>r[k+1]))
    const t=medianPeak.ticks[0], a=trials.map(tr=>tr.timing[k])
    return {t,ties:a.filter(x=>x.ticks.length>1).length,
      unique:a.filter(x=>x.ticks.length===1&&x.ticks[0]===t).length,
      minGap:Math.min(...a.map(x=>x.gap)),height:medianPeak.best}
  })
  return {N,rows,trials,stronger,timing,
    columns:'lag normal_M swapped_M change_M normal_J swapped_J normal_log swapped_log twin_shift_M twin_shift_J twin_shift_log median_gain above_normal above_swapped above_change peak_normal peak_swapped peak_change threshold'.split(' '),
    trialColumns:[...trialInfo,...'normal_peaks normal_gap swapped_peaks swapped_gap change_peaks change_gap lag normal_M swapped_M change_M normal_J swapped_J normal_log swapped_log twin_shift_M twin_shift_J twin_shift_log direct_M direct_swap direct_change paired_M paired_swap paired_change'.split(' ')]}
}
// Shared historical math only. Portal-gate trials own their states and one-way links.
export const portalPhysics={birth,step,copy,transform,mix,swap02,angle,gate,norm,rho,J,ratio}
export function compute(p){
  if(p.view==='carrier-study'||p.view==='channel-swap'){
    const d=p.view==='carrier-study'?carrierStudy(p):channelSwap(p)
    const setup=['write_ticks','turn_rad','calculation'],meta=[p.write,p.amount,p.precision||'direct']
    d.columns.push('grid',...setup)
    for(const row of d.rows)row.push(p.grid,...meta)
    d.trialColumns.push(...setup,'threshold')
    d.provenance=[...meta,p.floor]
    return d
  }
  if(p.view==='clock-test')return alignment(p)
  if(p.view==='reset-test')return regeneration(p)
  if(p.view==='portal')return pairRun(p)
  if(p.view==='stability')return stability(p)
  if(p.view==='phase-probe')return probe(p)
  if(p.view==='after-link')return memory(p)
  throw Error('Unknown portal tool')
}
