// Research 040. All numerical inputs are copies or independent scalar controls.
const pi=Math.PI
const finite=Number.isFinite
export const orders=[1,3,6,12]
const median=a=>{
  a=a.filter(finite).sort((x,y)=>x-y)
  return a.length?(a[(a.length-1)>>1]+a[a.length>>1])/2:null
}
function direction(v,q){
  if(!v||!v.every(finite))return [null,null]
  const max=Math.max(...v.map(Math.abs))
  if(!max)return [null,0]
  const u=v.map(x=>x/max)
  const x=(u[q]-u[q+2])/Math.SQRT2,y=(u[q]+u[q+2]-2*u[q+4])/Math.sqrt(6)
  const rel=Math.hypot(x,y)/Math.hypot(...u)
  return [rel>1e-10?Math.atan2(y,x):null,rel]
}
export function bearings(omega,p,clock){
  const q=p.component==='imag'?1:0
  const k=['A','B','C'].indexOf(p.component)*2
  function angle(v,i){
    if(p.component==='clock')return [finite(clock?.[i])?2*pi*clock[i]/p.ticks:null,null]
    if(k<0)return direction(v,q)
    if(!v||!finite(v[k])||!finite(v[k+1])||!(v[k]||v[k+1]))return [null,null]
    return [Math.atan2(v[k+1],v[k]),null]
  }
  const columns=['sample','theta_rad','relative_length',...orders.flatMap(m=>['cos'+m,'sin'+m,'change'+m])]
  const rows=omega.map((v,i)=>{
    const [theta,r]=angle(v,i)
    return [i,theta,r,...orders.flatMap(m=>theta==null?[null,null,null]:[Math.cos(m*theta),Math.sin(m*theta),null])]
  })
  if(rows.length<=p.lag)throw Error('Choose a smaller lag for this recording.')
  for(let i=p.lag;i<rows.length;i++){
    const a=rows[i-p.lag],b=rows[i]
    if(a[1]==null||b[1]==null)continue
    for(let j=3;j<b.length;j+=3)b[j+2]=Math.hypot(b[j]-a[j],b[j+1]-a[j+1])/2
  }
  const tail=rows.slice(-Math.min(rows.length-p.lag,p.span))
  const valid=tail.filter(r=>finite(r[5])).length
  const med=orders.map((_,j)=>median(tail.map(r=>r[5+j*3])))
  return {columns,rows,lag:p.lag,med,valid,total:tail.length,
          detail:{columns:['order','lag','from_sample','to_sample','valid_pairs','median_change'],
          rows:orders.map((m,j)=>[m,p.lag,tail[0][0],tail.at(-1)[0],valid,med[j]])}}
}

// Positive inputs, 1 < A < 5, B >= 0. The quadratic in x + 1/x increases
// above 2, so a pair of additional positive roots exists iff 3A > B + 5.
export function mapValue(x,A,B){
  const z=x*x
  // Factor f(x) − 1 near the repeller so a start at unity stays there exactly.
  if(Math.abs(x-1)<.05)return 1+(A-1)*(x-1)*(x+1)*(z+1)/(z*z+B*z+A)
  return (A*z*z+B*z+1)/(z*z+B*z+A)
}
export function slope(x,A,B){
  const z=x*x
  return 2*x*(A-1)*(B*(z*z+1)+2*(A+1)*z)/(z*z+B*z+A)**2
}
export function attractors({A,B,x0,steps}){
  if(!(A>1&&A<5&&B>=0&&x0>0))throw Error('Use 1 < A < 5, B ≥ 0 and a positive initial value.')
  const gap=3*A-5-B,split=gap>0
  // Solve in y-2 to avoid cancellation near the branch point.
  const h=split?2*gap/(5-A+Math.sqrt((5-A)**2+4*gap)):0
  const outer=1+(h+Math.sqrt(h*(4+h)))/2
  const roots=(split?[1/outer,1,outer]:[1]).map(x=>[x,slope(x,A,B),
    x===1?(gap===0?'neutral':split?'repelling':'attracting'):'attracting'])
  const limit=x0===1?1:x0>1?outer:1/outer
  const columns=['iteration','x','paired','log_x','log_paired','product_error','target_error','local_slope','step_size']
  const rows=[]
  let x=x0,y=1/x0
  for(let i=0;i<=steps;i++){
    const next=mapValue(x,A,B)
    rows.push([i,x,y,Math.log(x),Math.log(y),Math.abs(x*y-1),Math.abs(x-limit),slope(x,A,B),Math.abs(next-x)])
    x=next;y=mapValue(y,A,B)
  }
  const reach=rows.findIndex(r=>r[6]<=1e-6)
  return {columns,rows,roots,limit,reach,A,B,outer,extent:Math.max(1.5,Math.abs(Math.log(x0))*1.12,Math.log(outer)*1.2),
          detail:{columns:['x','derivative','linear_stability'],rows:roots}}
}

export const power=12/pi
// Positive half of the 16-point Gauss–Legendre rule, paired by symmetry.
const nodes=[.09501250983763744,.2816035507792589,.4580167776572274,.6178762444026438,
             .755404408355003,.8656312023878318,.9445750230732326,.9894009349916499]
const weights=[.1894506104550685,.1826034150449236,.16915651939500254,.14959598881657674,
               .12462897125553387,.09515851168249278,.06225352393864789,.027152459411754095]
const rule=nodes.flatMap((v,i)=>[[(1-v)/2,weights[i]/2],[(1+v)/2,weights[i]/2]])
export function phaseStudy({A,eta,gamma,k0,phi0,cutoff}){
  if(!(A>0&&gamma>0&&k0>0&&eta>=0&&eta<1))throw Error('Use positive A, γ and κ₀ with 0 ≤ η < 1.')
  const phi=phi0*pi/180,rate=(power-2)*A/gamma,initial=k0**(2-power),budget=initial/rate
  const integral=(a,b)=>Math.cos(6*(2*phi+a+b))*Math.sin(6*(b-a))/6
  const used=s=>s+eta*integral(0,s)
  function solve(a,b,test){
    for(let j=0;j<60;j++){const c=(a+b)/2;if(test(c))b=c;else a=c}
    return (a+b)/2
  }
  const end=solve(0,budget+1,s=>used(s)>=budget)
  // Evaluate against the terminal phase near divergence, without subtracting
  // two nearly equal powers of curvature.
  const Y=s=>s===0?initial:s>=end?0:rate*(end-s+eta*integral(s,end))
  function interval(a,b){
    let dt=0,weighted=0
    const near=end-b<b-a
    for(const [u,w] of rule){
      const s=near?b-(b-a)*u**4:a+(b-a)*u
      const t=w*(b-a)*(near?4*u**3:1)*Math.max(0,Y(s))**(1/(power-2))/gamma
      dt+=t;weighted+=t*Math.cos(12*(phi+s))
    }
    return [dt,weighted]
  }
  // Each interval is within one 15-degree sector of the unwrapped advance.
  // Keep the exact end of each completed circuit, and one final partial row.
  const subdivisions=Math.max(2,Math.min(32,Math.floor(3000/(12*end/pi))))
  const n=12*subdivisions,turns=end/pi
  const rows=[],cycles=[],dwell=Array(12).fill(0)
  let t=0,total=0,s0=0,t0=0,w0=0,cutIndex=-1,first=0
  function record(s){
    const y=Y(s)
    rows.push([rows.length,s,t,s/pi,phi+s,y,y>0?y**(-1/(power-2)):null,Math.cos(12*(phi+s)),
      s?integral(0,s)/s:null,t?total/t:null,y-(initial-rate*s),...dwell])
  }
  record(0)
  const count=Math.ceil(turns*n)
  for(let k=1;k<=count;k++){
    const a=(k-1)*pi/n,b=k===count?end:k*pi/n
    if(!(b>a))break
    const sector=Math.floor(((k-1)%n)/subdivisions)
    const [dt,dw]=interval(a,b)
    if(cutIndex<0&&cutoff>t&&cutoff<t+dt){
      const stop=solve(a,b,s=>t+interval(a,s)[0]>=cutoff)
      if(stop>a&&stop<b){
        const [tt,ww]=interval(a,stop)
        t+=tt;total+=ww;dwell[sector]+=tt
        record(stop);cutIndex=rows.length-1
        t-=tt;total-=ww;dwell[sector]-=tt
      }
    }
    t+=dt;total+=dw;dwell[sector]+=dt
    record(b)
    if(cutIndex<0&&t>=cutoff)cutIndex=rows.length-1
    if(k%n===0||k===count){
      const full=Math.abs(b-s0-pi)<1e-11
      cycles.push([cycles.length+1,full?1:0,first,rows.length-1,s0,b,t0,t,
        integral(s0,b)/(b-s0),(total-w0)/(t-t0),Y(b)-Y(s0),Y(b)-Y(s0)+rate*(b-s0)])
      first=rows.length-1;s0=b;t0=t;w0=total
    }
  }
  const full=cycles.filter(c=>c[1])
  const T0=k0**(1-power)/(A*(power-1))
  const columns=['index','advance_rad','time','turns','phase_rad','Y','kappa','cos12','angle_mean','time_mean',
      'Y_minus_unmodulated',...dwell.map((_,i)=>'sector_'+i+'_time')]
  return {columns,rows,cycles,T:t,T0,turns,full,rate,phi,eta,cutIndex:cutIndex<0?rows.length-1:cutIndex,
    detail:{columns:['circuit','complete','from_index','to_index','start_rad','end_rad','start_time','end_time',
    'angle_mean','time_mean','delta_Y','residual'],rows:cycles}}
}
