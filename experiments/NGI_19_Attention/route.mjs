// NGI 19. Passive 047 Exchange calendars with a single optional route deviation.
// Current sign code 0 = -120 degrees, 1 = +120 degrees. Both start at 0.
import {read,tape} from '../NGI_18_Encounter/observer.mjs'
export function loadPair(dir,seed){
 const own=read(dir,seed),other=read(dir,seed===24?3101:seed^1)
 const Q=own.omega.map(v=>{
   const C=((v[0]+v[2]+v[4])**2+(v[1]+v[3]+v[5])**2)/3
   return (2*C-1)**2
 })
 return {own,other,seed,Q}
}
export function calendar(pair,delay,origin){
 const {own,other,seed,Q}=pair
 const {frames:F}=tape(own,other,seed,{origin,delay,reader:'relative',mixed:false})
 // Only odd delays, 12 samples per turn, indexed contacts and 82° width.
 // An eligible arrival is itself a release opportunity. Distinguish the
 // angle of each possible target from the letter chosen at the receiver.
 for(let t=0;t<F.length;t++){
   const f=F[t];f.Q=Q[t];f.high=Q[t]>=.99
   f.own=!!f.match; f.foreign=false; f.aligned=0
   if(!f.mask)continue
   const a=F[t-delay]
   let re=0,im=0
   const x=own.omega[t],y=other.omega[t-delay]
   for(let k=0;k<6;k+=2){
     re+=x[k]*y[k]+x[k+1]*y[k+1]
     im+=x[k]*y[k+1]-x[k+1]*y[k]
   }
   f.foreign=re*re+im*im>=.99
   for(let b=0;b<=1;b++)if((a.j+2-b)%3===f.j)f.aligned|=1<<b
 }
 return {F,delay,origin,seed}
}
// The visits offered to selectors are logged before looking at the future.
// Only the scorer has mask data for arrivals still in transit.
export function replay(C,rule='always',probe=-1,collect=false,visitor=null){
 const {F,delay}=C
 const lastGap=new Int32Array(6).fill(-1), matured=[0,0]
 const pole=[0,0],depart=new Uint8Array(F.length)
 const heard=[false,false],miss=[0,0],met=[false,false],dry=[0,0]
 const counts={sent:0,due:0,contact:0,meets:0,own:0,foreign:0,flips:0,override:0}
 const visits=[],hits=[],passed=[]
 for(let t=0;t<F.length;t++){
   const f=F[t],i=t-delay
   let meeting=false
   if(i>=0&&F[i].active){
     const src=F[i].side,bit=1<<depart[i]
     counts.due++;matured[src]++
     if(f.mask&bit){
        counts.contact++
        lastGap[(1-src)*3+(F[i].j+2-depart[i])%3]=matured[src]
        if(collect)hits.push(t)
        if(f.own){counts.own++;if(collect)passed.push(t)}
        if(f.foreign)counts.foreign++
        meeting=!!(f.aligned&bit)
        heard[src]=true;miss[src]=0
     }else miss[src]++
     if(meeting){met[src]=true;dry[src]=0}else dry[src]++
   }
   if(!f.active)continue
   const s=f.side
   if(meeting){
      counts.meets++
      const old=pole[s]
      if(rule==='always')pole[s]^=1
      else if(rule==='side')pole[s]=1-s
      else if(rule==='local')pole[s]=+(!s&&f.high)
      else if(rule==='verdict')pole[s]=+(!s&&f.own)
      else if(rule==='reopen')pole[s]=f.high?1-pole[s]:pole[s]
      else if(rule==='opposed')pole[s]=1-pole[1-s]
      else if(rule==='pair')pole[s]=f.high?1-pole[1-s]:pole[1-s]
      else if(rule==='inverse')pole[s]=f.high?pole[1-s]:1-pole[1-s]
      else if(rule==='align')pole[s]=f.high?1-pole[1-s]:pole[s]
      else if(rule!=='hold')throw Error(rule)
      counts.flips+=+(old!==pole[s])
   }
   let b=pole[s]
   if(collect||visitor){
     const idx=(1-s)*3+(f.j+1+b)%3
     const gapAge=lastGap[idx]<0?-1:matured[s]-lastGap[idx]
     const input={t,s,gapAge,j:f.j,high:f.high,Q:f.Q,sign:b,same:b===pole[1-s],meeting,heard:heard[s],miss:miss[s],met:met[s],dry:dry[s]}
     if(collect)visits.push(input)
     if(visitor?.(input)){b^=1;counts.override++}
   }
   if(t===probe){b^=1;counts.override++}
   depart[t]=b;counts.sent++
 }
 return {counts,visits,hits,passed,depart}
}
