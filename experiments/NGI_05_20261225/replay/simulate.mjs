// Independent NGI 05 calculation. Node 24, no dependencies. No code from the ZIP is loaded.
// Input is only the geometry JSON from commit fe00eb9. Output is JSON on stdout.
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const {shell, faces} = JSON.parse(readFileSync(0,'utf8'));
const {PI,cos,sin,atan2,hypot,sqrt,abs,imul} = Math;
const degree = PI/180;
function plus([a,b],[c,d]){return [a+c,b+d]}
function scaled([a,b],s){return [s*a,s*b]}
function product([a,b],[c,d]){return [a*c-b*d,b*c+a*d]}
function phasor(t){return [cos(t),sin(t)]}
function dot([a,b],[c,d]){return a*c+b*d}
function unit(a){return scaled(a,1/hypot(...a))}
const normals = faces.map(face => unit(face.map(i=>shell[i].slice(0,2)).reduce(plus)));
const weights = normals.map(n=>product(n, [normals[0][0],-normals[0][1]]));
assert.ok(weights[1][1]>0 && hypot(...weights.reduce(plus))<1e-12);
const raw = [weights[0],weights[2]];
const reference = [[1,0],[0,1]];
const stretch = ([a,b])=>[[1+a,b],[b,1-a]];
const rotate = p => [phasor(2*PI*p),phasor(2*PI*p+PI/2)];
const matrixVector = (m,x)=>plus(scaled(m[0],x[0]),scaled(m[1],x[1]));
const transformed = (M,x)=>scaled(unit(matrixVector(M,x)),hypot(...x));
function angle(M,U){
  const [a,b] = U.map(v=>matrixVector(M,v));
  return atan2(abs(a[0]*b[1]-a[1]*b[0]),dot(a,b))/degree;
}
// Condition from the stable singular values of a 2x2 map. Does not
// take the difference between two almost equal squared norms.
function aspect([[a,b],[c,d]]){
  const r = hypot(a+d,b-c), s = hypot(a-d,b+c);
  return (r+s)/abs(r-s);
}
function contract(M,v){
  const a = unit(matrixVector(M,v));
  const basis = M.map(w=>plus(w,scaled(a,-.5*dot(w,a))));
  const factor = 1/Math.max(...basis.map(w=>hypot(...w)));
  return basis.map(w=>scaled(w,factor));
}

// Replicate the prescribed Mulberry32 stream. Each row used by the archive
// consumes 12 uniforms, of which only the bearing affects these Z faces.
function draw(seed){
  let s = seed>>>0;
  return ()=>{
    s = (s+0x6D2B79F5)>>>0;
    let a = imul(s ^ (s>>>15),s|1);
    a ^= a + imul(a^(a>>>7),a|61);
    return ((a^(a>>>14))>>>0) / 2**32;
  };
}
function bearings(seed){
  const random = draw(seed);
  return Array.from({length:128},()=>{
    const phi = (2*random()-1)*PI;
    for(let skip=0;skip<11;skip++)random();
    return phi;
  });
}
const bit = rnd=>rnd()<.5?-1:1;
const demo = rnd=>bit(rnd)*(.25+.4*rnd());
const cue = rnd=>+(rnd()<.5);
const jitter = rnd=>sqrt(-2*Math.log(1-rnd()))*cos(2*PI*rnd());

// Only the six incoming coordinates per face can affect the next
// coordinates. Clamped m, position, velocity, z and counter do not
// enter this free recurrence. State order is x0,y0,x1,y1,x2,y2.
const coeff = [1,1.08,1.24];
function free(s,count){
  for(let k=0;k<count;k++){
    const sx=s[0]+s[2]+s[4], sy=s[1]+s[3]+s[5];
    let x=0,y=0;
    for(let j=0;j<6;j+=2){
      const d = sqrt(s[j]**2+s[j+1]**2);
      x += d ? s[j]/d : 1;
      y += d ? s[j+1]/d : 0;
    }
    const phase=atan2(y,x), u=cos(phase), v=sin(phase);
    for(let j=0;j<6;j+=2){
      const a=s[j], b=s[j+1], q=a*a+b*b, r=sqrt(q);
      const f=.05*(coeff[j>>1]-q);
      s[j]=a+a*f+.2*(sx-3*a)+.001*(r*u-a);
      s[j+1]=b+b*f+.2*(sy-3*b)+.001*(r*v-b);
    }
  }
  return s;
}
function turn(s,t,subset=[0,2,4]){
  const c=cos(t), d=sin(t);
  for(const j of subset){
    const x=s[j],y=s[j+1];
    s[j]=x*c-y*d;
    s[j+1]=x*d+y*c;
  }
}
const base = free([.5,-.1,.3,.2,.4,-.3],3500);
const reading = s=>[(s[0]+s[2]+s[4])/sqrt(3),(s[1]+s[3]+s[5])/sqrt(3)];
function prepare(phi,offset){
  return [1,-1].map(f=>{
    const s=base.slice();
    turn(s,.3*f,[0]);turn(s,-.3*f,[4]);
    const [x,y]=reading(s);
    turn(s,phi-atan2(y,x));
    if(f<0)turn(s,offset);
    return free(s,128);
  });
}
function advance(pair,n){for(const s of pair)free(s,n)}
const fork = pair=>pair.map(x=>x.slice());
const result = {weights,search:[],runs:{},seeds:[],local:[],holdout:[],cases:[],stream:[],sequences:[],
  diagnostics:{signals:0,maxIdentityError:0,minAbsReal:Infinity,searches:0,scored:0,firstTwo512:0}, failures:[]};
// Analytic cross term used for decisions. Compare it separately to the
// three explicit powers for every query. No labels enter this decoder.
function detect(pair,z){
  const [ax,ay]=reading(pair[0]), [bx,by]=product(z,reading(pair[1]));
  const r=ax*bx+ay*by, i=ay*bx-ax*by;
  let rx=0,ix=0;
  for(const [u,v] of weights){
    const p=((ax+u*bx-v*by)**2+(ay+u*by+v*bx)**2)/3;
    rx+=u*p; ix+=v*p;
  }
  const D=result.diagnostics;
  D.signals++;
  D.maxIdentityError=Math.max(D.maxIdentityError,hypot(r-rx,i-ix));
  D.minAbsReal=Math.min(D.minAbsReal,abs(r));
  return [r,i];
}
const answer = r=>abs(r)<1e-10?0:Math.sign(r);
function teach(pair,z,target){
  const [r,i]=detect(pair,z);
  const miss=answer(r)!==target;
  if(miss && answer(r)!==0){
    // Reflection of r+i*i about the imaginary axis is -r+i*i.
    // Apply its phase ratio to the first face only.
    turn(pair[0],atan2(2*r*i,i*i-r*r));
  }
  advance(pair,1);
  return +miss;
}
const goals=[[1,1],[1,-1],[-1,1],[-1,-1]];
const jumps=weights.flatMap(w=>[product(w,w),scaled(product(w,w),-1)]);
function calibrate(seed,U,kind,tag=''){
  result.diagnostics.searches++;
  const rigid=kind==='rotation', shuffle=draw(seed+789);
  let b=[0,0], M=reference;
  for(let j=0;j<12;j++){
    const step=2**(-2-(j>>1));
    const rng=draw(seed+14431*j);
    const demos=bearings(seed+17077*j).map(phi=>{
      const offset=(rng()*2-1)*PI, k=cue(rng);
      const lesson=[k,1-k,k].map(i=>[i,demo(rng)]);
      return [prepare(phi,kind==='same'?0:offset),lesson];
    });
    const V = rigid ? [1,-1,2,-2,3,-3].map(p=>[p,0]) : jumps;
    const options=[b,...V.map(v=>plus(b,scaled(v,step)))];
    const actual=options.map(v=>{
      if(!rigid && hypot(...v)>.8)return Infinity;
      const candidate=rigid?rotate(v[0]):stretch(v);
      let cost=0,firstTwo=0;
      for(const [initial,order] of demos){
        const instructions=order.map(([id,t])=>[transformed(candidate,scaled(U[id],t)),id,Math.sign(t)]);
        for(const goal of goals){
          const pair=fork(initial);
          let time=0;
          for(const [x,id,sign] of instructions){
            const error=teach(pair,x,goal[id]*sign);
            cost+=error;
            if(time++<2)firstTwo+=error;
          }
        }
      }
      result.diagnostics.scored++;
      if(firstTwo===512)result.diagnostics.firstTwo512++;
      return cost;
    });
    const pay=actual.slice();
    if(kind==='shuffle'){
      const live=pay.map((c,i)=>i).filter(i=>isFinite(pay[i]));
      for(let n=live.length;n>1;n--){
        const a=live[n-1],b=live[Math.floor(n*shuffle())];
        [pay[a],pay[b]]=[pay[b],pay[a]];
      }
    }
    // Strict decrease retains the first tied option. Position zero is incumbent.
    let keep=0;
    for(let i=1;i<pay.length;i++)if(pay[i]<pay[keep])keep=i;
    b=options[keep];
    M=rigid?rotate(b[0]):stretch(b);
    if(tag)result.search.push([tag,j+1,step,...b,keep,actual[0],actual[keep],pay[keep],angle(M,U),aspect(M),...actual,...pay]);
  }
  if(tag)result.runs[tag]={inputs:U,basis:M};
  return [b,angle(M,U),aspect(M)];
}
const seed=40381642;
for(const kind of ['learn','same','rotation','shuffle'])calibrate(seed,raw,kind,kind);
for(const [j,gap] of [47,72,104,139].entries()){
  const phase=[23,117,221,331][j]*degree;
  calibrate(seed+6127*(j+1),[phasor(phase),phasor(phase-gap*degree)],'learn','new_'+gap);
}
for(let j=0;j<12;j++){
  const seed=9920950+j*3571;
  for(const [kind,name] of [['learn','feedback'],['shuffle','shuffled']]){
    const [b,a,K]=calibrate(seed,raw,kind);
    result.seeds.push([j,seed,name,...b,a,K,abs(a-90)]);
  }
}
const localDraw=draw(805611);
const local=bearings(107133).map((phi,id)=>{
  const state=prepare(phi,(2*localDraw()-1)*PI);
  let M=reference, errors=0;
  for(let step=1;step<=256&&errors<12;step++){
    const k=cue(localDraw), t=demo(localDraw), x=scaled(raw[k],t);
    if(teach(state,transformed(M,x),-bit(localDraw)*Math.sign(t))){
      errors++;
      M=contract(M,x);
      result.local.push([id,step,errors,k,angle(M,raw),90+Math.atan(2**(-errors)/sqrt(3))/degree,aspect(M),...M.flat()]);
    }
  }
  assert.equal(errors,12);
  return M;
});

const calibration=result.runs.learn.basis;
const oracle=stretch(scaled(product(weights[1],weights[1]),2-sqrt(3)));
const frames={original:reference,learn:calibration,rotation:result.runs.rotation.basis,
  shuffle:result.runs.shuffle.basis,local:null,oracle};
const testRandom=draw(75906611);
const make=(n,f)=>Array.from({length:n},f);
const held=bearings(63377590).map(phi=>({
  phi,offset:(2*testRandom()-1)*PI,
  teach:make(3,()=>demo(testRandom)),
  amplitude:make(4,()=>.75+.5*testRandom()),
  error:make(4,()=>jitter(testRandom))
}));
function evaluation(name,U,setting,steps=4096,shared=false,sd=0){
  let learned=0,changed=0,preserved=0,damage=0,joint=0,complete=0,blank=0;
  let sum=0,max=0;
  const angles=[];
  for(const [id,b] of held.entries()){
    const M=setting||local[id], start=prepare(b.phi,shared?0:b.offset);
    angles.push(angle(M,U));
    const probes=b.amplitude.map((a,i)=>{
      const signal=scaled(U[i>>1],i%2?-a:a);
      return transformed(M,product(signal,phasor(sd*degree*b.error[i])));
    });
    function check(pair,goal){
      const pass=[1,1];
      for(const [i,z] of probes.entries()){
        const sign=answer(detect(pair,z)[0]);
        if(sign===0)blank++;
        if(sign!==goal[i>>1]*(i%2?-1:1))pass[i>>1]=0;
      }
      return pass;
    }
    const enter=(s,goal,k,i)=>teach(s,transformed(M,scaled(U[k],b.teach[i])),goal[k]*Math.sign(b.teach[i]));
    let passed=0;
    for(const desired of goals)for(const first of [0,1]){
      const pair=fork(start);
      enter(pair,desired,first,0);enter(pair,desired,1-first,1);
      advance(pair,steps);
      const trained=+check(pair,desired).every(Boolean);
      for(const k of [0,1]){
        const s=fork(pair), correction=desired.slice();
        correction[k]*=-1;
        const untouched=transformed(M,U[1-k]), edited=transformed(M,U[k]);
        const old=detect(s,untouched)[0];
        const previous=detect(s,edited)[0];
        const reflected=enter(s,correction,k,2);
        advance(s,steps-1);
        const now=check(s,correction);
        const after=detect(s,untouched)[0], gap=abs(old-after);
        sum+=gap; max=Math.max(max,gap);
        learned+=trained; changed+=now[k]; preserved+=now[1-k]; damage+=trained*(1-now[1-k]);
        const success=trained*now[0]*now[1];
        passed+=success;
        const row=[name,id,...desired,first,k,trained,now[k],now[1-k],success,old,after];
        if(sd===0)result.cases.push(row);
        if(name==='learn'&&!success){
          const correlation=dot(unit(edited),unit(untouched));
          result.failures.push([...row,previous,correlation,reflected,old-2*previous*correlation*reflected]);
        }
      }
    }
    complete+=+(passed===16);
    joint+=passed;
  }
  const N=16*held.length;
  result.holdout.push([name,steps,sd,N,learned,changed,preserved,damage,joint,complete,blank,sum/N,max,Math.min(...angles),Math.max(...angles)]);
}
for(const [key,M] of Object.entries(frames))evaluation(key,raw,M);
evaluation('standard_frozen',raw,reference,4096,true);
evaluation('standard_learn',raw,calibration,4096,true);
for(const name of ['new_47','new_72','new_104','new_139']){
  const {inputs,basis}=result.runs[name];
  evaluation(name+'_raw',inputs,reference,128);
  evaluation(name,inputs,basis,128);
  evaluation(name+'_no_refit',inputs,calibration,128);
}
for(const sd of [.1,1,3])for(const k of ['original','learn','local','oracle']){
  evaluation(k+'_'+sd,raw,frames[k],128,false,sd);
}

const S=draw(12145134);
const item=()=>[cue(S),demo(S),bit(S)];
const stream=bearings(675190).map(phi=>({phi,offset:(2*S()-1)*PI,
  warm:make(96,item), edits:make(64,item), begin:make(2,item),
  test:make(65,()=>make(4,()=>.75+.5*S()))
}));
for(const method of ['fixed','search','on_error','not_gated']){
  let init=0,all=0,best=0,hit=0,damage=0,risk=0,slots=0;
  for(const [j,b] of stream.entries()){
    const pair=prepare(b.phi,b.offset);
    let M=method==='search'?calibration:reference,miss=0,updates=0;
    for(const [k,t,sign] of b.warm){
      const x=scaled(raw[k],t);
      const wrong=teach(pair,transformed(M,x),sign*Math.sign(t));
      miss+=wrong;
      if(updates<12 && (method==='not_gated'||(method==='on_error'&&wrong))){
        M=contract(M,x);
        updates++;
      }
    }
    if(method==='on_error'||method==='not_gated')assert.equal(updates,12);
    const goal=[j&1?-1:1,j&2?-1:1];
    const control=[1,-1];
    const give=(k,t)=>{
      if(control[k]!==goal[k])control[k]*=-1;
      teach(pair,transformed(M,scaled(raw[k],t)),goal[k]*Math.sign(t));
    };
    const test=idx=>{
      const pass=[true,true];
      for(let i=0;i<4;i++){
        const t=b.test[idx][i]*(i%2?-1:1);
        const obs=detect(pair,transformed(M,scaled(raw[i>>1],t)));
        if(answer(obs[0])!==goal[i>>1]*Math.sign(t))pass[i>>1]=false;
      }
      return pass;
    };
    const k=(j>>2)&1;
    give(k,b.begin[0][1]);give(1-k,b.begin[1][1]);advance(pair,4096);
    const trained=+test(0).every(Boolean);
    let prev=trained,won=0,atRisk=0,lost=0,registered=0;
    for(const [i,[k,t]] of b.edits.entries()){
      goal[k]*=-1;
      give(k,t);advance(pair,63);
      const flags=test(i+1);
      atRisk+=prev; lost+=prev*(+!flags[1-k]);
      prev=+flags.every(Boolean); won+=prev;
      registered+=+control.every((v,i)=>v===goal[i]);
    }
    init+=trained;all+=+(trained&&won===64);best=Math.max(best,aspect(M));
    hit+=won;damage+=lost;risk+=atRisk;slots+=registered;
    result.sequences.push([method,j,miss,angle(M,raw),aspect(M),trained,won,atRisk,lost,registered]);
  }
  result.stream.push([method,init,hit,risk,damage,all,slots,best]);
}
assert.ok(result.diagnostics.maxIdentityError<1e-12);
assert.ok(result.diagnostics.minAbsReal>1e-10);
process.stdout.write(JSON.stringify(result));
