/* Run with node tests/flow_checks.mjs PORT against a running local lab. */
import assert from 'node:assert/strict'
import {phi,observe,filterPowers,matrices,closures,spectrum,modeSeries,dualSeries} from '../web/flow-math.js'
const close=(x,y,e=2e-12)=>assert(Number.isFinite(x)&&Number.isFinite(y)&&Math.abs(x-y)<e,x+' vs '+y)
const tr=D=>D[0][0]+D[4][0]+D[8][0]
const sq=D=>D.reduce((s,[a,b])=>s+a*a+b*b,0)
function checkMatrix(D){
  close(tr(D),1)
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){
    close(D[3*i+j][0],D[3*j+i][0])
    close(D[3*i+j][1],-D[3*j+i][1])
  }
}
const projected=(D,angle)=>D.reduce((s,[x,y],j)=>{
  const theta=([0,angle,-angle][Math.floor(j/3)]-[0,angle,-angle][j%3])
  return s+(x*Math.cos(theta)+y*Math.sin(theta))/3
},0)
const values=[[1,0,1,0,1,0],[1,0,-1,0,0,0],[1e308,0,1e308,0,1e308,0],[0,0,0,0,0,0],[null,1,2,3,4,5]]
const ctrl=observe(values)
close(ctrl.center[0],1);close(ctrl.center[1],0);close(ctrl.center[2],1)
assert.equal(ctrl.pair[2],null);assert.equal(ctrl.power[3],null)
assert.equal(matrices(values[4],null,0),null)
const sector=matrices(values[0],values[1],0)
close(sq(sector.pair),.5)
for(let i=1;i<121;i++){
  const u=Array.from({length:6},(_,j)=>Math.sin(i+.41*i*j))
  const v=u.map((x,j)=>2/3*(u[j%2]+u[2+j%2]+u[4+j%2])-x)
  const a=observe([u,v])
  close(a.sectorError[0],0)
  close(matrices(u,v,0).error,0)
  for(const eta of [0,.35,1])for(const channels of [false,true]){
    const state=matrices(u,v,eta,channels)
    const sector=matrices(u,v,eta,channels,true)
    const f=filterPowers(a,eta,channels)
    for(const M of [state.raw,state.filtered,state.pair,sector.filtered])checkMatrix(M)
    close(sq(state.filtered),sq(sector.filtered))
    close(sq(state.filtered),f.purity[0])
    close(sq(state.pair),f.pairPurity[0])
    close(projected(state.filtered,Math.PI),f.selected[0])
    close(projected(state.filtered,2*Math.PI/3),f.faceA[0])
    close(projected(state.filtered,-2*Math.PI/3),f.faceB[0])
    if(eta===0&&!channels)for(const k of [1,2,3,6])close(Math.hypot(...sector.filtered[k]),0)
    if(eta===0&&channels)close(f.faceA[0],1/3)
  }
}
const flip={a:-.5,rho:.5,gamma:phi/2,x0:1,m0:0}
const x=modeSeries(flip)
close(x.x[2],phi**2/4);close(x.m[2],0)
close(spectrum(flip).radius,phi/2)
close(spectrum({...flip,gamma:closures(flip).edge}).D,0)
assert.equal(spectrum({a:1,rho:.6,gamma:0}).stability,'Unit boundary')
const repeated=modeSeries({...flip,a:.75,rho:.75,gamma:0})
close(repeated.m[8],8*.25*.75**7)
let n=0
for(let i=0;i<=19;i++)for(let k=-30;k<=30;k++){
  const p={a:k/20,rho:i/20,gamma:0},s=closures(p)
  close(s.rows[1].D,0)
  assert.equal(s.rows[2].radius<1,p.a>s.lo&&p.a<s.hi)
  close(s.rows[2].kappa,phi)
  assert(s.rows[2].D>0);n++
}
const golden=dualSeries({lambda:-1,b:1,d:phi})
close(golden.norm[180],Math.exp(-2*Math.PI*phi))
for(const b of [0,.25,1,2])for(const d of [0,.16,1,phi])for(const lambda of [-1,0,1]){
  const s=dualSeries({lambda,b,d})
  for(let j=0;j<181;j++){
    close(Math.hypot(s.x[j],s.m[j])/s.norm[j],1)
    if(j>0)assert(s.score[j]>=s.score[j-1])
    if(!b)assert.equal(s.golden[j],null)
    if(!d)close(s.norm[j],1)
  }
}
console.log('All optical, matrix, modal and dual-time controls passed, including '+n+' stability comparisons.')
const port=process.argv[2]
if(port){
  assert(/^\d+$/.test(port))
  const base='http://127.0.0.1:'+port
  const {token}=await (await fetch(base+'/api/init')).json()
  for(const [seed,worst] of [[24,.0005097784970876651],[62,.0002208542788461887],[308,.0006636035290213949]]){
    const body=JSON.stringify({source:'archive',trace:true,seed,eps:seed===308?.0005:.0002,g:seed===308?.667:.6668})
    const resp=await fetch(base+'/api/sims',{method:'POST',body,headers:{'X-Lab':token,'Content-Type':'application/json'}})
    assert(resp.ok)
    const {omega,series:s}=await resp.json()
    const a=observe(omega)
    assert.equal(omega.length,2000)
    for(let i=0;i<omega.length;i++){
      for(const [k,field] of [['A','A1'],['B','B1'],['power','A15'],['center','center'],['p1','I1']])close(a[k][i],s[field][i])
      close(projected(matrices(omega[i],omega[i+1],0).filtered,Math.PI),a.sector[i])
    }
    close(Math.max(...a.sectorError.slice(0,-1).map(Math.abs)),worst)
    console.log('Seed',seed,'all samples and pair errors agree.')
  }
}
