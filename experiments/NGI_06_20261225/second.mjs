// Independent offline feasibility check for reversing the other primary.
// Solve from the original rays, without the learner, to check both roots.
import {designs} from './study.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const dir=process.env.NGI_RESULTS||'results'
const {PI,cos,atan2,max,min,abs,sqrt}=Math
function check(bank,name){
  const [hdr,...rows]=readFileSync(dir+'/'+bank+'/'+name+'.csv','utf8').trim().split(/\r?\n/).map(r=>r.split(','))
  const at=(i,k)=>+rows[i][hdr.indexOf(k)]
  const costs=[]
  let eligible=0,firstMiss=null,firstSuccess=null
  for(const [i,{b,labels,group,code,j}] of designs(bank==='fresh').entries()){
    if(!at(i,'accepted'))continue
    eligible++
    const dirs=b.axes.map(([x,y],k)=>atan2(labels[k]*y,labels[k]*x)).sort((x,y)=>x-y)
    const gaps=dirs.map((x,k)=>(dirs[k+1]??dirs[0]+2*PI)-x)
    const gap=max(...gaps),theta=dirs[gaps.indexOf(gap)]+gap/2+PI
    assert(gap>PI)
    const a=-cos(theta),h=-cos(theta+2*PI/3),c=-.5
    // On (X,Y), the input normal's projections must be proportional to
    // (a*r,h). Each later signed ray must have a positive dot product.
    let lo=0,hi=Infinity
    for(const k of [2,3]){
      const [x,y]=b.axes[k],v=-2*y/sqrt(3),u=x+v/2
      const A=labels[k]*a*u,B=labels[k]*h*v
      if(A>0)lo=max(lo,-B/A)
      else if(A<0)hi=min(hi,-B/A)
      else if(B<=0)hi=0
    }
    assert.equal(+(lo<hi),at(i,'secondPossible'))
    if(lo>=hi){assert(!at(i,'secondAccept'));continue}
    const r=max(lo,min(1,hi))
    const roots=name==='twoAngles'?[c,2*a*h-c]:[c]
    const aspects=roots.filter(d=>abs(d)<1-1e-12).map(d=>{
      const w=(r+1/r-2*c*d)/sqrt((1-c*c)*(1-d*d))
      return (w+sqrt(max(0,w*w-4)))/2
    })
    const inf=min(...aspects)
    assert(abs(inf-9)>1e-8)
    const pass=inf<9||name==='changedTwice'
    assert.equal(+pass,at(i,'secondAccept'))
    costs.push(inf)
    const trace={group,code,j,lo,hi:hi===Infinity?'infinite':hi,roots,aspects,inf}
    if(pass)firstSuccess??=trace
    else firstMiss??=trace
  }
  return {bank,name,eligible,possible:costs.length,below9:costs.filter(c=>c<9).length,
    lowestInfimum:min(...costs),highestInfimum:max(...costs),firstMiss,firstSuccess}
}
const runs=['original','fresh'].flatMap(b=>['secondOther','twoAngles','changedTwice'].map(m=>check(b,m)))
writeFileSync('second.json',JSON.stringify(runs,null,2)+'\n')
console.table(runs.map(({firstMiss,firstSuccess,...x})=>x))
