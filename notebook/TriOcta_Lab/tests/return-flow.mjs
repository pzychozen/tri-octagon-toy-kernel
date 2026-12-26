// Replay read-only seed 24 and compare the archived control table. Node 24.
import assert from 'node:assert/strict'
import {readFileSync,writeFileSync} from 'node:fs'
import {simulate,ledger,path,gaps,R,r,readZ,defaults} from '../web/return-flow.js'
const url=name=>new URL(name,import.meta.url)
const json=name=>JSON.parse(readFileSync(url(name)))
const {series}=json('../runs/20261224-221506-46baac/result.json')
const {shell}=json('../../043_Monster_Cube/geometry.json')
const near=(a,b)=>assert(Math.abs(a-b)<1e-11,a+' vs '+b)
const centroid=(s,j)=>[0,1,2].map(k=>gaps[s>0?0:1][j].reduce((sum,i)=>sum+shell[i][k]/3,0))
for(const side of [-1,1])for(let j=0;j<3;j++)for(let spin=-6;spin<=6;spin++){
 const o={side,j,spin},dest=(j+spin+6)%3
 for(const [u,pt] of [[0,centroid(side,j)],[1,centroid(-side,dest)]])
    path(o,u).forEach((v,k)=>near(v,pt[k]))
 for(let i=10;i<=90;i++){
    const [x,y,z]=path(o,i/100)
    near(Math.hypot(Math.hypot(x,y)-R,z),r)
 }
}
assert.throws(()=>simulate(series,{delay:0}))
assert(!readZ({},0,defaults).valid)
assert.equal(simulate({t:[0,1]}).last.sent,0)
const rows=['condition,ticks,sent,in_flight,blocked,accepted,rejected,unreadable,same_gap,other_gap,flips,first_flip']
function run(name,opts={}){
 const s=simulate(series,opts),{frames,last:f,p}=s
 assert.equal(s.n,5000)
 assert.equal(ledger(s).trim().split('\n').length,s.n+1)
 let u=1,l=1
 for(const v of frames){
   assert.equal(v.due,frames[v.t-p.delay]?.out??null)
   assert.equal(v.sent,v.flying+v.blocked+v.received+v.rejected+v.unknown)
   assert.equal(v.arrived,v.sent-v.flying)
   assert.equal(v.flip,v.meeting&&p.flip!=='off')
   if(v.meeting){
      assert.equal(v.out.side,-v.due.side)
      assert.equal(v.out.j,v.due.dest)
      assert(v.inReach)
   }
   if(v.flip){
      if(v.out.side>0||p.flip==='both')u=-u
      if(v.out.side<0||p.flip==='both')l=-l
   }
   assert.equal(v.upper,u)
   assert.equal(v.lower,l)
   if(v.out){
     assert.equal(v.out.spin,p.mode==='direct'?0:p.spin*(v.out.side>0?u:l))
     assert.equal(v.out.dest,(v.out.j+v.out.spin+6)%3)
   }
   if(p.mode==='selected')assert(!(v.out&&v.inReach))
 }
 rows.push([name,s.n,f.sent,f.flying,f.blocked,f.received,f.rejected,f.unknown,f.meet,f.separate,f.flips,s.flips[0]].join(','))
 return s
}
for(const mode of ['direct','rotate','selected'])assert.equal(run(mode,{mode}).last.flips,0)
const main=run('exchange')
assert.equal(main.flips[0],19)
const first=main.frames[19]
assert.equal(first.lower,-1)
assert.equal(first.upper,1)
assert.equal(first.due.t,4)
assert.equal(first.verdict,'rejected')
assert.equal(run('shared',{shared:true}).last.sent,0)
assert.equal(run('start15',{origin:15}).last.sent,0)
assert.equal(run('under_threshold',{scale:.78}).last.sent,0)
assert.equal(run('no_flips',{flip:'off'}).last.flips,0)
run('both',{flip:'both'})
run('wider',{scale:.92})
run('wider_shared',{scale:.92,shared:true})
for(const z of ['Z_macro','Z_chiral'])run(z,{z})
for(const period of [12,36,60])for(const delay of [5,15,30])run('P'+period+'_D'+delay,{period,delay})
for(const spin of [-3,-2,0,1,2,3])run('spin'+spin,{spin})
for(const [name,opts] of [['cyclic',{payload:'shift'}],['empty',{payload:'silent'}],['parity',{reader:'parity'}],['absolute',{reader:'bearing'}]]){
 const trial=run(name,opts)
 assert.deepEqual(trial.flips,main.flips)
 assert.deepEqual(trial.paths.map(o=>o.t),main.paths.map(o=>o.t))
 if(name==='empty')assert.equal(trial.last.unknown,trial.last.arrived-trial.last.blocked)
}
const file=url('../../047_Torus_Return/flow.csv'),out=rows.join('\n')+'\n'
if(process.argv.includes('--write'))writeFileSync(file,out)
else assert.equal(readFileSync(file,'utf8').replaceAll('\r',''),out)
console.log('Passed six port centroids, 78 windings and',rows.length-1,'seed 24 replays of 5000 ticks.')
