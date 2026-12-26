// Necessary conditions for four simultaneous analog targets. Integer interval
// bounds enclose the binary64 input coordinates and measured endpoint gains.
// No search or interpolation over shape parameters.
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8')
const {bank}=JSON.parse(read('../../NGI_05_20261225/continuous/results/design.json'))
const measured=read('./measured.csv').trim().split(/\r?\n/).slice(1).map(l=>l.split(',').map(Number))
const requests=read('./frontier.csv').trim().split(/\r?\n/).slice(1).map(l=>l.split(',')).filter(r=>r[0]==='plain')
const yes=new Set(requests.filter(r=>r[7]==='1').map(r=>r.slice(1,4).join('/')))
assert.equal(yes.size,512)
assert.equal(measured.length,512)
assert.equal(new Set(measured.map(r=>r.slice(0,2).join('/'))).size,512)

import {pad,sub,mul,wedge,fixed,unitImage} from './intervals.mjs'
const edges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
const determinants=P=>edges.map(([i,j])=>wedge(P[i],P[j]))
const sign=([l,h])=>l>0n?1:h<0n?-1:0
const pairProducts=D=>[mul(D[1],D[4]),mul(D[2],D[3])]
function test(V,goal,rad) {
  const U=goal.map(g=>unitImage(g,rad))
  const [A,B]=pairProducts(V)
  let orientation=0,invariant=0,unresolved=0
  for(let m=0;m<16;m++) {
    const W=determinants(U.map((options,i)=>options[m>>i&1]))
    // Without loss of generality use det T > 0. Reflecting the output across
    // the readout axis preserves all four cosines and flips orientation.
    if(W.some((w,i)=>sign(V[i])>0?w[1]<=0n:w[0]>=0n)){orientation++;continue}
    const [a,b]=pairProducts(W)
    if(sign(sub(mul(A,b),mul(B,a)))) invariant++
    else unresolved++
  }
  assert.equal(orientation+invariant+unresolved,16)
  return {orientation,invariant,unresolved}
}
const totals=[]
const log=['gain_tolerance,group,code,edit,sign_feasible,orientation_eliminated,cross_ratio_eliminated,unresolved']
for(const D of [1_000_000_000n,100_000n]) {
  const rad=pad(D),axisRadius=pad(100_000_000_000_000n)
  const result={gainTolerance:1/Number(D),axisTolerance:1e-14,preservedControls:0,reversedControls:0,
    requests:0,excluded:0,signFeasibleExcluded:0,orientation:0,invariant:0,unresolved:0}
  for(const [i,code,...observed] of measured) {
    const V=determinants(bank[i].axes.map(v=>v.map(x=>fixed(x,axisRadius))))
    assert(V.every(w=>sign(w)!==0))
    for(const [j,x] of observed.entries())assert.equal(Math.sign(x),code>>j&1?-1:1)
    if(test(V,observed,rad).unresolved)result.preservedControls++
    if(test(V,observed.map(x=>-x),rad).unresolved)result.reversedControls++
    for(const [j,edit] of ['X','Y'].entries()) {
      const goal=observed.map((x,k)=>j===k?-x:x)
      const {orientation,invariant,unresolved}=test(V,goal,rad)
      const signOK=yes.has([i,code,edit].join('/'))
      result.requests++
      result.orientation+=orientation
      result.invariant+=invariant
      result.unresolved+=unresolved
      if(!unresolved){result.excluded++;result.signFeasibleExcluded+=+signOK}
      log.push([result.gainTolerance,i,code,edit,+signOK,orientation,invariant,unresolved].join(','))
    }
  }
  assert.equal(result.preservedControls,512)
  assert.equal(result.reversedControls,512)
  assert.equal(result.unresolved,0)
  totals.push(result)
}
writeFileSync(new URL('./cross-ratio.csv',import.meta.url),log.join('\n')+'\n')
writeFileSync(new URL('./cross-ratio.json',import.meta.url),JSON.stringify(totals,null,2)+'\n')
console.log(JSON.stringify(totals,null,2))
