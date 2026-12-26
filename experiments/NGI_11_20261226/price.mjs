// Joint law in units of 1/800. Latent draw is in the grader only.
import {sum,mean,se,save,csv,rng} from './common.mjs'
import assert from 'node:assert/strict'
const counts=[372,92,228,108]
const paid=(a,b,c,d)=>[18*a+10*c,2*b+10*d,18*b+10*c,2*a+10*d]
assert.deepEqual(paid(9,1,21,9),counts)
assert.deepEqual(paid(19,11,3,7),counts)
// each row is the UNIQUE-road mass within these common outcomes
const worlds=[[162,2,18,18],[342,22,198,38]]
const make=()=>({N:0,P:0,Yp:0,Ys:0,H:0,Z:0})
function see(s,d,paid,route,y){
 s.N++
 if(paid){s.P++;s.Yp+=y;s.H+=d*route;s.Z+=d*route*(2*y-1)}
 else s.Ys+=y
}
const value=s=>s.Yp/s.P-s.Ys/(s.N-s.P)-.1
const grade=()=>({errors:0,missed:0,helpfulSkip:0,late:0})
function visit(s,g,d,buy,r,y,unique){
 // Only the evaluator computes both potential outcomes.
 const y0=unique&&d!==r?1-y:y
 const route=buy?r:d,arrival=buy?y:y0
 see(s,d,buy,route,arrival)
 g.late+=1-arrival;g.errors+=unique&&!arrival
 if(!buy){g.missed+=y>y0;g.helpfulSkip+=y<y0}
}
const results=[]
for(let h=0;h<512;h++){
 const u=rng(6221090+4559*h)
 const s=[make(),make()],scores=[grade(),grade()],test=[make(),make()],tg=[grade(),grade()]
 const always=[make(),make()],ag=[grade(),grade()]
 const no=[make(),make()],ng=[grade(),grade()]
 const buyNew=[false,false]
 for(let t=0;t<4096;t++){
   if(t===2048)for(const j of [0,1])buyNew[j]=value(s[j])>0
   const d=u()<.5?1:-1,invited=u()>=.10
   const sample=u()*800,i=sample<372?0:sample<464?1:sample<692?2:3
   const r=i<2?d:-d,y=+(i%2===0),latent=u()
   for(let j=0;j<2;j++){
     const unique=latent*counts[i]<worlds[j][i]
     if(t<2048)visit(s[j],scores[j],d,invited,r,y,unique)
     else{
       visit(test[j],tg[j],d,buyNew[j],r,y,unique)
       visit(always[j],ag[j],d,true,r,y,unique)
       visit(no[j],ng[j],d,false,r,y,unique)
     }
   }
 }
 for(const k of ['H','Z','P','Yp'])assert.equal(s[0][k],s[1][k])
 for(const j of [0,1]){
   const a=s[j],g=scores[j]
   results.push({world:'AB'[j],h,...a,...g,net:value(a),choose:+buyNew[j],
     trainLoss:g.errors+.1*a.P,skipRegret:g.missed-g.helpfulSkip-.1*(a.N-a.P),
     evalChecks:test[j].P,evalErrors:tg[j].errors,evalLoss:tg[j].errors+.1*test[j].P,
     alwaysLoss:ag[j].errors+.1*always[j].P,neverLoss:ng[j].errors})
 }
}
csv('price_histories',results)
const stats=[]
for(const j of [0,1]){
 const v=results.filter(r=>r.world==='AB'[j]),total=k=>sum(v,r=>r[k])
 const q=.5*(1+total('H')/total('Z'))
 const a={world:'AB'[j],histories:v.length,paid:total('P'),withheld:total('N')-total('P'),q,
   paidArrival:total('Yp')/total('P'),skipArrival:total('Ys')/(total('N')-total('P')),net:mean(v,r=>r.net),
   se:se(v,r=>r.net),costOfTrainingChecks:.1*total('P'),trainErrors:total('errors'),missed:total('missed'),helpfulSkip:total('helpfulSkip'),
   withholdingVsAlways:total('skipRegret'),choseCheck:total('choose'),evalLoss:total('evalLoss'),always:total('alwaysLoss'),never:total('neverLoss')}
 stats.push(a)
}
save('price',stats)
console.log(stats)
