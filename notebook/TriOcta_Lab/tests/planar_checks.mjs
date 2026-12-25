import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {prepare,calculate,saturation,amplitude,fields,couplings} from '../web/planar-math.js'
const root=new URL('../../041_Dual_Planar_Instability/',import.meta.url)
function table(file){
 const [header,...rows]=readFileSync(new URL(file+'.csv',root),'utf8').trim().split(/\r?\n/)
 return rows.map(row=>Object.fromEntries(row.split(',').map((v,i)=>[header.split(',')[i],v===''?null:Number.isFinite(+v)?+v:v])))
}
const near=(x,y,eps=1e-10)=>assert.ok(Number.isFinite(x)&&Math.abs(x-y)<=eps*Math.max(1,Math.abs(y)),x+' != '+y)
const pack=JSON.parse(readFileSync(new URL('../data/dual_planes.json',import.meta.url)))
const archive=prepare(pack)
const records=table('analysis/summary_per_run')
for(const row of records){
 const h=archive.cell(Math.round(row.theta*180/Math.PI),row.alpha).runs[row.seed-1]
 for(const k of pack.columns.slice(3))assert.equal(h[k],row[k])
}
for(const row of table('cells')){
 const c=archive.cell(row.deg,row.alpha)
 assert.deepEqual(c.counts,[row.stable,row.amplified,row.runaway])
 assert.equal(c.invalid,100-row.positive_E100)
 near(c.logEtr100[1],row.raw_log_med);near(c.logE[1],row.clean_log_med)
 near(c.Q50[1],row.Q50_med);near(c.Q100[1],row.Q100_med);near(c.late[1],row.late_med)
}
for(const row of table('thresholds')){
 const r=calculate(archive,{view:'planes',deg:row.deg,alpha:.2,event:row.event}).curves.find(c=>c.deg===row.deg)
 for(const [key,expected] of [['lo','bracket_low'],['hi','bracket_high'],['mid','alpha50'],['q10','alpha10'],['q90','alpha90']]){
   if(row[expected]==null)assert.equal(r[key],null)
   else near(r[key],row[expected])
 }
}
const base={view:'matching',deg:45,alpha:.2,compare:'time',signal:'SpecPeak_tr',precision:0,shuffle:41,splits:5}
const match=(p={})=>calculate(archive,{...base,...p})
for(const r of table('time_pairs')){
 const p={alpha:r.alpha,signal:r.field},m=match(p)
 assert.equal(m.pair.same,r.rank_matches);near(m.pair.rho,r.spearman);near(m.pair.scale,r.median_ratio)
 near(m.cal.hits,r.calibrated80)
 for(const precision of [3,4])near(match({...p,precision}).cal.hits,r['sig'+precision+'_80'])
}
const m=match({splits:1000}),row=m.rows[23]
assert.deepEqual(row.slice(1,5),[23,23,6,87])
near(row[8],120.992664422579)
near(m.pair.scale,7.8602928931718825,1e-14)
assert.equal(m.pair.common,99)
assert.deepEqual(m.rows.filter(r=>r[m.columns.indexOf('within_1e_12')]===0).map(r=>r[0]),[5])
assert.deepEqual(m.rows.filter(r=>r[1]!==r[2]).map(r=>r[0]),[5,52,78])
near(m.rows[4][5],7.64627500474534,1e-14)
assert.equal(m.rows[4][26],6);assert.equal(m.rows[4][27],100)
assert.equal(m.rows.filter(row=>row[27]===100).length,1)
assert.equal(m.rows[23][27],97)
assert.ok(m.cal.mean>79&&m.cal.mean<80&&m.cal.shuffled<1.2)
console.log('1000 splits',m.cal.mean,m.cal.shuffled)
for(const r of table('coupling_pairs')){
 const p=match({deg:r.deg,compare:'coupling',other:r.alpha_low,alpha:r.alpha_high,signal:r.field.replace('_100','')})
 assert.equal(p.pair.same,r.rank_matches);near(p.pair.rho,r.spearman)
}
for(const deg of [0,45,90])for(const alpha of couplings)for(const signal of Object.keys(fields)){
 const m=match({deg,alpha,signal})
 assert.ok(!m.rows.flat().some(v=>typeof v==='number'&&!Number.isFinite(v)))
}
assert.equal(match({deg:90,signal:'E_tr'}).pair.same,null)
assert.equal(match({deg:0,alpha:.23,signal:'E_tr'}).pair.ids.length,99)
assert.equal(match({deg:0,alpha:.23,signal:'E_tr'}).rows[25][13],'invalid')
for(const l of [-1,-1e-12,0,1e-12,1]){
 near(amplitude(0,.1,l,.02),.1)
 near(amplitude(5,amplitude(5,.1,l,.02),l,.02),amplitude(10,.1,l,.02))
 near(amplitude(10,0,l,.02),0)
}
near(amplitude(10,1,0,.1),1/Math.sqrt(3))
const p={alpha:.2,law:'cos',deg:45,loss:.1,gamma:.01,initial:.1,bound:1,horizon:100}
const s=saturation(p)
near(amplitude(s.crossing,p.initial,s.lambda,p.gamma),p.bound)
assert.ok(s.rows.every(r=>r[2]<=s.limit))
assert.equal(saturation({...p,deg:90}).hit,-1)
assert.equal(saturation({...p,initial:2}).crossing,0)
assert.equal(saturation({...p,law:'custom',gain:1,alpha:.5,loss:0,gamma:.5,horizon:200}).hit,-1)
console.log('2400 rows, 24 cells, thresholds, 40 time comparisons, 84 coupling pairs and scalar checks passed')
