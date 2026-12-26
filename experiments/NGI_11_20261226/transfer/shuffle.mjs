// Grader-only sensitivity test. Cross the final invitations, including their
// probe coins, within disjoint pairs. This preserves exact buyer counts and
// the observed offers. B decisions do not use calibration from another world.
import {gunzipSync} from 'node:zlib'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const rows=gunzipSync(readFileSync('histories.csv.gz')).toString().trim().split('\n')
const [keys,...data]=rows,cols=keys.split(',')
const cases=new Map(),moments=new Map(),last={}
for(const line of data){
 const v=line.split(','),field=k=>v[cols.indexOf(k)],get=k=>+field(k)
 const name=field('scenario'),acc=get('Aq'),h=get('h'),angle=get('afterDeg')*Math.PI/180
 const err=field('errors'),pay=+field('paid')[0]
 const ask=+(Math.abs(Math.sin(angle))>=.5-1e-12||get('probe')<.125)
 assert.equal(pay,ask)
 const pick={buy:+err[3],skip:+err[4],own:+err[0],pay}
 assert.equal(pick.own,pick.pay?pick.buy:pick.skip)
 const k=name+','+acc
 const m=moments.get(k)??{histories:0,paid:0,H:0,Z:0,angleEnabled:0}
 m.histories++;m.paid+=get('Apaid');m.H+=get('H');m.Z+=get('Z')
 m.angleEnabled+=+(Math.abs(Math.sin(angle))>=.5-1e-12)
 moments.set(k,m)
 if(h%2===0){last[name]=pick;continue}
 const a=last[name],b=pick
 const own=a.own+b.own,shuffled=(b.pay?a.buy:a.skip)+(a.pay?b.buy:b.skip)
 const r=cases.get(name)??{pairs:0,purchases:0,ownErrors:0,shuffledErrors:0,discordant:0,S2:0}
 r.pairs++;r.purchases+=a.pay+b.pay;r.ownErrors+=own;r.shuffledErrors+=shuffled
 r.discordant+=+(a.pay!==b.pay);r.S2+=(own-shuffled)**2
 cases.set(name,r)
}
const output=['case,pairs,purchases,ownErrors,shuffledErrors,discordant,meanPerB,sePerB']
for(const [k,m] of cases){
 const d=m.ownErrors-m.shuffledErrors,n=m.pairs
 assert.equal(n,8192)
 const se=Math.sqrt((m.S2-d*d/n)/(n*(n-1)))/2
 output.push([k,n,m.purchases,m.ownErrors,m.shuffledErrors,m.discordant,d/(2*n),se].join(','))
}
const angles=['case,Aq,histories,Achecks,sumH,sumZ,enabled,enabledFraction,rawQuality']
for(const [k,m] of moments){
 angles.push([k,m.histories,m.paid,m.H,m.Z,m.angleEnabled,m.angleEnabled/m.histories,m.Z?(1+m.H/m.Z)/2:'none'].join(','))
}
for(const [file,content] of [['shuffle.csv',output],['moments.csv',angles]]){
 const text=content.join('\n')+'\n'
 if(process.env.TRANSFER11_VERIFY)assert.equal(readFileSync(file,'utf8'),text)
 else writeFileSync(file,text)
}
console.log('Checked',data.length,'final B opportunities and',cases.size,'paired shuffles')
