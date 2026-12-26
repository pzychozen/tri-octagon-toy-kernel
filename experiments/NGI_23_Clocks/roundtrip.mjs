// Can the lower end certify one causal route through a matched upper pin?
// This observer reassigns both banks of three 15-bit hands to one 30-tick queue.
import {read,simulate,readZ,defaults,dist,az} from '../NGI_18_Encounter/observer.mjs'
import {measure} from './independent/drift.mjs'
import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const mod=x=>(x+3)%3
const file=f=>new URL(f,import.meta.url)
const seedTable=new Map(readFileSync(file('independent/acquisition_pairs.csv'),'utf8').trim().split(/\r?\n/).slice(1).map(s=>{const a=s.split(',');return [a.slice(0,4).join(','),a]}))
const modes=[['fixed',0],['lowerRepeat',12],['bothOnce',12],['bothBlind',12],['bothBlind',24],['bothBlind',48]]
const records=[],totals={}
function detect(){
 const ring=[0,0,0]
 return (t,sensor,outPin)=>{
   const old=ring.findIndex(x=>x&(1<<29))
   for(let i=0;i<3;i++)ring[i]=((ring[i]<<1)&0x3fffffff)|+(outPin===i)
   if(!sensor||old<0)return [false,false]
   const m=measure(sensor)
   const cert=slip=>{
     const allowed=m.allow[(t-15+slip)%12]
     return (allowed===3&&old===mod(m.d-1))||(allowed===12&&old===mod(m.d+1))
   }
   return [cert(0),cert(1)]
 }
}
function run(seed,start,mode,w,lower,upper,mask){
 const row={start,mode,w,seed,lower:0,upper:0,reached:0,both:0,twoLegs:0,upperFlips:0,certified:0,wrong:0,pairsWithFlip:0,pairsCertified:0,slipTrue:0,slipWrong:0}
 const sent=[[],[]],p=[1,1],offset=[0,start],det=detect(),truth=[]
 for(let t=0;t<5000;t++)for(const i of [0,1]){
   if(w&&t&&t%w===0&&((mode==='lowerRepeat'&&!i&&!row.lower)||(mode==='bothBlind')||(mode==='bothOnce'&&t===w)))offset[i]^=1
   const B=i?upper:lower,z=readZ(B.series,t,defaults)
   const launch=z.valid&&z.side===2*i-1&&!!(mask[(t+offset[i])%12]&(1<<i))
   const arrival=sent[1-i][t-15]
   const contact=!!(launch&&arrival&&dist(z.angle,az(arrival.k))<=82+1e-9)
   const flip=contact&&z.j===arrival.k
   if(flip)p[i]*=-1
   if(launch)sent[i][t]={k:mod(z.j-p[i]),packet:B.omega[t]}
   if(i){
     truth[t]={contact,flip}
     row.upper+=+contact
     continue
   }
   const [cert,slip]=det(t,contact?{bearing:z.angle,change:flip,packet:arrival.packet}:null,sent[0][t]?.k)
   if(!contact)continue
   row.lower++
   // Only the grader opens the upper event record.
   const last=truth[t-15]
   row.twoLegs+=+last.contact
   row.upperFlips+=+last.flip
   if(cert)row[last.flip?'certified':'wrong']++
   if(slip)row[last.flip?'slipTrue':'slipWrong']++
 }
 const ref=seedTable.get([start,mode,w,seed].join(','))
 assert.equal(row.lower,+ref[7]);assert.equal(row.upper,+ref[8])
 assert.equal(row.wrong,0)
 row.reached=+!!row.lower;row.both=+(row.lower>0&&row.upper>0)
 row.pairsWithFlip=+!!row.upperFlips;row.pairsCertified=+!!row.certified
 return row
}
for(let seed=35100;seed<35228;seed++){
 const L=read(process.argv[2],seed),U=read(process.argv[2],seed+10000)
 const mask=simulate(L.series,{origin:30},12).frames.map(f=>f.g.mask)
 for(const start of [0,1])for(const [mode,w] of modes){
   const r=run(seed,start,mode,w,L,U,mask)
   records.push(r)
   const z=totals[[start,mode,w]]??={start,mode,w}
   for(const key of Object.keys(r).slice(4))z[key]=(z[key]||0)+r[key]
 }
}
for(const [name,data] of [['routes.csv',Object.values(totals)],['route-seeds.csv',records]]){
 const text=[Object.keys(data[0]),...data.map(Object.values)].map(r=>r.join(',')).join('\n')+'\n'
 if(process.argv.includes('--write'))writeFileSync(file(name),text)
 else assert(readFileSync(file(name),'utf8').replaceAll('\r','')===text)
}
console.log('Graded',records.length,'paired preparations across policies')
