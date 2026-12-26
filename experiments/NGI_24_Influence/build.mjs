import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8').replaceAll('\r','').trimEnd()
const csv=f=>{
 const [keys,...rows]=read(f).split('\n').map(l=>l.split(','))
 return rows.map(r=>Object.fromEntries(keys.map((k,i)=>[k,isNaN(+r[i])?r[i]:+r[i]])))
}
const names={'proofLock.reset':'Verified return · reset','proofLock.keep':'Verified return · retained','contactLock.keep':'Contact · retained','contactRetry.keep':'Contact · retry after two misses','quiet.reset':'Shift on silence'}
const memory=csv('persistence/summary.csv').filter(x=>x.base===55100&&names[x.method+'.'+x.variant]).map(x=>({change:x.change,effects:x.effects,name:names[x.method+'.'+x.variant]}))
const hist=csv('agency/extra_pulse_example.csv')
const match=[65126,65138].map(seed=>{
 const score=stage=>hist.filter(x=>x.upper===seed&&x.stage===stage&&x.scored)
 return {seed,sign:score('past').filter(x=>x.confirmedReturn>=0).length,hold:score('hold').filter(x=>x.gradeEffect).length,pulse:score('pulse').filter(x=>x.gradeEffect).length}
})
assert.deepEqual(match.map(x=>[x.sign,x.hold,x.pulse]),[[0,0,12],[1,12,8]])
const invest=csv('invest.csv').filter(x=>x.lag==='newDelay')
const data={trials:JSON.parse(read('examples.json')),paths:JSON.parse(read('paths.json')),witness:JSON.parse(read('pilot/witness.json')),match,memory,invest}
const s=read('viewer.html').replace('__DATA__',JSON.stringify(data))
if(process.argv.includes('--write'))writeFileSync(new URL('Influence.html',import.meta.url),s+'\n')
else assert(read('Influence.html')===s)
console.log('Built from five skip trials, three paired traces, the pin witness and matched choices')
