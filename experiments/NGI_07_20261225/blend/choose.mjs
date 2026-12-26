import {designs} from '../../NGI_06_20261225/study.mjs'
import {summarize} from './angles.mjs'
import {writeFileSync} from 'node:fs'
const bank=designs(false)
const fit=Array.from({length:8},(_,i)=>summarize(bank,(i+1)/8))
const goal=fit.at(-1).guard9
const chosen=fit.find(x=>x.slope<=8&&x.guard9>=goal&&x.free===512).f
writeFileSync('frozen.json',JSON.stringify({chosen,goal,fit},null,2)+'\n')
console.table(fit.map(({f,slope,weakestDeg,shiftDeg,free,freeWorst,cap9,guard9})=>({f,slope,weakestDeg,shiftDeg,free,freeWorst,cap9,guard9})))
console.log(chosen)
