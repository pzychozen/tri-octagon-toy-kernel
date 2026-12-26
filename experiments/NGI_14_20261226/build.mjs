// Offline edition. Use the very same original 042 step, plus the tested local write/read code.
import {readFileSync} from 'node:fs'
import {emit,prep,hold} from './cells.mjs'
import assert from 'node:assert/strict'
const src=name=>readFileSync(new URL(name,import.meta.url),'utf8').replaceAll('\r','')
const root='../../notebook/TriOcta_Lab/web/'
const p=src(root+'portal-math.js').split('function receive(')[0].replaceAll('export ','')
const gate=src(root+'portal-gate-math.js').match(/function free\(s,mode,[^}]+\}/)[0]
const c=src('cells.mjs'),logic=(c.slice(c.indexOf('export const trits'),c.indexOf('export function emit'))+
 c.slice(c.indexOf('export const axes'),c.indexOf('export function prep'))).replaceAll('export ','')
const seed=prep(12961485)
hold(seed,17)
const code='const P=(()=>{\n'+p+'\nreturn {target,step,copy,transform,angle,J}})();\nconst target=P.target;\n'+gate+'\n'+logic
const template=src('nine.tpl')
const result=template.replace('/*ENGINE*/',()=>code).replace('/*SEED*/',JSON.stringify(seed)).replace('/*SCORES*/',src('scores.json').trim())
assert(result.includes('function step(')&&result.includes('function read(f,mode)'))
emit('Nine.html',result)
console.log('Nine.html',result.length)
