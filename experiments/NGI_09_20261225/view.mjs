import {readFileSync,writeFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const read=x=>readFileSync(x,'utf8')
const turns=JSON.parse(read('six/demo.json')).rows
const traces=JSON.parse(read('evidence/examples.json'))
assert.equal(turns.length,192)
assert.equal(traces.length,128)
const html=read('instrument.html').replace('/*NUMBERS*/null',JSON.stringify({turns,traces}))
new Function(html.split('<script>')[1].split('</script>')[0])
writeFileSync('Six_openings.html',html)
console.log('128 histories, 32768 decisions, 192 one-turn cases.')
