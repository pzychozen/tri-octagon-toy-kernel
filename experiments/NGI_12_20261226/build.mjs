import {mesh,read,emit} from './common.mjs'
const data=file=>read(file+'.csv').trim().split('\n').slice(1).map(s=>s.split(','))
const resize=data('resize').filter(a=>a[0]==='both').map(a=>a.slice(2,4).map(Number))
const nearest=data('learning').filter(a=>['learn','switchLearn'].includes(a[0])).map(a=>a.slice(4,6).map(Number))
const dataset={resize,nearest,shell:mesh.shell,faces:mesh.faces,N:mesh.N}
emit('ThirtySeven.html',read('clock.tpl').replace('/*CORE*/',()=>['geometry','timing'].map(f=>read(f+'.mjs').replace('export function','function')).join('\n')).replace('/*REPLAY*/',()=>JSON.stringify(dataset)))
