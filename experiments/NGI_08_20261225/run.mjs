import {execFileSync} from 'node:child_process'
import {tests} from './bank.mjs'
const run=(file,names=[])=>execFileSync(process.execPath,[file+'.mjs'],{
  stdio:'inherit',windowsHide:true,env:{...process.env,NGI_RUN:names.join(',')}})
const names=Object.keys(tests)
run('grade',names.filter(n=>tests[n].dev))
run('fit')
run('grade',names.filter(n=>!tests[n].dev))
