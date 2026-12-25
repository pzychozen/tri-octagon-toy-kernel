"""Check the browser module against complex arithmetic and the supplied logs."""
import cmath
import csv
import io
import json
import math
import subprocess
import zipfile
from pathlib import Path

lab = Path(__file__).resolve().parents[1]
archive = lab.parent/'034_Three_Way_Dual_Scan'/'log_runs.zip'
js = """
import {lockPoint,lockSweep,modeSeries} from './web/flow-math.js'
import assert from 'node:assert/strict'
const data={points:[],sweeps:{}}
for(const A of [1.05,1.5,Math.PI,4,8]){
  for(let j=-110;j<=110;j++){
    data.points.push([lockPoint(A,j/10,1),lockPoint(A,j/10,-1)])
  }
}
for(const sign of [1,-1]){
  const {series:s}=lockSweep(Math.PI,Math.E,sign,'fixed')
  assert(s.change_deg.every(x=>Math.abs(x)<1e-12))
  assert(s.S_plus[0]!==s.S_plus[100]&&s.S_minus_outer[0]!==s.S_minus_outer[100])
  const c=lockSweep(Math.PI,Math.PI+1-.05,sign,'b').series
  assert.deepEqual(c.region.slice(49,52),['unit','excluded',sign>0?'real':'imaginary'])
  assert.equal(c.mode_a[50],null)
  assert(c.outer_drift[49]===0 && c.outer_drift[51]>0 && c.estimate_deg[51]===null)
  const p=lockPoint(Math.PI,Math.E,sign)
  const {x,m}=modeSeries({a:p.a,rho:0,gamma:-1,x0:1,m0:0})
  x.forEach((X,i)=>assert(Math.abs(X*X+m[i]*m[i]-p.a*X*m[i]-1)<1e-13))
}
for(const path of ['b','anti']){
  data.sweeps[path]=lockSweep(Math.PI,Math.E,1,path).series
  assert(!lockSweep(Math.PI,Math.E,-1,path).hasArchive)
  assert(!lockSweep(Math.PI,Math.E+.001,1,path).hasArchive)
}
assert.throws(()=>lockPoint(1,1))
assert.throws(()=>lockPoint(Math.PI,NaN))
assert.throws(()=>lockSweep(2,1,1,'invalid'))
assert.equal(lockPoint(3,4).plus,null)
assert.equal(lockPoint(3,-4).plus,1)
console.log(JSON.stringify(data))
"""
data = json.loads(subprocess.check_output(['node', '--input-type=module', '-e', js], cwd=lab))
normal = singular = 0
angle_err = modal_err = log_err = 0
for pair in data['points']:
    for sign, p in zip((1,-1), pair):
        A, B = p['A'], sign*p['B']
        if abs(B) == A + 1:
            assert not p['roots'] and not p['modal'] and p['estimate'] is None
            singular += 1
            continue
        normal += 1
        assert len(p['roots']) == 4 and abs(p['outer']*p['inner']-1) < 1e-14
        for i,point in enumerate(p['roots']+[[1,0]]):
            x = complex(*point)
            N, D = A*x**4-B*x**2+1, x**4-B*x**2+A
            slope = abs(((4*A*x**3-2*B*x)*D-N*(4*x**3-2*B*x))/D**2)
            if i==4:
                assert abs(N/D-1)<1e-12 and abs(slope/p['plus']-1)<2e-10
                continue
            assert abs(N/D+1) < 1e-10
            if i<2:
                assert abs(slope/p['minus']-1)<2e-10
            assert abs(x*x-complex(*p['squares'][i//2]))<1e-12
            modal_err=max(modal_err,min(abs(x*x-complex(*z)) for z in p['modal']['roots']))
            assert min(abs(x*1j-complex(*t)) for t in pair[(1+sign)//2]['roots'])<1e-12
        if abs(B)<A+1:
            assert p['inner']==p['outer']==1 and p['modal']['stability']=='Unit boundary'
            angle_err=max(angle_err,abs(cmath.phase(complex(*p['roots'][0]))-p['estimate']))
        else:
            assert p['inner']<1<p['outer'] and p['estimate'] is None
            assert p['modal']['stability']=='Growing'
assert angle_err<1e-12 and modal_err<1e-12
print(normal,'regular and',singular,'excluded. Max angular and modal errors',angle_err,modal_err)

# Read the original controls without importing or executing the historical scan.
seen=set()
with zipfile.ZipFile(archive) as z:
    for name in z.namelist():
        if not name.endswith('_det_per_rep.csv'):
            continue
        path='b' if 'exp1_' in name else 'anti'
        s=data['sweeps'][path]
        assert sum(v is not None for v in s['logged_theta_deg'])==3
        with z.open(name) as f:
            for row in csv.DictReader(io.TextIOWrapper(f,newline='')):
                k=int(row['delta_exp'])
                if k>3 or row['side']!='pos':
                    continue
                j=10**(3-k)
                seen.add((path,k,row['lock']))
                assert s['logged_lnS_'+row['lock']][j]==float(row['logS_control_str'])
                if row['lock']=='minus':
                    x=complex(row['x_control'])
                    assert abs(x-complex(s['x1_re'][j],s['x1_im'][j]))<1e-15
                    log_err=max(log_err,abs(math.radians(s['logged_theta_deg'][j])-cmath.phase(x)))
assert len(seen)==12 and log_err<1e-15
print('Six original slope pairs matched. Maximum logged angle error (rad)', log_err)
