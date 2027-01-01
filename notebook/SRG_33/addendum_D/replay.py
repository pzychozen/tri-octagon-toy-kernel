"""Check all public CPU computations in scratch space. No weights or GPU required."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import shutil
import sys
import json
import csv
from math import log,pi,isclose

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--full',action='store_true',help='regenerate the directed integers and both matrix families')
parser.add_argument('--basic',action='store_true',help='standard library only')
args=parser.parse_args()
if not __debug__ or (args.full and args.basic):
    raise SystemExit('Enable assertions and choose at most one option')
base=Path(__file__).resolve().parent

def run(name,*argv,folder=base):
    print('Checking',name,*argv,flush=True)
    return subprocess.check_output([sys.executable,'-B',name,*argv],cwd=folder,encoding='utf8')

def compare(actual,saved):
    if actual.strip()!=saved.read_text('utf8').strip():
        raise ValueError('Output differs from '+saved.name+'. Inspect platform versions and ball widths.')

print(run('finite_window.py').strip())
print(run('six_readings.py','enclosures.json').strip())
lean=base.parents[2]/'lean/TriOctagon/SRGDMoving.lean'
if lean.is_file():
    print(run('check_enclosed.py','enclosures.json',str(lean)).splitlines()[-1])
else:
    print('Lean sources absent. Cross-file interval check skipped.')
with (base/'gpu.csv').open(encoding='utf8') as f:
    rows=list(csv.DictReader(f))
assert len(rows)==201
for k,row in enumerate(rows):
    x,o,t,a,s=map(float,row.values())
    assert x==20000+250*k and o>t>0
    assert isclose(a,log(x/(2*pi))/2+7/(4*x)+1/(48*x*x),abs_tol=1e-11,rel_tol=0)
    v=((2*x-3)/(2*x+3))**60000
    assert isclose(s,o*(1-v)**2-a*(1+v)**2,abs_tol=1e-11,rel_tol=0)
print('201 saved grid rows and window scores checked. No device run.')
if not args.basic:
    compare(run('atom_test.py'),base/'atom_test.txt')
    compare(run('independent.py'),base/'interval.log')
if args.full:
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        for item in ['enclosures.json','independent.py','certify.py','infinite.py']:
            shutil.copyfile(base/item,root/item)
        compare(run('independent.py','--recompute',folder=root),base/'interval.log')
        compare(run('infinite.py',folder=root),base/'replay.log')
        for name in ('independent.json','errors.json'):
            assert json.loads((root/name).read_bytes())==json.loads((base/name).read_bytes())
        print('Verified 133 independent enclosures and every reported model error.')
print('Selected checks passed. Reader traces, the Lean build and analytic inputs are separate.')
