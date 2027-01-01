"""Recheck standalone geometry in a temporary tree. Keep all originals intact."""
import csv, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path
BASE=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("Run without -O")
def check():
    names=set()
    for line in (BASE/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,n=line.split('  ',1)
        f=(BASE/n).resolve()
        if not f.is_relative_to(BASE) or n in names:raise ValueError(n)
        assert hashlib.sha256(f.read_bytes()).hexdigest()==h,n
        names.add(n)
    print(len(names),'geometry files verified',flush=True)
    return names

def main(tmp):
    for n in check():
        if n.startswith('lean/'):continue
        dst=tmp/n
        dst.parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(BASE/n,dst)
    def run(folder,file,*args):
        print(folder+'/'+file,flush=True)
        r=subprocess.run([sys.executable,'-B',file,*args],cwd=tmp/folder,env={**os.environ,'PYTHONUTF8':'1'},check=True,stdout=subprocess.PIPE)
        return r.stdout.decode('utf8').splitlines()
    run('309','replay.py')
    run('441','reopening.py')
    for f in ['enclose','controls','spectrum','corridor']:
        run('vesica-g',f+'.py',*(['--all'] if f=='enclose' else []))
    root=tmp/'exchange'
    def same(name):
        a=(BASE/'exchange'/name).read_text(encoding='utf8')
        b=(root/name).read_text(encoding='utf8')
        assert a==b,name
    run('exchange','native/certify.py')
    cross=run('exchange/source','cross/verify_cross.py')
    for a,b in zip(cross,(root/'arb/results.jsonl').read_text().splitlines(),strict=True):
        a,b=json.loads(a),json.loads(b)
        for key in ['period','chord','staged','host_nearest_swap','lab_nearest_swap']:
            assert a[key]==b[key],key
    run('exchange/source','cross/quarter.py')
    run('exchange/source','cross/diagonal.py')
    same('source/diagonals.csv')
    run('exchange/source','build.py')
    run('exchange','native/ruler.py')
    same('side_events.csv')
    run('exchange','native/kicks.py')
    run('exchange','arb/clock_paths.py')
    run('exchange','diamond.py','--all')
    def visits(folder):
        with (folder/'diamond.csv').open() as f:return [r[:6] for r in csv.reader(f)]
    assert visits(root)==visits(BASE/'exchange')
    run('exchange','native.py')
    run('exchange','lab.py')
    run('zeros','cross/trace.py')
    for name in ('progress.csv','Three_Zeros_3B.html'):
        assert (BASE/'zeros'/name).read_text(encoding='utf8') == (tmp/'zeros'/name).read_text(encoding='utf8'),name
    assert (root/'side_events.csv').read_text() == (tmp/'zeros/side_events.csv').read_text()
    result=run('zeros','arb/order.py')
    recorded=(tmp/'zeros/arb/order.txt').read_text(encoding='utf8').splitlines()
    # Interval display precision can vary. Compare the complete event words.
    words=lambda lines:[s for s in lines if s.startswith(('muA','Spread in millionths','Confirmed two'))]
    assert len(words(result))==11 and words(result)==words(recorded)
    run('zeros','compare.py')
    # Retain the original replay alongside its checked public edition.
    f = BASE / 'families'
    assert (f/'source/TwoFamilies.lean').read_bytes() == (BASE/'lean/modules/TwoFamilies.lean').read_bytes()
    original = run('families','source/check.py','../zeros')
    assert original == (f/'source/check.log').read_text(encoding='utf8').splitlines()
    run('families','verify.py')
    print('All numerical checks passed. Run lean/verify.py separately.')
if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='srg-geometry-') as d:main(Path(d))
