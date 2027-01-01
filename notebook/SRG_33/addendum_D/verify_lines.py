from pathlib import Path
import numpy as np
import os, sys, subprocess, json, hashlib, itertools
def prob(check,msg):
    if not check: raise ArithmeticError(msg)
def certify(file,exe):
    with np.load(file,allow_pickle=False) as f:
        state=[f[f'arr_{i}'][:15].copy() for i in range(4)]
    for a in state:prob(a.dtype==np.complex64 and np.isfinite(a).all(),'state')
    full=np.concatenate([v.reshape(15,-1) for v in state],axis=1)
    pair=np.stack([state[0][:,:,18:],state[0][:,:,:18]],axis=-1).reshape(15,-1,2)
    blob=full.T.tobytes()+pair.transpose(1,0,2).tobytes()*2
    out=subprocess.run([str(exe)],input=blob,capture_output=True,check=True)
    ans=[list(map(int,z.split())) for z in out.stdout.splitlines()]
    prob(ans==[[0,49248,49248],[1,432,432],[2,432,432]],(file,ans))
    return hashlib.sha256(blob).hexdigest(),sum(x[1] for x in ans)
def bounds(path):
    data=path.read_bytes()
    prob(hashlib.sha256(data).hexdigest()=='0d1dda7e18bbdf677f2228664adc22780b9330ada96a7923ee01603fbb63508d','hash')
    h=[tuple(map(int,x)) for x in json.loads(data)['binary_c_endpoint_numerators']]
    h[0]=tuple(2*x for x in h[0])
    w=[252,-420,240,-90,20,-2]
    lo=sum(min(v*a,v*b) for v,(a,b) in zip(w,h))
    hi=sum(max(v*a,v*b) for v,(a,b) in zip(w,h))
    prob(0<lo<=hi and hi*10**11<3810*h[0][0] and lo*10**11>3809*h[0][1],'contrast')
    prob(15*h[0][0] > 18*10*hi*(1<<21),'ratio')
    prob(15*h[0][0] > 10*hi*(1<<21)+14*h[0][0],'orthogonal extension budget')
    print('Target fifth difference per window',lo/h[0][1],hi/h[0][0],'display only')
    print('Energy fraction allowed <',10*hi*(1<<21)/(15*h[0][0]))
if __name__=='__main__':
    root=Path(os.environ.get('TRACE','../work'))
    bounds(Path(sys.argv[1]) if len(sys.argv)>1 else Path('enclosures.json'))
    n=0
    for i,swap,drive in itertools.product((1,2),(0,1),(0,1)):
        key=f'{i}{swap}{drive}'
        digest,cnt=certify(root/('raw'+key+'.npz'),(root/('certify.exe' if os.name=='nt' else 'certify')).resolve())
        n+=cnt
    print('Passed all',n,'coordinate windows')
