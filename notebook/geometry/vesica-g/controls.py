"""Validate all supplied matched-launch controls with both conjugate boxes.
Conjugation commutes with the simultaneous update and the real basis.
"""
from enclose import compare,csv,P,Q,one
from functools import lru_cache
@lru_cache(None)
def orbit(t,j):return one((t,j,True))

def main():
    src=list(csv.DictReader((P/'controls.csv').open()))
    assert len(src)==38
    with compare('controls-checked.csv') as f:
        w=csv.writer(f)
        w.writerow("axis t conjugate U H_U M1".split())
        for r in src:
            j='ABC'.index(r['direction_opposite'])
            t=Q(r['t']); mirror=int(r['conjugate'])
            row=orbit(t,j)
            U,H=row[4+mirror],row[5-mirror]
            assert U==int(r['first_U_plus']) and U%2==int(r['odd']),r
            assert abs(float(r['first_step_M'])-row[-1])<1e-12
            w.writerow(['ABC'[j],str(t),mirror,U,H,row[-1]])
    print(len(src),'controls matched the first visit and displayed one-step score')
if __name__=='__main__':main()
