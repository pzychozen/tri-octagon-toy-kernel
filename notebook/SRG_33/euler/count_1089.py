"""Naive finite atom product, no input tables."""
from collections import defaultdict
H=range(9,1090,8)
A=[n for n in H if not any(n%a==0 and n//a in H for a in H)]
F=defaultdict(list)
F[1]=[()]
for a in A:
    for n in range(1,1089//a+1,8):
        if n in F:
            F[n*a].extend(l+(a,) for l in F[n])
assert set(F)=={1,*H} and all(len(F[n])==1 for n in H if n<1089)
print('Nonunits',len(H),'atoms',len(A))
print('first duplicate',F[1089])
print('ordered splits',[(x,1089//x) for x in H if 1089%x==0 and 1089//x in H])
assert set(F[1089])=={(9,121),(33,33)}
print('PASS')
