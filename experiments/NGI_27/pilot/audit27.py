"""Additional checks on the supplied simulator. No fitting."""
import clock27 as c
from fractions import Fraction as Q

def twin_shift():
    rows=c.audit()
    L,R,U,F,u,a=c.world(275204,0)
    def fork(k):
        assert 300<=k<=700 and 300<=938-k<=700
        env=L,R,[0]*k+[1]*(938-k)+F[938:],u,a,18,0
        donor=c.run(*env,0)
        return [c.run(*env,1,donor,z) for z in (0,1)]
    (h,x),(g,y)=fork(380),fork(381)
    assert h==g and u[380]==1 and R[398]==4
    assert [(r[0][380],r[1][380],r[2][398]) for r in (h,x,g,y)]==[(-1,2,2)]*3+[(1,0,-1)]
    assert Q(3,100)/56==Q(3,5600)
    assert u[384]==-1
    for act,(r,s) in enumerate(zip(fork(384),fork(385))):
        assert r[1:]==s[1:] and r[4:]==(72,1132+3*act)
        diff=[i for i in range(c.N) if r[0][i]!=s[0][i]]
        assert diff==([384] if not act else [])
        print('Sham',act,'hidden sign differences',diff,'observed score and bill',r[4:])
    assert len(rows)==697 and len(set(r[0] for r in rows))==120

def invisible():
    # Five hundred ticks per later block. The first two lengths add to 866.
    L,R,U,_,_,a=c.world(275193,13)
    u=[-1]*c.N
    for m in range(0,c.N,2):
        if c.coin(275193+13,19,1,m,0)>=.25:u[m]=U[m]
    assert u[366]==1 and R[385]==0 and R[387]==4
    def branch(k):
        assert 300<=k<=700 and 300<=866-k<=700
        flags=([0]*k+[1]*(866-k)+[i%2 for i in range(10) for _ in range(500)])[:c.N]
        env=L,R,flags,u,a,19,1
        donor=c.run(*env,0)
        h,r=[c.run(*env,1,donor,z) for z in [0,1]]
        assert h[3]==r[3]==(347,1)
        assert h[0][364]==r[0][364]==1
        F=int(h[0][366]!=r[0][366])
        assert F==int(k>366)
        print('Boundary',k,'flip',F,'scores and bills',h[4:],r[4:],
              'upper signs',h[0][366],r[0][366])
        return h,r
    a0,b0,c0=map(branch,[366,367,369])
    assert all(i[2:]==j[2:] for i,j in zip(a0,b0))
    assert all(i[2][:385]==a0[0][2][:385] for row in [a0,b0,c0] for i in row)
    assert all(r[4:]==(173,1134+3*j) for row in [a0,b0] for j,r in enumerate(row))
    assert all(r[4:]==(171+2*j,1134+3*j) for j,r in enumerate(c0))
    assert b0[0][1][366]==0 and b0[1][1][366]==2
    assert b0[0][0][368:]==b0[1][0][368:]
    assert next(i for i in range(c.N) if c0[0][2][i]!=c0[1][2][i])==387
    for worlds in ((a0,c0),(b0,c0)):
        flips=[x[0][0][366]!=x[1][0][366] for x in worlds]
        changes=[(r[4]-h[4])*100-(r[5]-h[5]) for h,r in worlds]
        assert sum(changes)==194
        print('P(flip)',Q(sum(flips),2),'conditional uplift',Q(sum(changes)+6,100*sum(flips)),
              'average net',Q(sum(changes),200))
    # Identical local feedback for each of two actions can conceal different values.
    s,t=map(branch,[498,499])
    assert u[498]==1 and R[517]==5
    assert all(x[:4]==y[:4] and x[5]==y[5] for x,y in zip(s,t))
    assert all(x[2][:385]==c0[0][2][:385] for x in s+t)
    assert [x[4:] for x in s+t]==[(174,1134),(174,1137),(175,1134),(174,1137)]
    assert all(x[1][498]==x[2][517]==2 for x in s+t)
    assert [(x[0][496],x[0][498]) for x in s+t]==[(1,-1),(-1,-1)]*2
    def value(row):
        h,r=row
        return Q(100*(r[4]-h[4])-(r[5]-h[5]),100)
    vals=[value(c0)/4+3*value(row)/4 for row in (s,t)]
    assert vals==[Q(47,100),-Q(28,100)]
    print('Local-only matched mixtures',*vals)
if __name__=='__main__':
    twin_shift()
    invisible()
