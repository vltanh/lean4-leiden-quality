"""Independent tests of the strict examples. Only integers and fractions are used."""
from fractions import Fraction as F
from itertools import combinations,product
from math import ceil
from verify import graph, score

def strict_prism():
    a,b,t=2,3,3
    g=F(1,2)
    V=list(product(range(b),range(a),range(t)))
    n=len(V)
    def adj(u,v):
        i,j,k=V[u]
        I,J,K=V[v]
        if i==I and j==J: return (k-K)%t in (1,t-1)
        if i==I: return True
        return j==J and k!=K
    G=graph(n,((i,j) for i,j in combinations(range(n),2) if adj(i,j)))
    P=[{i for i in range(n) if V[i][0]==k} for k in range(b)]
    Q=[{i for i in range(n) if V[i][1]==k} for k in range(a)]
    assert len(set(map(len,G)))==1
    base=score(G,P,g)
    assert base==2*g.denominator*(F(b*(a-1)*t,2)+a*b*t)
    # Direct contribution of each changed pair, not the cell-count formula.
    cost=[0]*(1<<n)
    for i in range(n):
        for j in range(i):
            w=2*int(j in G[i])-1
            bit=(1<<i)|(1<<j)
            if V[i][0]==V[j][0]:
                cost[1<<i]-=w
                cost[1<<j]-=w
                cost[bit]+=2*w
            else: cost[bit]+=w
    for i in range(n):
        h=1<<i
        for j in range(0,1<<n,h*2):
            for k in range(j,j+h):
                cost[k+h]+=cost[k]
    masks={0}|{sum(1<<i for i in C) for C in P}
    assert all(v==0 if j in masks else v<0 for j,v in enumerate(cost))
    assert score(G,Q,g)==g.denominator*(b*((b-a)*t*t+(a-1)*t)+2*a*b*t-a*b*(b-1)*t)
    print('Strict grid (2,3,3):',len(cost)-len(masks),'partition-changing insertions, all strictly losing.')

def directions():
    # Each affine direction gives one simultaneous eigenspace. The selected
    # directions in each block are the first h of the same ordered list.
    q=4096
    t=q*q
    for g in [F(1,4),F(1,3),F(2,5),F(1,2),F(3,5),F(3,4),F(9,10)]:
        s=min(g,1-g)/2
        tau=3*s/4
        hs=[ceil(p*t/(q-1))+3 for p in (g-s,g+s)]+[ceil(p*t/(q-1))-1 for p in (g+tau,g-tau)]
        assert min(hs)>=1 and max(hs)<q
        d,f,e,u=[h*(q-1) for h in hs]
        delta=d+f-g*(2*t-1)
        K=d+2*e-g*(3*t-1)
        assert e+u<2*g*t and d-f+g+e-u<delta and e>=u and delta<K
        largest=-10**20
        for j in {0,*hs,q}:
            w,x,y,z=[q*(j<h)-h for h in hs]
            # signs label the side contrast, r the eigenvalues of J_3-I_3
            for sign in (1,-1):
                for r in (-1,2):
                    largest=max(largest,w+g+sign*x+F(r,2)*(y+sign*z))
        assert largest<delta and delta/K<=16/(s*q)
        print('Affine q=%d gamma=%s  row/side=%.6f  residual eigenvalue margin=%s'%(q,g,float(delta/K),delta-largest))

if __name__=='__main__':
    assert __debug__
    strict_prism()
    directions()
