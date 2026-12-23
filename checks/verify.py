"""Independent exact integer checks. Run with Python 3.10+ and assertions enabled."""
from collections import Counter,deque
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from math import ceil
from functools import lru_cache

def graph(n, pairs):
    G=[set() for _ in range(n)]
    for u,v in pairs:
        assert u!=v
        G[u].add(v)
        G[v].add(u)
    return G

def score(G,P,g):
    a,b=g.numerator,g.denominator
    return sum(b*len(G[v]&C)-a*(len(C)-1) for C in P for v in C) # 2*b*H

def subset(G,P,g):
    # brute force all nonempty fragments and existing / empty targets
    a,b=g.numerator,g.denominator
    for i,C in enumerate(P):
        for k in range(1,len(C)+1):
            for z in combinations(C,k):
                S=set(z)
                def cut(T):
                    return b*sum(len(G[v]&T) for v in S)-a*k*len(T)
                loss=cut(C-S)
                assert loss>=0
                assert all(cut(T)<=loss for j,T in enumerate(P) if j!=i)

def dp(G,g):
    # exact partition optimization by choice of block containing least element
    n=len(G)
    val=[score(G,[{i for i in range(n) if m>>i&1}],g) for m in range(1<<n)]
    @lru_cache(None)
    def f(m):
        if not m: return 0
        x=m&-m
        y=m^x
        best=val[m]
        while y:
            y=(y-1)&(m^x)
            best=max(best,val[x|y]+f(m^x^y))
        return best
    return f((1<<n)-1)

def grids():
    for a,b,t,g in [(2,5,1,F(3,5)),(3,4,1,F(1,3)),(2,3,2,F(1,2)),(3,5,1,F(2,3)),
                      (2,4,2,F(1,2)),(3,6,1,F(2,3))]:
        V=list(product(range(b),range(a),range(t)))
        n=len(V)
        G=graph(n,((i,j) for i,j in combinations(range(n),2)
                if (V[i][0]==V[j][0]) != (V[i][1]==V[j][1])))
        P=[{i for i in range(n) if V[i][0]==k} for k in range(b)]
        Q=[{i for i in range(n) if V[i][1]==k} for k in range(a)]
        subset(G,P,g)
        R,C=score(G,P,g),score(G,Q,g)
        assert F(C,R)==(F(b-1,a-1) if t==1 else 1+F((b-a)*t,a-1))
        if n<=15: assert dp(G,g)==C
        # vertex-by-vertex insertion changes, Gray-code enumeration
        weights=[[g.denominator*int(v in G[u])-g.numerator for v in range(n)] for u in range(n)]
        old=[sum(weights[u][v] for v in range(n) if v!=u and V[u][0]==V[v][0]) for u in range(n)]
        gain=m=0
        first=b+1
        selected=set()
        for j in range(1,1<<n):
            u=(j&-j).bit_length()-1
            remove=u in selected
            if remove: selected.remove(u)
            delta=sum(weights[u][v]*(1+(V[u][0]==V[v][0])) for v in selected)-old[u]
            gain+=(-delta if remove else delta)
            if not remove: selected.add(u)
            if gain>0:
                first=min(first,len({V[v][0] for v in selected}))
            m=max(m,gain)
        assert first==min(2*a,b+1)
        print(f'grid {(a,b,t)} g={g}, H(col)/H(row)={F(C,R)}, min improving rows={first if m else "none"}, opt DP={"passed" if n<=15 else "skipped"}')

def move(G,g,order,rng):
    # Algorithm A.2, MoveNodesFast, singleton input. All gains in integer units.
    n=len(G)
    a,b=g.numerator,g.denominator
    lab=list(range(n))
    sizes=[1]*n
    queue=deque(order)
    waiting=[True]*n
    while queue:
        u=queue.popleft()
        waiting[u]=False
        old=lab[u]
        counts=Counter(lab[v] for v in G[u])
        prev=b*counts[old]-a*(sizes[old]-1)
        best=0
        cand=[-1]
        for c,l in counts.items():
            if c==old:continue
            d=b*l-a*sizes[c]
            if d>best: best,cand=d,[c]
            elif d==best:cand.append(c)
        if best<=prev:continue
        c=rng.choice(cand)
        if c==-1:
            c=len(sizes)
            sizes.append(0)
        sizes[old]-=1
        sizes[c]+=1
        lab[u]=c
        for v in G[u]:
            if lab[v]!=c and not waiting[v]:
                waiting[v]=True
                queue.append(v)
    return lab,sizes

def leaves():
    rng=Random(1971)
    for b,L,g in [(8,42,F(1,4)),(12,48,F(2,5)),(20,99,F(1,2)),(20,99,F(9,10))]:
        n=b*(L+1)
        G=graph(n,list(combinations(range(b),2))+[(i,i+b*j) for i in range(b) for j in range(1,L+1)])
        r=ceil(1/g)-1
        ok=bad=0
        for _ in range(300):
            order=list(range(n))
            rng.shuffle(order)
            seen=[0]*b
            event=True
            for u in order:
                if u<b and seen[u]<r:event=False
                if u>=b:seen[u%b]+=1
            lab,sizes=move(G,g,order,rng)
            hit=(len(set(lab[:b]))==b and all(sizes[lab[i]]==r+1 for i in range(b))
                 and all(lab[u]==lab[u%b] or sizes[lab[u]]==1 for u in range(b,n)))
            assert not event or hit
            ok+=event
            bad+=hit
        # direct subset check on a smaller star arrangement, leaving two spare leaves
        m=b*(r+3)
        G=graph(m,list(combinations(range(b),2))+[(i,i+b*j) for i in range(b) for j in range(1,r+3)])
        P=[{i+b*j for j in range(r+1)} for i in range(b)]+[{i} for i in range(b*(r+1),m)]
        subset(G,P,g)
        print(f'leaf {(b,L)} g={g}: sufficient event {ok}/300, star result {bad}/300, event probability {(1-r/(L+1))**b:.6f}')

def modular():
    for rho in (F(1,4),F(1,2),F(3,4),F(99,100)):
        for k in (2,3,4,8,20,80,200):
            d=ceil(k*(k-1)/rho)+1
            t=d+1-k*(k-1)
            if t<k: continue
            p=rho*d/(k*k*t)
            assert (k-1)<p*k*t and p*t<1
            R=1-F((k-1)**2,d)-rho/k
            C=1-F(k-1,d)-rho/k
            assert 1-rho<=R<=1-rho+F(2,d) and 1-2*rho/k<=C
            if k*t<=18:
                V=list(product(range(k),range(t)))
                G=graph(k*t,((i,j) for i,j in combinations(range(k*t),2)
                    if V[i][0]==V[j][0] or V[i][1]==V[j][1]))
                for mask in range(1,1<<(k*t-1)):
                    S={i for i in range(k*t) if mask>>i&1}
                    assert sum(len(G[i]-S) for i in S)>=p*len(S)*(k*t-len(S))
        print(f'modularity rho={rho}, k={k}, t={t}, Q(rows)={float(R):.6f}, Q(cols)={float(C):.6f}')
if __name__=='__main__':
    assert __debug__
    grids()
    leaves()
    modular()
    print("Passed.")
