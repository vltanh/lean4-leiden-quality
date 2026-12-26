"""Exact graph checks for the general bounds and singleton starts."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, comb
from random import Random
from collections import Counter
from verify import graph, subset, dp, score, move


def parts(n):
    if not n:
        yield []
        return
    for p in parts(n-1):
        yield p + [{n-1}]
        for j in range(len(p)):
            yield p[:j] + [p[j] | {n-1}] + p[j+1:]


def splits(C):
    for k in range(1, len(C)):
        for x in combinations(C, k):
            yield set(x), C-set(x)


def exhaustive():
    # Store each edge set as a mask. Values are in denominator times H.
    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        def pair(S, T):
            return sum(1 << j for j, (x, y) in enumerate(edges)
                       if (x in S and y in T) or (x in T and y in S))
        rec = []
        for P in parts(n):
            inside = sum(pair(C, C) for C in P)
            N = sum(len(C) for C in P if len(C)>1)
            exposure = len(edges) - inside.bit_count() - comb(n-N, 2)
            cuts = [pair(S, T) for C in P for S, T in splits(C)]
            merges = [pair(C, D) for C, D in combinations(P, 2)]
            rec.append((inside, N, exposure, cuts, merges))
        across = [pair({v}, set(range(n))) for v in range(n)]
        induced = [(k, pair(S, S)) for k in range(2, n+1)
                   for S in combinations(range(n), k)]
        seen = tested = 0
        for E in range(1, 1 << len(edges)):
            delta = max((E & c).bit_count() for c in across)
            d = max(F(2*(E & c).bit_count(), k) for k, c in induced)
            for a, b in ((1, 4), (1, 2), (2, 3), (9, 10)):
                def val(m):
                    return b*(E & m).bit_count() - a*m.bit_count()
                best = max(val(u[0]) for u in rec)
                count = 0
                for top, N, f, cuts, merges in rec:
                    tested += 1
                    if any(val(x)<0 for x in cuts) or any(val(x)>0 for x in merges):
                        continue
                    count += 1
                    cur = val(top)
                    assert 3*cur >= (b-a)*N > 0
                    assert b*(best-cur) <= a*(b-a)*f
                    assert 2*b*best <= (2*b+3*a*(2*n-N-2))*cur
                    assert best <= 3*delta*cur
                    assert a*best <= 3*b*d*cur
                    if a*(n*n//4) < b:
                        assert best == cur
                assert count > 0
                seen += count
        print(f'n={n}, nonempty graphs={(1<<len(edges))-1}, partitions x graphs x resolutions={tested}, dense and separated={seen}')


def core():
    for g in (F(2, 5), F(1, 2), F(7, 8)):
        s = ceil(1/g)
        b = 3
        for m in range(8):
            E = [e for i, e in enumerate(combinations(range(b), 2)) if m >> i & 1]
            G = graph(b, E)
            D = graph(b*s, E+[(v, v+b*j) for v in range(b) for j in range(1, s)])
            def extra(C):
                t = max(s-len(C), 0)
                return t-g*(len(C)*t+comb(t, 2))
            opt = max(score(G, P, g)+2*g.denominator*sum(map(extra, P)) for P in parts(b))
            assert opt == dp(D, g)
    print('Private leaves: decorated core optima by exact partition DP.')


def padding():
    for g in (F(1, 6), F(2, 5), F(1, 2), F(2, 3), F(9, 10), F(99, 100)):
        a = ceil(1/g)
        for n in range(2, 6*a):
            b = n//a
            if b < 2:
                assert 1+g*n <= 4
                continue
            if a == b == 2:
                G = graph(n, [(0, 1), (0, 2), (1, 3)] + [(0, j) for j in range(4, n)])
                R = [{0, 1}] + [{j} for j in range(2, n)]
                C = [{0, 2}, {1, 3}] + [{j} for j in range(4, n)]
            else:
                singles = [{i} for i in range(a*b, n)]
                R = [set(range(i*a, (i+1)*a)) for i in range(b)] + singles
                C = [set(range(j, a*b, a)) for j in range(a)] + singles
                E = [(min(S), v) for S in R for v in S if v != min(S)]
                E += [e for S in C for e in combinations(S, 2)]
                G = graph(n, E+[(0, min(S)) for S in singles])
            subset(G, R, g)
            assert 0 < (1+g*n)*score(G, R, g) <= 4*score(G, C, g)
    print('Finite size bound verified for padded grids and double stars.')


def weighted():
    # One block suffices to test the equality characterization.
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for g, mu in [(1, 1), (2, 1), (1, 2)]:
            for weights in product((0, g+mu, g+mu+1), repeat=len(pairs)):
                def surplus(s):
                    return sum(w-g for (i, j), w in zip(pairs, weights)
                               if (i in s) != (j in s))
                if any(surplus(s) < 0 for k in range(1, n) for s in combinations(range(n), k)):
                    continue
                H = sum(weights)-g*len(pairs)
                assert 3*H >= mu*n
                assert (3*H == mu*n) == (n == 3 and g == mu and sorted(weights) == [0, 2*g, 2*g])
    print('Weighted block bound and equality cases verified.')


def examples():
    for g in (F(1, 7), F(1, 4), F(2, 5), F(1, 2), F(8, 9)):
        a, b = ceil(1/g), 9
        R = [set(range(i*a, (i+1)*a)) for i in range(b)]
        C = [set(range(j, a*b, a)) for j in range(a)]
        E = [(min(S), v) for S in R for v in S if v != min(S)]
        E += [e for S in C for e in combinations(S, 2)]
        for t in range(a):
            singles = [{i} for i in range(a*b, a*b+t)]
            G = graph(a*b+t, E+[(0, min(S)) for S in singles])
            subset(G, R+singles, g)
            assert 0 < (b-1)*score(G, R, g) <= score(G, C, g)
        a = next(i for i in range(2, 10) if g*i*i >= 1)
        b, q = 4, 5
        R = [set(range(i*a, (i+1)*a)) for i in range(b*q)]
        C = [{(i*q + (y-i*j) % q)*a+j for i in range(b)} for j in range(a) for y in range(q)]
        E = [(v, v+1) for S in R for v in S if v+1 in S]
        G = graph(a*b*q, E+[e for S in C for e in combinations(S, 2)])
        subset(G, R, g)
        assert max(map(len, G)) <= b+1
        assert 0 < (b-1)*score(G, R, g) <= 4*score(G, C, g)
    for g in (F(1, 4), F(1, 6), F(2, 9)):
        d = 3
        a = ceil(1/g)
        t = int(d/g)-d
        R = [set(range(i*a, (i+1)*a)) for i in range(d)]
        E = [(min(S), v) for S in R for v in S if v != min(S)]
        E += [(v, v+1) for S in R for v in S if v != min(S) and v+1 in S]
        C = []
        for j in range(a):
            A = set(range(j, a*d, a))
            B = set(range(a*d+j*t, a*d+(j+1)*t))
            E += [(x, y) for x in A for y in B]
            C.append(A | B)
        G = graph(a*(d+t), E)
        P = R + [{v} for v in range(a*d, len(G))]
        subset(G, P, g)
        assert 0 < d*score(G, P, g) <= 16*g*score(G, C, g)
        left = set(range(len(G)))
        while left:
            u = min(left, key=lambda x: len(left & G[x]))
            assert len(G[u] & left) <= d
            left.remove(u)
    print('All subset moves checked on padded stars, path rows and bounded-degeneracy examples.')


def pools():
    rng = Random(243)
    for k, B, L, g in [(4, 4, 120, F(1, 2)), (8, 3, 120, F(3, 4))]:
        m = k*B
        E = [(i, j) for i, j in combinations(range(m), 2) if i//B != j//B]
        E += [(i, m+(i//B)*L+j) for i in range(m) for j in range(L)]
        G = graph(m+k*L, E)
        assert min(map(len, G)) == B
        hit = 0
        for _ in range(200):
            order = list(range(len(G)))
            rng.shuffle(order)
            early = Counter()
            ok = True
            for v in order:
                if v < m:
                    ok &= early[v//B] >= B
                else:
                    early[(v-m)//L] += 1
            if not ok:
                continue
            hit += 1
            labels, sizes = move(G, g, order, rng)
            assert len(set(labels[:m])) == m
            assert all(sizes[labels[i]] == 2 for i in range(m))
            assert sum(1 for s in sizes if s>1) == m
            assert all(sizes[labels[v]] == 1 or any(labels[u] == labels[v] for u in G[v])
                       for v in range(m, len(G)))
            assert m*(g.denominator-g.numerator)*m*2 <= 4*score(G, [set(range(m))], g)
        assert hit
        print(f'Pools g={g}, k={k}, B={B}: {hit}/200 orders met event, all yielded the matching.')


def incidence():
    # Degree two, a small member of the progression design, with
    # ordered preferred neighbours. Force windows to exercise their implication.
    rng = Random(113)
    for g in (F(1, 3), F(1, 4), F(2, 5)):
        r = ceil(1/g)-1
        b, k = 5, 4
        m = b*k
        E = [(i, j) for i, j in combinations(range(m), 2) if i//b != j//b]
        pref = {}
        windows = [[] for _ in range(r)]
        for c in range(k):
            for i in range(b):
                for step in range(1, b):
                    u = m + len(pref)
                    pref[u] = c*b+i
                    E += [(u, pref[u]), (u, c*b+(i+step)%b)]
                    if step <= r:
                        windows[step-1].append(u)
        G = graph(m+len(pref), E)
        assert min(map(len, G)) == 2
        for cutsize in (0, 1):
            for remove in combinations(range(len(G)), cutsize):
                alive = set(range(len(G))) - set(remove)
                seen = {min(alive)}
                while True:
                    new = (set.union(*(G[u] for u in seen)) & alive) - seen
                    if not new:
                        break
                    seen |= new
                assert seen == alive
        for _ in range(12):
            for w in windows:
                rng.shuffle(w)
            order = sum(windows, [])
            rest = list(set(range(len(G))) - set(order))
            rng.shuffle(rest)
            class Prefer:
                def choice(self, candidates):
                    # The first m*r moves have unique preferred centres.
                    u = order[self.idx]
                    self.idx += 1
                    assert pref[u] in candidates
                    return pref[u]
            tie = Prefer()
            tie.idx = 0
            labels, sizes = move(G, g, order+rest, tie)
            assert tie.idx == r*m
            assert all(sizes[labels[i]] == r+1 for i in range(m))
            P = [{u for u, l in enumerate(labels) if l == z} for z in set(labels)]
            subset(G, P, g)
        print(f'Incidence g={g}: 12 forced-window orders, connectivity two and all subset moves verified.')


def priority():
    for b, g in [(3, F(1, 2)), (2, F(1, 3))]:
        r = ceil(1/g)-1
        core_ids = range(r*b, (r+1)*b)
        G = graph((r+1)*b, list(combinations(core_ids, 2))+
                  [(u, u%b+r*b) for u in range(r*b)])
        class First:
            def choice(self, candidates):
                return min(candidates)
        for order in permutations(range(len(G))):
            labels, sizes = move(G, g, order, First())
            assert all(labels[u] == labels[u%b+r*b] for u in range(r*b))
            assert all(sizes[labels[u]] == r+1 for u in core_ids)
    print('Private singleton priority: all initial orders verified.')


if __name__ == '__main__':
    assert __debug__
    exhaustive()
    padding()
    weighted()
    core()
    examples()
    pools()
    incidence()
    priority()
    print('Passed.')
