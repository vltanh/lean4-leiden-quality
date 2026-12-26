"""Exact checks independent of Lean. Run with Python 3.10+, assertions enabled."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def canonical(blocks):
    return tuple(sorted(tuple(sorted(b)) for b in blocks if b))


def check(a, b, resolution=F(1)):
    # Ordinary indices are 0,...,a-1. Last index is the hub.
    V = range((a + 1) * b)
    pos = [divmod(x, a + 1) for x in V]
    row = canonical([[x for x in V if pos[x][0] == i] for i in range(b)])
    col = canonical([[x for x in V if pos[x][1] == i] for i in range(a + 1)])
    A = [[int(x != y and (i == k or j == l < a)) for y, (k, l) in enumerate(pos)]
         for x, (i, j) in enumerate(pos)]
    d = list(map(sum, A))
    M = sum(d)
    assert M == a*b*(a+b)
    assert d == [a if j == a else a+b-1 for _, j in pos]
    num, den = resolution.as_integer_ratio()
    W = [[den*M*A[x][y] - num*d[x]*d[y] for y in V] for x in V]

    def cut(S, T):
        return sum(W[x][y] for x in S for y in T)

    def Q(P):
        return F(sum(cut(C, C) for C in P), den*M*M)

    assert Q(row) == F(a+1, a+b) - resolution/b
    assert Q(col) >= F(b-1, a+b) - resolution/a
    U = a*(a+b)
    D = a+b-1
    low, high = F(a*M, U*U), F(a*M, D*(U-D))
    gains = []
    for C in row:
        for size in range(1, len(C)+1):
            for S in combinations(C, size):
                cost = cut(S, set(C)-set(S))
                if size < len(C):
                    gains.append(-cost)
                gains.extend(cut(S, T)-cost for T in row if T != C)
    assert (max(gains) < 0) == (low < resolution < high)
    assert (max(gains) <= 0) == (low <= resolution <= high)
    hub_offer = den*M - num*D*a
    ordinary_offer = den*M - num*D*D
    # The next ordinary vertex joins precisely while the marginal offer is positive.
    cap = sum(hub_offer + k*ordinary_offer > 0 for k in range(a))
    assert (cap == a) == (resolution < high)
    assert resolution != high or cap == a-1

    # Every visit at every reachable partition, including revisits.
    # Suppress only self-loops. No use of the predicted hub preference.
    todo = [canonical([[x] for x in V])]
    seen, terminals = set(), set()
    transitions = 0
    while todo:
        P = todo.pop()
        if P in seen:
            continue
        seen.add(P)
        changed = False
        for i, C in enumerate(P):
            for x in C:
                offers = [sum(W[x][y] for y in T if y != x) for T in P] + [0]
                best = max(offers)
                if best <= offers[i]:
                    continue
                assert len(C) == 1 and best > 0
                changed = True
                for j, val in enumerate(offers):
                    if val != best:
                        continue
                    nxt = list(P)
                    nxt[i] = ()
                    nxt[j] += (x,)
                    todo.append(canonical(nxt))
                    transitions += 1
        if not changed:
            terminals.add(P)
    def sizes(P):
        attached = [0]*b
        for block in P:
            if len(block) == 1:
                continue
            i = pos[block[0]][0]
            assert all(pos[x][0] == i for x in block)
            assert i*(a+1)+a in block
            attached[i] = len(block)-1
        return attached

    assert all(max(sizes(P)) <= cap for P in seen)
    assert all(sizes(P) == [cap]*b for P in terminals)
    assert (terminals == {row}) == (resolution < high)
    assert len(seen) == sum(comb(a, j) for j in range(cap+1))**b
    assert len(terminals) == comb(a, cap)**b
    print(f'{a:2d} {b:2d} {str(resolution):>5s} {len(seen):6d} {transitions:7d} '
          f'{str(Q(row)):>9s} {str(Q(col)):>11s}')
    return len(seen)


def exact(a, b):
    # Upper-bound every block with sizes x_i in the a columns and h hubs.
    # Horizontal and attachment edges are matchings, so min bounds them.
    # Signed unordered pair weights are scaled by M. The block price
    # sums to the balanced assignment value, giving an exhaustive certificate.
    M, d, r = a*b*(a+b), a+b-1, b//a
    hub_price = a*b - r*a*a
    col_price = a*a*comb(r+1, 2)
    profiles = 0
    for xs in product(range(b+1), repeat=a):
        X = sum(xs)
        base2 = -sum(x*(b-x) for x in xs)*(M-d*d)
        base2 += 2*sum(M*min(x, y)-d*d*x*y for x, y in combinations(xs, 2))
        for h in range(b+1):
            bound2 = base2 + 2*sum(M*min(x, h)-d*a*x*h for x in xs) - h*(h-1)*a*a
            assert b*bound2 <= 2*(b*hub_price*h + X*col_price)
            profiles += 1
    # Put hub i into column i mod a and count its actual incident edges.
    sizes = [len(range(j, b, a)) for j in range(a)]
    raw = a*b*(b-1) + 2*b
    opt = F(raw, M) - sum(F(b*d+a*h, M)**2 for h in sizes)
    baseline = F(a*b*(b-1), M) - F(a*(b*d)**2 + b*a**2, M*M)
    assert opt == baseline + F(2*(hub_price*b + col_price*a), M*M)
    if b % a == 0:
        assert opt == (b-1+F(2, a))/(a+b) - F(1, a)
    print(f'{a:2d} {b:2d} {profiles:8d} {str(opt):>16s}')
    return profiles


def offsets(a, L):
    # Verify the partial matchings at the group level for the subunit case.
    b = 2*a*L+1
    for i in range(b):
        missed = [0]*a
        for j in range(b):
            if i == j:
                continue
            offset = min(abs(j-i), b-abs(j-i))
            for k in range(8):
                missed[(offset+k) % a] += 1
        assert missed == [16*L]*a
    print(f'a={a}, b={b}, vertical degree={b-1-16*L}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print(' a  b   rho states   moves     Q_row       Q_col')
    total = sum(check(a, b) for a, b in [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (4, 3)])
    print('Total states at resolution one:', total)
    # Probe both sides of each stability boundary and the endpoints.
    for a, b in ((2, 2), (2, 3), (3, 3), (3, 4)):
        D, U = a+b-1, a*(a+b)
        low, high = F(a*b, U), F(a*b*U, D*(U-D))
        for resolution in (low/2, low, (low+high)/2, (F(b*U, D*D)+high)/2, high, high*2):
            check(a, b, resolution)
        # At a zero marginal, a tied singleton stays put.
        for k in range(a):
            boundary = F((k+1)*b*U, D*(a+k*D))
            check(a, b, boundary)
    check(3, 4, F(4, 5))
    check(3, 4, F(3, 2))
    print(' a  b profiles            Q_opt')
    print('Total profiles:', sum(exact(a, b) for a, b in [(2, 16), (2, 17), (3, 24), (3, 25)]))
    offsets(16, 1)
    offsets(21, 3)
    print('All checks passed.')
