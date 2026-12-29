"""Count relaxed degree and component profiles. Python 3, standard library only."""
from functools import lru_cache
from typing import NamedTuple


class Part(NamedTuple):
    name: str
    cost: int        # T - R + J
    one: tuple       # inputs from cubics with one high neighbor
    two: tuple       # inputs from cubics with two high neighbors (one per cubic)
    stubs: tuple     # available cubic positions at isolated lows


def types():
    yield Part("X", 1, (), (2,), (2,))
    yield Part("O", 2, (), (), ())
    yield Part("R", 2, (6, 5, 5, 6), (), ())
    for m in range(2, 7):
        if m >= 3:
            yield Part("C"+str(m), m, (m,)*m, (), ())
        for j in range(3):  # free ends, left first
            if m == 6 and j < 2:
                continue
            left, right = int(j == 0), int(j <= 1)
            g = tuple(max(i+1+left, m-i+right) for i in range(m))
            yield Part("P"+str(m)+"*"*j, m-1+j,
                       g[1-left:m-1+right], (m+right,)*j,
                       (m+1,)*(2-j))


parts = tuple(types())


def profiles(cost, start=0):
    if cost == 0:
        yield ()
    else:
        for i in range(start, len(parts)):
            if parts[i].cost <= cost:
                for tail in profiles(cost-parts[i].cost, i):
                    yield (parts[i],)+tail


@lru_cache(None)
def fours(v, b, f, first=(1, 0, 0)):
    """Multisets of (order, nonpeaks, edges) in the induced graph of fours."""
    if v == 0:
        return ((),) if b == f == 0 else ()
    ans = []
    for q in range(first[0], min(v, f+1)+1):
        for u in range(max(0, b-(v-q)), min(q, b)+1):
            for z in range(q-1, min(f, q*(q-1)//2, (4*q-u)//2)+1):
                d = (q, u, z)
                if d >= first:
                    for tail in fours(v-q, b-u, f-z, d):
                        ans.append((d,)+tail)
    return tuple(ans)


def compatible(stubs, E, M):
    # Stubs have weight 1 plus cubic order. Direct positions have weight 1.
    if sum(g+M >= 7 for g in stubs) < E:
        return False
    if (len(stubs)+E)%2:
        raise ArithmeticError("Odd number of low incidences")
    seq = sorted(stubs + (1,)*E)
    return all(i+j+M >= 8
               for i, j in zip(seq[:len(seq)//2], reversed(seq)))


def single(P, top, one, two, O, stubs, E, Z, G):
    # top = number of contacts below degree four needed by the unique top.
    # A direct low at the top needs another six-input outside its P5.
    if top > len(two)+O and one.count(6)+2*two.count(6) == 2:
        return False
    if P.count((1, 0, 0)) > one.count(6)+2*two.count(6):
        return False
    if one.count(6) > 4*P.count((1, 0, 0)):
        return False
    # Upper bound on the number of incidences at lows joining two Z.
    credit = 0
    M = 1
    banned = [top]*8
    for q, u, z in P:
        p = q-u
        slots = 4*q-u-2*z
        s = q+int(u>0)
        if p and q+G < 7:
            return False
        if z == q-1 and q >= 3:
            if u == 0 or (p and G+u+min(2,p) < 7):
                return False
            if p >= 2 and G+q < 8:
                return False
            s = u+1+int(p>0)
            if u >= 2:
                credit += 6*p
            if u >= 3:
                credit += 4*(slots-3*p)
        elif z == q and q >= 5 and u <= 1:
            return False
        elif s >= 4:
            credit += 4*slots
        M = max(M, s)
        if q+G < 6:
            for i in range(s, 8):
                banned[i] += slots
    if 4*Z-len(stubs)-E > credit:
        return False
    for i in range(1, 8):
        if banned[i] > 2*len(two)+3*O+min(E, sum(g+i >= 7 for g in stubs)):
            return False
    return compatible(stubs, E, M)


def candidates(n, m):
    K = (n-2*m)//3
    for Q in range(m):
        for pr in profiles(Q):
            names = tuple(t.name for t in pr)
            if names.count('R') == 1:
                continue
            O = names.count('O')
            raw = sum((t.one for t in pr), ())
            two = sum((t.two for t in pr), ())
            J = len(two)+2*O
            low = sum((t.stubs for t in pr), ())
            used = len(raw)+len(two)+O
            for A in range(1, m-Q+1):
                B = m-Q-A
                for H in range(3, (n-K-A-used)//2+1):
                    N = n-K-A-2*H
                    E = 4*H+A-2*B-N-J
                    Z = N-used
                    if E < 0 or E > len(low)+2*Z:
                        continue
                    one = raw+(2,)*Z
                    stubs = low+(2,)*(2*Z)
                    G = max((1,)+one+two)
                    for a in range(1, min(A, H)+1):
                        v = H-a
                        for c in range(min(B, a*(a-1)//2)+1):
                            t = min(c+1, a)
                            cap = len(two)+min(a,3)*O+min(E, sum(g+t >= 7 for g in stubs))
                            minb = max(0, 4*a+A-2*c-cap)
                            maxb = min(B-c, a*v, a*(H-3), 4*a+A-2*c)
                            for b in range(minb, maxb+1):
                                f = B-c-b
                                if f > v*(v-1)//2 or (one and min(f+1, v)+G < 6):
                                    continue
                                M = max(t, min(v, f+1)+t*int(b>0))
                                if not compatible(stubs, E, M):
                                    continue
                                key = (n,A,a,H,B,c,b,E,Z,tuple(sorted(names)))
                                if a > 1:
                                    yield key, ()
                                else:
                                    for P in fours(v, b, f):
                                        if single(P, 4+A-b, one, two, O, stubs, E, Z, G):
                                            yield key, P


def run():
    expected = [
        ((28,1,1,7,8,0,3,0,9,("X","X")), ((6,3,5),)),
        ((33,1,1,8,9,0,3,0,11,("X","X")), ((7,3,6),)),
        ((33,1,1,8,9,0,4,0,11,("X","X")), ((1,1,0),(6,3,5))),
        ((33,1,1,7,6,0,4,1,9,("P5","X")), ((1,0,0),(1,0,0),(1,1,0),(3,3,2))),
        ((33,1,1,7,6,0,4,1,10,("P5*",)), ((1,0,0),(1,0,0),(1,1,0),(3,3,2))),
    ]
    out = []
    tested = 0
    for n in range(8, 34):
        for m in range(1, 13):
            if (n+m)%3 == 0 and (m <= 10 or 5*m-n <= 27):
                tested += 1
                out.extend(candidates(n,m))
    if tested != 90 or sorted(out) != sorted(expected):
        raise RuntimeError(f"Unanticipated profiles: {out!r}")
    print(tested, "order and size pairs,", len(out), "profiles for the hand proof")
    for row in sorted(out):
        print(row)


if __name__ == "__main__":
    run()
