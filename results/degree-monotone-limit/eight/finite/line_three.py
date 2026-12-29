"""Integer sieve for 7e - 10n = 3, conditional on the four-component list."""
from collections import Counter
from itertools import product
from typing import NamedTuple


class Exc(NamedTuple):
    name: str
    E: int
    N: int
    H: int
    I: int
    c6: int
    c5: int
    c4: int
    c3: int
    c2: int
    multi: int
    long: int
    mid: int
    full: int


def exceptions(limit):
    # Name, adjusted cost, order, incidence profile, low count, multi-high incidences.
    table = [('I', 1412, 1, '22', 1, 2), ('T', 1784, 3, '434', 2, 0),
             ('P', 2852, 5, '65456', 2, 0), ('C', 3384, 6, '666666', 0, 0),
             ('F', 3700, 2, '233', 1, 2), ('V', 4012, 4, '5445', 2, 0)]
    for ks in product(*(range(limit//row[1]+1) for row in table)):
        entries = [row for row,k in zip(table,ks) for _ in range(k)]
        E = sum(row[1] for row in entries)
        if E > limit:
            continue
        name = ''.join(row[0] for row in entries)
        profile = ''.join(row[3] for row in entries)
        N, I, multi = (sum(row[i] for row in entries) for i in (2,4,5))
        counts = [profile.count(d) for d in '65432']
        computed = 624*N + 1233*len(profile) - 2540*I - 1293*counts[0]
        computed += 431*(len(profile)-counts[0]) - 30*counts[1]
        if E != computed:
            raise ValueError('exception cost', name, E, computed)
        yield Exc(name, E, N, len(profile), I, *counts, multi,
                  2*(name.count('P')+name.count('V')), 2*name.count('T'), 2*name.count('P'))


class Groups(NamedTuple):
    n6: int
    n5: int
    M: int
    S: int
    U: int
    K: int
    L: int
    ys: int
    da: int
    dc: int
    wc: int
    wl: int
    cost: int


def groups(e, limit, max_n):
    # Choose star/triangle shapes and close the degree sum above four.
    for n6,K,U,S in product(range(2),range(2),range(4),range(5)):
        base = e.E+2460*n6+2688*K+852*U+384*S
        if base+624*(S+U) > limit:
            continue
        for dc in range(max(0,U-e.multi), min(U,e.long+e.mid)+1):
            for ys in range(min(2, (limit-base)//1842)+1):
                t = 6*S+4*U
                low = 3*(S+U)-(0,1,3)[ys]
                for L in range(low, t-ys+1):
                    if L < 0:
                        continue
                    for da in range(min(t-L-ys,1)+1):
                        cost = base + 431*dc + 1842*ys + 208*L + 2614*da
                        if cost>limit:
                            continue
                        for wc in range(e.multi-U+dc+1):
                            for wl in range(e.full+1):
                                total = cost+184*wc+615*wl
                                if total>limit:
                                    continue
                                for M in range((max_n+3)//6+1):
                                    V = 2*M+4*S+3*U+2*K+wc+wl
                                    if (n6 and V!=6) or (not n6 and (not V or V%5)):
                                        continue
                                    yield Groups(n6, 0 if n6 else V//5, M,S,U,K,L,ys,da,dc,wc,wl,total)


class Pair(NamedTuple):
    h: int
    f: int
    j: int
    q: int
    yp: int
    dp: int
    d3: int
    extra: int
    cost: int


def pair_counts(e,g,limit):
    M = g.M
    for h in range(min(4*M,3)+1):
        for f in range(min(e.c4,h,2)+1):
            lo = max(0, 3*M-(0,1,3)[f])
            for j in range(lo,min(3*M+4, 12*M-3*h)+1):
                for q in range(min(e.c3,j)+1):
                    cost = g.cost+1188*h+1144*(j-3*M)+1396*f+252*q
                    if cost<g.cost:
                        raise ValueError('negative pair residual', M,h,f,j,q)
                    if cost>limit:
                        continue
                    for yp in range(h-f+1):
                        for d3 in range(min(h-f-yp,e.long+e.mid-g.dc-g.wl)+1):
                            for extra in range(min(h-f-yp-d3, e.c2+e.c3-q)+1):
                                used = cost + 1144*yp + 1827*d3 + 1396*extra
                                for dp in range(min(12*M-3*h-j,(limit-used)//1218)+1):
                                    yield Pair(h,f,j,q,yp,dp,d3,extra,used+1218*dp)


def solve():
    max_n = 118
    partial = Counter()
    limit = 12*((5*max_n+2154)//7)
    for e in exceptions(limit):
        for g in groups(e, limit, max_n):
            for p in pair_counts(e,g,limit):
                partial[e.name] += 1
                yield from finish(e,g,p,limit,max_n)
    if sum(partial.values()) != 2189:
        raise ValueError('partial tuples', partial)
    print("Partial tuples by exception", dict(partial), "total", sum(partial.values()))


def finish(e,g,p,limit,max_n):
    n6,n5,M,S,U,K,L,ys,da,dc,wc,wl,_ = g
    h,f,j,q,yp,dp,d3,extra,base = p
    P = 12*M-2*h+10*K+6*S+5*U+2*L+wc+wl
    G = 6*M-h+6*K+4*S+3*U+L
    # Reserve all exceptional inputs not yet placed for peaks and hubs.
    rest = e.H-wc-(U-dc)-f-q-extra
    room = e.c2+e.c3-wc-(U-dc)-q-extra
    for ep in range(min(room, e.c2, 12*M-3*h-j-dp+10*K+3*L, (limit-base)//1396)+1):
        for ds in range(min(3*L+10*K, (limit-base-1396*ep)//520)+1):
            if ep+ds>12*M-3*h-j-dp+10*K+3*L:
                continue
            cost = base + 1396*ep+520*ds
            for ya in range((limit-cost)//431+1):
                Y = ya+yp+ys+j-q
                if Y%2 or dp+da>Y+e.I:
                    continue
                for dh in range(min(e.long-wl,e.long+e.mid-wl-d3-dc,(limit-cost-431*ya)//431)+1):
                    X = dp+ds+da+dc+d3+dh+wl
                    if (e.I+X)%2:
                        continue
                    for B in range((limit-cost-431*(ya+dh))//1724+1):
                        # Eliminate the rows, then restore each allowed row count.
                        delta = e.c6-B
                        Z0 = 4*delta+P-e.H-X-Y
                        num = -5*Z0-2*Y+e.N-3*(e.I+X)+8*(delta+G)+15*n5+22*n6-6
                        J,rem = divmod(num,7)
                        if rem or J<0 or J%2:
                            continue
                        Z = Z0+3*J
                        za = 4*delta+3*J-(rest-ep)-ya-dh
                        zs = 6*S+4*U-L-ys-da
                        Q = za+h-f-yp-d3-extra
                        if min(Z,za)<0:
                            continue
                        peak_z = 12*M-3*h-j-dp+10*K+3*L-ep-ds
                        if Z != Q+zs+peak_z:
                            raise ValueError('Z allocation', e, g, p, Z, Q, zs, peak_z)
                        used = cost+431*(ya+dh)+1724*B
                        capacity = Y+e.I+2*zs+ds-2*Q
                        for R in range(max(0,J-e.c5//2,-delta),max_n//6+1):
                            n2 = 2*R+Z+(Y+e.I+X)//2
                            n3 = 4*R+Z+Y+e.N
                            n4 = R+delta+J+G
                            n = n2+n3+n4+n5+n6
                            if n>max_n:
                                break
                            if n%7!=6 or -6*n2+n3+8*n4+15*n5+22*n6!=6:
                                raise ValueError('degree count',e,g,p,n)
                            # Every additional five-input saves 30 at its hub.
                            if n<34 or used+30*(2*R+e.c5-2*J)>12*((5*n+2154)//7):
                                continue
                            yield dict(n=n,exc=e.name,**g._asdict(),**{k:v for k,v in p._asdict().items() if k!='cost'},
                                       ep=ep,ds=ds,ya=ya,dh=dh,B=B,J=J,R=R,Y=Y,Z=Z,Q=Q,X=X,used=used,slack=capacity)


# The table at R = 2. Each row extends in steps of seven through order 118.
FIELDS = 'n exc n5 M S K L wc h j dp ds ya ep Y Z Q used'.split()
TABLE = [
    (118, '',   2,0,2,1,6,0,0, 0,0,0,0,0, 0,40,6,4704),
    (83,  'I',  1,2,0,0,0,1,0, 6,1,0,2,0, 8,20,3,3676),
    (83,  'I',  1,2,0,0,0,1,0, 7,1,0,1,0, 8,20,4,4389),
    (55,  'I',  1,0,1,0,3,1,0, 0,0,3,0,0, 0,14,5,4164),
    (118, 'I',  2,2,1,0,3,2,0, 6,0,1,0,0, 6,35,6,3308),
    (118, 'I',  2,2,1,0,3,2,0, 6,1,0,0,0, 6,35,6,4006),
    (62,  'I',  1,0,1,0,4,1,0, 0,0,1,2,0, 2,16,3,4194),
    (118, 'I',  2,2,1,0,4,2,1, 6,0,1,0,0, 6,35,7,4704),
    (97,  'I',  2,0,2,0,7,2,0, 0,0,1,0,0, 0,31,6,4524),
    (83,  'II', 1,2,0,0,0,1,0, 6,0,0,0,0, 6,21,3,3008),
    (83,  'II', 1,2,0,0,0,1,0, 6,0,0,0,1, 6,21,4,4404),
    (118, 'II', 2,3,0,0,0,4,0, 9,0,0,1,0,10,32,5,3991),
    (118, 'II', 2,3,0,0,0,4,0,10,0,0,0,0,10,32,6,4704),
    (62,  'II', 1,0,1,0,4,1,0, 0,0,0,0,0, 0,17,3,4224),
]


def check():
    names = sorted(e.name for e in exceptions(4704))
    if names != sorted(['','I','II','III','T','IT','IIT','TT','P','IP','TP','C','F','V']):
        raise ValueError('exception multisets', names)
    rows = list(solve())
    expected = Counter((n+7*k, *fields, k+2) for n,*fields in TABLE for k in range((118-n)//7+1))
    observed = Counter(tuple(r[key] for key in FIELDS+['R']) for r in rows)
    if observed != expected:
        raise ValueError('additional', observed-expected, 'missing', expected-observed)
    for r in rows:
        if r['J'] != 2 or r['R'] < 2 or r['X'] != r['dp']+r['ds']:
            raise ValueError('unexpected counts', r)
        if any(r[key] for key in 'n6 U ys da dc wl f q yp d3 extra dh B'.split()):
            raise ValueError('additional defect', r)
        if (r['slack'] < 0) != (r['h'] == 1):
            raise ValueError('low incidence check', r)
    print(len(rows), 'order-specific tuples;', sum(r['slack'] >= 0 for r in rows), 'pass low capacity')
    print(*FIELDS)
    for record in TABLE:
        print(record)

    # Test the particular 125-vertex witness profile with the larger budget.
    # This does not use the 4704-specific group cutoffs for an exhaustive claim at 125.
    empty = next(e for e in exceptions(4764) if not e.name)
    g = Groups(0,2,0,2,0,1,6,0,0,0,0,0,4704)
    p = Pair(0,0,0,0,0,0,0,0,4704)
    if g not in groups(empty,4764,125) or p not in pair_counts(empty,g,4764):
        raise ValueError('boundary group lost')
    controls = [r for r in finish(empty,g,p,4764,125) if r['n']==125 and r['R']==3]
    if len(controls)!=1 or any(controls[0][key]!=value for key,value in
                              dict(B=0,J=2,X=0,Y=0,Z=40,Q=6,slack=0,used=4704).items()):
        raise ValueError('boundary tuple', controls)
    print('125-vertex control admitted')


if __name__ == '__main__':
    check()
