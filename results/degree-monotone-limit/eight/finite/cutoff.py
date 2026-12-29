"""Independent finite checks. Run with python3 -B cutoff.py."""
from collections import Counter
from itertools import combinations, pairwise
from math import gcd
from supplements import SMALL, construct

# (order, size) in the eleven-block construction. No external code or graph data.
BLOCKS = [(21,30), (28,40), (35,50), (36,52), (38,55), (43,62),
          (45,65), (54,78), (191,273), (370,529), (544,777)]


def build(order):
    if order in SMALL:
        return construct(order)
    adj = []

    def reserve(n):
        start = len(adj)
        adj.extend(set() for _ in range(n))
        return list(range(start, start+n))

    def edge(a,b):
        if not (a != b and b not in adj[a] and a not in adj[b]):
            raise AssertionError('cutoff.py failed at check 23')
        adj[a].add(b)
        adj[b].add(a)

    def chain(v, cyclic=False):
        for a,b in pairwise(v):
            edge(a,b)
        if cyclic:
            edge(v[-1],v[0])

    # Each entry is (number of rows, A hubs, D hubs, groups, Y vertices).
    r, na, nd, g, m = {
        21:(3,3,0,0,0), 28:(4,4,0,0,0), 35:(5,5,0,0,0),
        36:(4,4,2,0,0), 38:(4,4,2,0,0), 43:(5,5,2,0,0), 45:(5,5,2,0,0),
        54:(6,3,6,0,0), 191:(4,3,4,5,16), 370:(6,6,6,10,36),
        544:(8,8,8,15,48)
    }[order]
    A, D = reserve(na), reserve(nd)
    rows = [reserve(6) for _ in range(r)]
    for u,v in zip(D[::2], D[1::2]):
        edge(u,v)
    for i,row in enumerate(rows):
        chain(row)
        edge(rows[i-1][0], row[5])
        if nd == 0:
            ports = [A[k % na] for k in (i,i+1,i+2,i-1)]
        elif nd == 2:
            third = D[i % 2] if i < 4 else A[4]
            ports = [A[i], A[(i+1)%na], third, A[i-1]]
        else:
            a,b = (i % na, (i-1) % na)
            if order == 191:
                a,b = [(0,2),(1,0),(2,1),(0,1)][i]
            ports = [A[a], D[i], D[(i+3)%nd], A[b]]
        for t,h in enumerate(ports, 1):
            edge(row[t], h)
    if nd == 2 and order in (36,43):
        v = reserve(6)
        chain(v)
        for x,h in zip(v,[D[0],*A[:4],D[1]]):
            edge(x,h)
    if nd == 2 and order in (38,45):
        v = reserve(8)
        chain(v, True)
        for x,h in zip([v[k] for k in (1,2,3,5,6,7)],
                       [D[0],A[0],A[1],D[1],A[2],A[3]]):
            edge(x,h)
    if order == 54:
        v = reserve(9)
        chain(v, True)
        for x,h in zip([v[k] for k in (1,2,4,5,7,8)],D):
            edge(x,h)
    if g:
        w = [reserve(2) for _ in range(g)]
        h = [reserve(4) for _ in range(g)]
        B = reserve(2*g//5)
        for i in range(g):
            chain(w[i])
            for j,a in enumerate(w[i]):
                edge(a,B[(2*i+j)%len(B)])
                for b in h[i][2*j:2*j+2]:
                    edge(b,a)
        q,y,Y = reserve(m//2),reserve(m),reserve(m)
        slots = [a for a in A+D for _ in range(4-len(adj[a]))]
        if not (len(slots) == len(q)):
            raise AssertionError('cutoff.py failed at check 87')
        for a,b in zip(q,slots):
            edge(a,b)
        all_h = [a for col in h for a in col[:3]] + [col[3] for col in h]
        for t,a in enumerate(Y):
            chain([q[t//2], y[t], a, all_h[t]])
        for a,b in zip(Y[:m//2],Y[m//2:]):
            edge(a,b)
        by_key = {}
        for i,col in enumerate(h):
            for j,a in enumerate(col):
                for k,b in enumerate(reserve(4-len(adj[a]))):
                    by_key[k,j,i] = b
                    edge(a,b)
        z = [by_key[key] for key in sorted(by_key)]
        subdiv = reserve(len(z))
        chain([u for pair in zip(z,subdiv) for u in pair], True)
    if not (len(adj) == order):
        raise AssertionError('cutoff.py failed at check 104')
    return adj


def verify(n,e):
    G = build(n)
    d = list(map(len,G))
    if not (sum(d) == 2*e):
        raise AssertionError('cutoff.py failed at check 111')
    if not (all(u not in G[u] and all(u in G[v] for v in G[u]) for u in range(n))):
        raise AssertionError('cutoff.py failed at check 112')

    # Enumerate simple paths anchored at a specified vertex. Prefixes grow
    # backwards and tails grow forwards without reusing a prefix vertex.
    def arms(p,reverse):
        yield p
        if len(p) == 8:
            return
        a = p[-1]
        for b in G[a]:
            if b not in p and (d[b] <= d[a] if reverse else d[b] >= d[a]):
                yield from arms(p+(b,),reverse)

    best = max(len(p) for a in range(n) for p in arms((a,),False))
    if not (best < 8):
        raise AssertionError('cutoff.py failed at check 126')
    def witness(a,allow_seven):
        for rev in arms((a,),True):
            if allow_seven and len(rev) == 7:
                return rev[::-1]
            for p in arms(rev[::-1],False):
                if len(p) == 8:
                    return p
        return None

    def check_path(p):
        if not (p and len(p) == len(set(p))):
            raise AssertionError('cutoff.py failed at check 137')
        if not (all(v in G[u] and d[u] <= d[v] for u,v in pairwise(p))):
            raise AssertionError('cutoff.py failed at check 138')

    certificates = []
    for a in range(n):
        d[a] += 1
        p = witness(a,True)
        if not (p):
            raise AssertionError(a)
        check_path(p)
        if not (len(p) == 8 or (len(p) == 7 and p[-1] == a)):
            raise AssertionError('cutoff.py failed at check 146')
        certificates.append(p)
        d[a] -= 1
    cnt = fresh = 0
    for a,b in combinations(range(n),2):
        if b in G[a]:
            continue
        if d[a] > d[b]:
            a,b = b,a
        cnt += 1
        G[a].add(b)
        G[b].add(a)
        d[a], d[b] = len(G[a]),len(G[b])
        p = certificates[a]
        if b in p:
            fresh += 1
            p = witness(a,False) or witness(b,False)
        elif len(p) == 7:
            p += (b,)
        if not (p):
            raise AssertionError((a, b))
        check_path(p)
        if not (len(p) == 8):
            raise AssertionError('cutoff.py failed at check 167')
        G[a].remove(b)
        G[b].remove(a)
        d[a], d[b] = len(G[a]),len(G[b])
    if not (cnt == n*(n-1)//2-e and d == list(map(len,G))):
        raise AssertionError('cutoff.py failed at check 171')
    print(f'n={n:3} e={e:3} max={best} ready={len(certificates):3} inserted={cnt:6} new searches={fresh}')
    return cnt


def count_identities():
    # Equality of linear forms follows on the coordinate vectors. Work with
    # twice the order so there is no parity restriction on a formal vector.
    from fractions import Fraction
    for k in range(11):
        W,U,P,A,R,T,J,E,leaf,p,b = [int(j==k) for j in range(11)]
        H = P+W+U
        B = R+W+U
        D = 4*H+A-2*B-E-leaf
        N = D-J
        I2 = 3*N-2*T-D+E-p
        n = H+N+p+leaf+Fraction(I2,2)
        degree_sum = 4*H+A+3*N+I2+2*p+leaf
        F = 718*degree_sum - 2050*n
        if not (degree_sum-2*n == N+2*H+A-leaf):
            raise AssertionError('cutoff.py failed at check 190')
        if not (2*n == 5*N+6*H+A-2*T-2*D-2*B+leaf+p):
            raise AssertionError('cutoff.py failed at check 191')
        if not (F == -198*H+208*A+1020*R+614*T+817*J+203*E-1020*P-822*leaf-307*p):
            raise AssertionError('cutoff.py failed at check 192')
        if not (2*n == 10*H+4*A+8*P-8*R-3*E-2*leaf-5*J-2*T+p):
            raise AssertionError('cutoff.py failed at check 193')
        if not (F-60*n == (88*(A-W+4*P)-410*W-498*U-2110*P-762*leaf
                           -337*b+1260*R+674*T-337*(p-b)+967*J+293*E)):
            raise AssertionError('cutoff.py failed at check 194')
        if not (2*(degree_sum-3*n)+6*P+3*leaf+b == (
            4*R+2*T+3*J+E+leaf-(p-b)-2*(W+U))):
            raise AssertionError('cutoff.py failed at check 196')
    old, new = [],[]
    for peaks,leaf,b in [(2,0,0)]+[(1,l,b) for l in range(2) for b in range(3)]:
        old.append(2110*peaks+1011*leaf+337*b)
        new.append(6*peaks+3*leaf+b)
    if not (max(old)==4220 and max(new)==12):
        raise AssertionError('cutoff.py failed at check 202')
    # Largest strictly negative value permitted by integrality.
    neg = lambda n: 2*(718*((1025*n-1)//718)-1025*n)
    if not ([neg(n) for n in (68,69,70)] == [-108,-722,-1336]):
        raise AssertionError('cutoff.py failed at check 205')
    if not (neg(68) >= 60*68-4220):
        raise AssertionError('cutoff.py failed at check 206')
    if not (all(neg(n)<60*n-4220 for n in (69,70)) and 60*71-4220 > 0):
        raise AssertionError('cutoff.py failed at check 207')
    if not (718*59 >= 1025*41 and 52*42-2154 > 0 and 718*57 < 1025*40):
        raise AssertionError('cutoff.py failed at check 208')
    if not (718*49>=1025*34 and 52*35-1795>0 and 718*47<1025*33):
        raise AssertionError('cutoff.py failed at check 209')
    print('identities passed; original worst constants',max(old),'and',max(new))


def cubic_checks():
    # Each component uses the longest possible incoming cubic segment at
    # each position. Saturation may impose extra restrictions we do not use.
    cases = []
    for h in (1,2,3):
        cases.append(('singleton',0,0,[h],[2 if h<3 else 1]))
    for m in range(2,7):
        if m >= 3:
            cases.append(('cycle',m,0,[1]*m,[m]*m))
        for left in (0,1):
            for right in (0,1):
                g = [max(i+1+left,m-i+right) for i in range(m)]
                if max(g)<=6:
                    cases.append(('path',m-1,0,[2-left]+[1]*(m-2)+[2-right],g))
    cases.append(('row',3,2,[1]*4,[6,5,5,6]))
    for w,u,r,t,j,e,q in [(410,249,1260,674,967,293,337),(2,1,4,2,3,1,1)]:
        if not (2*max(w,u)<=r and u<=e):
            raise AssertionError('cutoff.py failed at check 229')
        slacks = {}
        for kind,T,paired,high,g in cases:
            cost = 0
            for h,length in zip(high,g):
                if (kind=='singleton' and h==1) or length>=6:
                    continue
                cost += h * (max(w,u) if length==5 else u)
            capacity = T*t-paired*q+j*sum(h-1 for h in high)
            if not (cost <= capacity):
                raise AssertionError((kind, high, g, cost, capacity))
            if w==2:
                # Tightness test when all high nonpeaks belong to W.
                W_only = sum(2*h for h,lg in zip(high,g) if lg==5)
                if W_only == capacity:
                    if not (((kind=='singleton' and high==[1]) or
                            (kind=='cycle' and len(high)==5) or kind=='row')):
                        raise AssertionError('cutoff.py failed at check 243')
                else:
                    if not (W_only<capacity):
                        raise AssertionError('cutoff.py failed at check 246')
            slacks[kind] = min(slacks.get(kind,capacity), capacity-cost)
        print('cubic profiles',len(cases),'costs',w,u,'least slack',slacks)
    if not (2*410+2*249<=3*674-2*337):
        raise AssertionError('cutoff.py failed at check 249')
    if not (2*410<=967 and 3*410<=2*967):
        raise AssertionError('cutoff.py failed at check 250')
    if not (3*410<=2*674 and 2*249<=674):
        raise AssertionError('cutoff.py failed at check 251')


def peak_checks():
    from itertools import product
    # Candidate incidences may coincide. Each split is between distinct
    # vertices. Prices are in quarters. States 2 and 5 include the tails.
    maxima = {s:[0,0] for s in range(2,6)}
    for thresholds,price in [((4,4),6),((3,4,3),3)]:
        for ids in product(range(len(thresholds)), repeat=len(thresholds)):
            for s in product(range(2,6), repeat=max(ids)+1):
                active = [i for i,t in enumerate(thresholds) if s[ids[i]]>=t]
                for i,j in combinations(active,2):
                    if ids[i]==ids[j]:
                        continue
                    for x in (i,j):
                        z = len(ids)==2 or x==0
                        k = int(not z)
                        maxima[s[ids[x]]][k] = max(maxima[s[ids[x]]][k],price)
    if not (maxima == {2:[0,0],3:[3,3],4:[6,3],5:[6,3]}):
        raise AssertionError('cutoff.py failed at check 270')
    deficits = set()
    for s,(z,y) in maxima.items():
        prices = {0,2*z,2*y,10 if s>=5 else 0,4 if s>=4 else 0}
        if not (max(prices) <= {2:0,3:6,4:12,5:12}[s]):
            raise AssertionError('cutoff.py failed at check 274')
        for a,b in product(prices, repeat=2):
            if a+b>16:
                if not (s>=4 and a*b>0 and a+b<=24):
                    raise AssertionError('cutoff.py failed at check 277')
                deficits.add(a+b-16)
        for r in (3,4):
            if not (8*r - (4-r)*max(prices) >= 4*r):
                raise AssertionError('cutoff.py failed at check 280')
    if not (max(deficits)==8):
        raise AssertionError('cutoff.py failed at check 281')
    # The degree-four special case must have all three charges and s>=5.
    for s in range(2,6):
        cap = {2:431,3:0,4:609,5:1307}[s]
        for count in range(4):
            if count*cap>3081:
                if not (count==3 and s==5):
                    raise AssertionError('cutoff.py failed at check 287')
    for r in range(1,6):
        budget = 3075+1233*r
        if not (1848*(r-1)+609*(5-r)<budget):
            raise AssertionError('cutoff.py failed at check 290')
        if not (1848*(r-1)+1307*(5-r)-budget<=920):
            raise AssertionError('cutoff.py failed at check 291')
    print('degree-four deficits, in quarters',sorted(deficits))


def attainable(blocks,limit):
    # Bit j at order n means that excess j can be built at exactly order n.
    bits = [1]+[0]*limit
    mask = (1<<1436)-1
    for n,e in blocks:
        j = 718*e-1025*n
        if not (j>0):
            raise AssertionError('cutoff.py failed at check 301')
        for k in range(n,limit+1):
            bits[k] |= (bits[k-n]<<j)&mask
    return bits


def arithmetic():
    if not (gcd(1025,718)==1):
        raise AssertionError('cutoff.py failed at check 308')
    for extra,base,expected,cap in [
            ([],[0,286,572,478,239],[142,85,28,46,94],787),
            ([(717,1024),(186,266)],[0,286,307,338,239],[142,85,81,74,94],1102)]:
        bits = attainable(BLOCKS+extra,cap)
        first = {}
        for n,choices in enumerate(bits):
            while choices:
                bit = choices & -choices
                j = bit.bit_length()-1
                if not ((j+1025*n)%718==0):
                    raise AssertionError('cutoff.py failed at check 318')
                first.setdefault(j,n)
                choices -= bit
        counts = Counter()
        maxima = [0]*5
        bound = []
        for a in range(718):
            difference = a-base[a%5]
            exact = difference==0 or difference>=15
            if not (exact == (a in first)):
                raise AssertionError('cutoff.py failed at check 327')
            if exact:
                counts[a%5] += 1
            if exact or not extra:
                j = a if exact else a+718
                m = first[j]
                maxima[j%5] = max(maxima[j%5],m)
                bound.append(m)
        if not ([counts[j] for j in range(5)] == expected):
            raise AssertionError('cutoff.py failed at check 335')
        if not (max(bound)==cap):
            raise AssertionError('cutoff.py failed at check 336')
        if not extra:
            if not (maxima == [787,785,783,732,786]):
                raise AssertionError('cutoff.py failed at check 338')
        print('exact classes',sum(counts.values()),'max orders',maxima,
              '(conditional on U,V)' if extra else '')
    # Independent forward DP on order, without using the excess recurrence.
    for start,extra in [(70,[]),(34,[(n,spec[0]) for n,spec in SMALL.items()])]:
        blocks = BLOCKS+extra+[(718,1025)]
        sizes = [0]+[10**6]*(start+717)
        for n in range(len(sizes)):
            for x,y in blocks:
                if n+x<len(sizes):
                    sizes[n+x] = min(sizes[n+x],sizes[n]+y)
        gaps = [m-(1025*n+717)//718 for n,m in enumerate(sizes)]
        if not (set(gaps[start:])=={0,1}):
            raise AssertionError('cutoff.py failed at check 350')
        if not (gaps[start-1] > 1):
            raise AssertionError('cutoff.py failed at check 351')
        if not (gaps[start:].count(0)==(395 if start==70 else 393)):
            raise AssertionError('cutoff.py failed at check 352')
        print('window',start,start+717,dict(Counter(gaps[start:])))
        if start==34:
            print('orders 34 through 69',sizes[34:70])


if __name__ == '__main__':
    count_identities()
    cubic_checks()
    peak_checks()
    arithmetic()
    for blocks,expected in [(BLOCKS,237935), ([(n,row[0]) for n,row in SMALL.items()],16036)]:
        tested = sum(verify(n,e) for n,e in blocks)
        if not (tested==expected):
            raise AssertionError('cutoff.py failed at check 365')
        print('blocks',len(blocks),'vertices',sum(n for n,e in blocks),'insertions',tested)
