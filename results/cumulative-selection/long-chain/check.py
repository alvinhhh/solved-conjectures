"""Exact construction and verification. Run with python3 -B check.py."""
from fractions import Fraction

N, D = 1663991889, 1000000000
SEED = (
    (1, 1, 0), (3, 2, 1), (6, 4, 3), (13, 7, 8), (20, 10, 11),
    (29, 14, 16), (41, 20, 23), (58, 28, 32), (82, 40, 46),
    (117, 56, 65), (165, 79, 93), (231, 111, 131), (325, 156, 184),
    (455, 219, 259), (638, 309, 365), (896, 435, 513), (1255, 614, 724),
    (1760, 869, 1021), (2466, 1235, 1445), (3468, 1773, 2059),
    (4870, 2539, 2932), (6838, 3947, 4391), (11075, 7330, 8599),
    (18370, 18371, 18370),
)

def scale(row, f):
    return tuple(round(x*f) for x in row)

CUTOFFS = (
    258, 363, 509, 716, 1006, 1414, 1987, 2792, 3923, 5511, 7744, 10881,
    15288, 21479, 30179, 42401, 59575, 83702, 117602, 165232, 232151, 326175,
    458279, 643890, 904680, 1271105, 1785959, 2509386, 3525911, 4954346,
    6961727, 9782947, 13748434, 19323244, 27162350, 38189062,
)

def data():
    r, m = Fraction(281,200), 36
    rows = list(SEED[:14])
    rows.extend(scale(SEED[14], r**k) for k in range(m))
    rows.extend(scale(t, r**m) for t in SEED[14:])
    w = rows[-1][0]
    rows[-1] = (w,w+1,w)
    for i,c in enumerate(CUTOFFS,13):
        rows[i] = rows[i][:2]+(c,)
    return rows

def H(z):
    return z*(z+1)//2 if z > 0 else 0

def elimination(matrix, rhs):
    """Fraction-free elimination followed by rational back substitution."""
    size = len(matrix)
    a = [list(row)+[z] for row,z in zip(matrix,rhs)]
    prev = 1
    for i in range(size-1):
        k = next(j for j in range(i,size) if a[j][i])
        a[i],a[k] = a[k],a[i]
        pivot = a[i][i]
        for j in range(i+1,size):
            for h in range(i+1,size+1):
                t = pivot*a[j][h]-a[i][h]*a[j][i]
                if not (t % prev == 0):
                    raise AssertionError('check.py failed at check 51')
                a[j][h] = t//prev
            a[j][i] = 0
        prev = pivot
    sol = [Fraction(0)]*size
    for i in reversed(range(size)):
        sol[i] = (Fraction(a[i][-1])-sum(a[i][j]*sol[j]
                   for j in range(i+1,size)))/a[i][i]
    if not (all(sum(x*y for x,y in zip(row,sol))==z for row,z in zip(matrix,rhs))):
        raise AssertionError('check.py failed at check 59')
    return sol

def margins(rows, levels, fixed):
    w,q,c = zip(*rows)
    b = len(rows)
    v = levels
    d = [v[i]-v[i+1] for i in range(b-1)]
    a = [(w[i+1]-c[i])*v[i+1]-(w[i]-c[i])*v[i] for i in range(b-1)]
    if not fixed:
        if not (min(a)>=0 and min(d)>0 and min(v)>0):
            raise AssertionError('check.py failed at check 69')
        if not (v[0]*D==N*v[1]):
            raise AssertionError('check.py failed at check 70')
        if not (w[0]==q[0]==1 and c[0]==0):
            raise AssertionError('check.py failed at check 71')
        for i in range(b-1):
            if not (w[i]<w[i+1] and c[i]<c[i+1] and q[i]<q[i+1]):
                raise AssertionError('check.py failed at check 73')
            if not (q[i]-1<=c[i]<w[i]):
                raise AssertionError('check.py failed at check 74')
    L = [0]
    overlaps = []
    bonus = 0
    gaps = []
    for i in range(b):
        z = L[i]
        if i<b-1:
            z += d[i]*(H(w[i]-q[i]+1)-H(c[i]-q[i]+1))
            if i+2<b and c[i+1]<w[i]:
                overlaps.append(i+1)
                z += d[i+1]*(H(w[i]-q[i+1])-H(c[i+1]-q[i+1]))
                if not fixed:
                    if not (d[i]*(w[i]-c[i])>=2*d[i+1]*(w[i]-c[i+1])):
                        raise AssertionError('check.py failed at check 87')
                    if not (2*a[i+1]>=a[i]):
                        raise AssertionError('check.py failed at check 88')
            cost = L[i]+a[i]*q[i]
            if fixed:
                if i==4:
                    cost += a[4]-a[3]
            elif i in overlaps:
                cost = min(cost,L[i-1]+a[i-1]*(q[i-1]-1)+a[i]*(q[i]+1))
            L.append(cost)
        gaps.append(N*z-(N-D)*(v[i]*H(w[i])+bonus))
        if i<b-1:
            bonus += d[i]*H(c[i])
    return gaps,overlaps

def construct(rows):
    n = len(rows)
    columns = [margins(rows,[int(j==k) for j in range(n)],True)[0]
               for k in range(n)]
    rhs = [0]+[w*w for w,q,c in rows[1:]]
    v = elimination(list(zip(*columns)),rhs)
    if not (min(v)>0):
        raise AssertionError('check.py failed at check 107')
    return [round(z*10**20/v[1]) for z in v]

def main():
    rows = data()
    levels = construct(rows)
    gaps,overlaps = margins(rows,levels,False)
    if not (gaps[0]==0 and min(gaps[1:])>0):
        raise AssertionError('check.py failed at check 114')
    if not (N*500000000>831966027*D and N*3<D*5):
        raise AssertionError('check.py failed at check 115')
    from pathlib import Path
    table = Path(__file__).with_name('instance.tsv').read_text().splitlines()
    expected = ['index\tdeadline\ttarget\tcutoff\tlevel\tmargin']
    for i, ((w,q,c),v,z) in enumerate(zip(rows,levels,gaps),1):
        expected.append('\t'.join(map(str,(i,w,q,c,v,z))))
    if expected != table:
        raise ValueError('instance.tsv differs from the exact reconstruction')
    print('Ratio',Fraction(N,D),'types',len(rows),'items',sum(w for w,q,c in rows))
    print('Last deadline',rows[-1][0],'overlaps',overlaps)
    print('Smallest positive margin',min(gaps[1:]))
    print('Levels',levels)
if __name__=='__main__':
    main()
