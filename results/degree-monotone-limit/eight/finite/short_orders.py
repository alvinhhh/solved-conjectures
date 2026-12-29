"""Certificates for the five progressions and the excess-214 budget."""
from itertools import product
from pathlib import Path
from runpy import run_path


def check(ok, message):
    if not ok:
        raise ValueError(message)


# Each pair records (order, size).
fixed = {21:30, 28:40, 35:50, 36:52, 38:55}
for base, size in [(718,1025),(334,477),(640,914),(666,951),(692,988)]:
    for t in range(3):
        fixed[base+7*t] = size+10*t
small = run_path(str(Path(__file__).with_name('small_witnesses.py')))['CASES']
check(set(small) == {139,158,163,165,170,172,177}, 'seven blocks')
for n, (size, spec) in small.items():
    fixed[n] = size
cut = [0,136,252,168,84]


def increment(t):
    check(t >= 3, t)
    return [21]*(t//3-1) + [21+7*(t%3)]


def seed(base, j):
    check(j >= 0, j)
    return [base+7*j] if j < 3 else [base] + increment(j)


def solution(a):
    r = a % 5
    check(cut[r] <= a < 718, a)
    j = (a-cut[r])//5
    if r == 0:
        if j < 3:
            return seed(718, j)
        if j <= 124:
            return increment(j)
        return [38] + increment(j-108)
    if r == 1:
        return seed(334, j) if j <= 77 else [36] + increment(j-60)
    if r == 2:
        return seed(640, j) if j <= 33 else [139] + increment(j-31)
    if r == 3:
        return seed(666, j) if j <= 29 else seed(158, j-30)
    return seed(692, j) if j <= 26 else seed(163, j-27)


def costs():
    L = [0,286,512,408,304,590,756,712,608,504,475,356,252,223,509]
    for i,j in product(range(15), repeat=2):
        check(L[(i+j)%15] <= L[i]+L[j], ('subadditivity', i, j))
    units = {15,431,672,286,609}
    units.update(446+63*j for j in range(2))
    units.update(x+63*j for x in [520,223] for j in range(3))
    units.update(252+52*j+260*i for j in range(4) for i in range(2))
    for x in units:
        check(x >= L[x%15], ('price',x))
    check(L[::3] == [3*c for c in cut], 'thresholds')
    print('Verified 225 cost comparisons and',len(units),'distinct charges')


def special():
    possibilities = []
    for P,F,dp,ds,d in product(range(4),range(3),range(3),range(6),range(7)):
        for u in range(d+1):
            if (d-dp)%2 or (dp+ds)%2 or (d-F+2*P-ds)%3:
                continue
            if 208*P+1144*F+1218*dp+520*ds+698*d-252*u == 1560:
                possibilities.append((P,F,dp,ds,d,u))
    check(possibilities == [(2,0,0,0,2,1),(2,1,0,0,0,0)], possibilities)
    check(718*223 == 1025*156+214 and 7*223 == 10*156+1, 'order 156')
    print('Excess-214 tuples',possibilities)


def run():
    costs()
    counts, upper = [0]*5, [0]*5
    for a in range(718):
        r = a%5
        if cut[r] > a:
            check(0 < a <= 247 and 7*a < 718*(5-r), ('converse',a))
            continue
        ans = solution(a)
        n,e = sum(ans),sum(fixed[m] for m in ans)
        check(0<n<=874 and 718*e == 1025*n+a, ('construction',a,ans))
        counts[r] += 1
        upper[r] = max(n,upper[r])
    check(counts == [144,117,94,110,127], counts)
    check(max(upper) == 874, upper)
    print('Counts',counts,'largest orders used',upper)
    orders = set()
    for n in range(157,157+718):
        c = (1025*n+717)//718
        a = 718*c-1025*n
        orders.add(a)
        if a >= cut[a%5]:
            ans = solution(a)
            t,rem = divmod(n-sum(ans),718)
            check(t >= 0 and rem == 0, (n,ans))
            check(sum(fixed[m] for m in ans)+t*1025 == c, ('size',n))
    check(len(orders)==718, 'residues')
    exceptions=[]
    for n in range(34,157):
        c = (1025*n+717)//718
        a = 718*c-1025*n
        if a < cut[a%5]:
            exceptions.append(n)
    check(exceptions == [145,152], exceptions)
    print('Extra triggered orders below 157', exceptions)
    special()


if __name__ == '__main__':
    run()
