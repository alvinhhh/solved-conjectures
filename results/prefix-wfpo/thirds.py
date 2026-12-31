"""Exact checks for the two-thirds prefix-JR guarantee.

Tests sufficient prices, both types of steps and the numerical bounds.
A polygonal majorant gives an independent rational score reserve. The
examples test finite profiles and do not prove the universal theorem.
"""

from fractions import Fraction as F

ZERO, ONE, HALF = F(0), F(1), F(1, 2)
E, CUT = F(2, 3), F(1000, 1001)


def need(condition, label):
    if not condition:
        raise ValueError(label)


def marginal(t):
    need(t >= 0, "excess")
    x = min(ONE, E*t)
    if x <= HALF:
        g = HALF
    elif x <= CUT:
        g = 1/(4*x)
    else:
        g = (1-x)/(4*CUT*(1-CUT))
    need(0 <= g <= HALF and E*t*g == x*g <= F(1,4), "clipping")
    need((1+t)*g <= F(7,8), "residual")
    return x, g


def node(v):
    d = v*v/(4-2*v*v)
    beta = 2*(1-v)/(2-v)
    return d, beta*beta/2, beta


def knots(n):
    return [node(F(i, n)) for i in range(n+1)]


def score_price(t, table):
    need(t >= 0, "elapsed parameter")
    for (a, p, _), (b, q, _) in zip(table, table[1:]):
        if t <= b:
            return p+(q-p)*(t-a)/(b-a)
    return ZERO


def Q(s, table):
    need(s >= 0, "elapsed parameter")
    return sum(((b-max(s,a))*(score_price(max(s,a),table)+p)/2
                for (a, _, _), (b, p, _) in zip(table, table[1:]) if b > s), ZERO)


def log_bounds(x):
    # Bounds on log((1+x)/(1-x)).
    need(0 <= x < 1, "logarithm")
    lower = 2*(x + x**3/3 + x**5/5)
    return lower, lower+2*x**7/(7*(1-x*x))


def constants(table, saving=F(2,85)-F(1,450)):
    need(ONE/CUT == F(1001,1000) and HALF < CUT < 1, "last branch")
    need(table[0] == (0, HALF, 1) and table[-1] == (HALF, 0, 0), "endpoints")
    for d, q, beta in table:
        # t*u*(1-q) - (1-u)*(u/2-q) = (u-beta)^2/2 at each node.
        need(2*q == beta**2 and HALF+q-d*(1-q) == beta, "square identity")
    for (d, q, b), (f, p, c) in zip(table, table[1:]):
        need(0 <= d < f and 0 <= p < q <= HALF and 0 <= c < b, "monotonicity")
        # For linear interpolation with mixture weight l, the corresponding
        # gap is half the square using the interpolated beta, plus
        # l*(1-l)*((b-c)^2/2-u*(f-d)*(q-p)). Test the worst u = 1.
        need((b-c)**2 >= 2*(f-d)*(q-p), "whole interval")
    reserve = Q(0, table)
    need(reserve < F(477,10000), "trapezoid")
    need(log_bounds(F(1,3))[1] < F(1733,2500), "log two")
    need(F(7,16)-3*log_bounds(F(1,7))[0]/2 < F(3,500), "square integral")
    need(log_bounds(F(1,17))[0] >= F(2,17), "log nine eighths")
    need((1-F(1,3))*(F(1,4)+F(1,18)) >= F(1,5) and ell(F(2,3)) >= F(1,5),
         "saving coefficient")
    # min_y [y^2/8 - y/30 + 2/85] at y = 2/15.
    y = F(2,15)
    need(y*y/8-y/30+F(2,85) >= saving, "square completion")
    budget = E*((F(1733,2500)-HALF)/CUT+F(3,500)-saving)
    margin = E-HALF-F(477,10000)-budget
    need(margin > 0, "margin")
    return budget, margin


def ell(u):
    return u/4+u*u/6


def k(z):
    return E*(max(z-HALF,ZERO)/CUT+max(z-F(3,4),ZERO)**2)


def check_charge(t, z):
    x, g = marginal(t)
    need(max(z-HALF-g, z/2-HALF)+x*g <= x*k(z)/E, "voter charge")


def step(table, j, a, r, s, B, h, drop, coverage):
    u, z = ONE-r, ONE/(ONE+B)
    un, rn, bn = u-h, r+h, B-drop
    need(0 < a <= 1 and 0 <= r <= rn <= 1 and rn > 0 and s >= 0, "step data")
    need(0 <= E*drop <= h and 0 <= E*bn <= un, "drop data")
    need(h >= a*(u+B) and a*u <= z*h and a-z*h <= z*a*r, "mean")
    need(coverage == (j*h > r), "selection type")
    zn = ONE/(ONE+bn)
    J = z*(1+s)*r-j*a
    sn = s if coverage else max(s,(j+1)*a/(z*rn)-1)
    mid = z*(1+sn)*rn-(j+1)*a
    Jn = zn*(1+sn)*rn-(j+1)*a
    need(J >= 0 and 0 <= mid <= Jn and zn >= z, "clock")
    change = sn*un+Q(sn,table)-s*u-Q(s,table)
    delta = change-ell(un)*Jn+ell(u)*J
    credit = ell(un)*rn*(zn-z)
    if coverage:
        need(a+delta+credit <= z*h and mid >= J, "coverage")
    else:
        if sn > s:
            need(mid == 0 and r > 0, "strict step")
            theta = J/(z*a*r)
            need(0 <= theta < 1 and sn-s <= (1-theta)*a-sn*h/r, "mix")
            need(change <= (1-theta)*z*h/2, "score reserve")
        need(delta+credit <= z*h/2, "score")
    return sn, delta, credit


def profile(n, single, tagged, double, triple, wide=0, deep=0):
    # Candidate n is outside the uniform support. For each position on
    # the cycle there are private, tagged, and longer approval ballots.
    ballots = []
    for j in range(n):
        ballots.extend([{j}]*single)
        ballots.extend([{j, n}]*tagged)
        ballots.extend([{j, (j+1)%n}]*double)
        ballots.extend([{j, (j+1)%n, (j+2)%n}]*triple)
        ballots.extend([{j, (j+1)%n, n}]*wide)
        ballots.extend([{j, (j+1)%n, (j+2)%n, n}]*deep)
    return ballots, [F(1,n)]*n + [ZERO]


def trace(ballots, lottery, table, budget, bad_first=False):
    n, m = len(ballots), len(lottery)
    voters, columns = set(range(n)), set(range(m))
    need(n and sum(lottery) == 1 and min(lottery) >= 0, "candidate lottery")
    mu = F(1,n)
    groups = [{i for i in voters if c in ballots[i]} for c in range(m)]
    p = [sum((lottery[c] for c in row), ZERO) for row in ballots]
    a = min(p)
    need(a > 0, "positive coverage")
    t = [x/a-1 for x in p]
    clipped = [marginal(v) for v in t]
    w = [mu*g for _,g in clipped]
    A = 1 - sum((1+t[i])*w[i] for i in voters)
    minima = {i for i in voters if p[i] == a and len(ballots[i]) == 1}
    need(A > 0 and minima, "price support")
    prices = [(w[i]+(A/len(minima) if i in minima else 0))/a for i in voters]
    scores = [sum((prices[i] for i in group), ZERO) for group in groups]
    need(max(scores) <= 1 and all(scores[c] == 1 for c in columns if lottery[c]), "score")
    D = [w[i]*t[i] for i in voters]
    need(sum(prices)*a == 1 - sum(D), "price sum")
    r = s = X = ZERO
    B = sum(mu*x/E for x,_ in clipped)
    c = min(ONE, B)
    spent = ZERO
    strict = 0
    unseen, left = set(voters), set(columns)
    total = ZERO
    cover = paid = crossing = 0
    for j in range(m):
        u = 1-r
        gains = {c:mu*len(unseen & groups[c]) for c in left}
        H = max(gains.values())
        if j*H > r:
            winner = max(sorted(left), key=lambda c:gains[c])
            cover += 1
        else:
            winner = max(sorted(left), key=lambda c:(scores[c],gains[c]))
        if j == 0 and bad_first:
            winner = m-1
        h = gains[winner]
        new = unseen & groups[winner]
        z = ONE/(ONE+B)
        is_coverage = j*H > r
        if is_coverage:
            need(h == H, "coverage rule")
        else:
            need((scores[winner],h) == max((scores[c],gains[c]) for c in left), "score rule")
        for i in new:
            check_charge(t[i],z)
        drop = sum((mu*clipped[i][0]/E for i in new), ZERO)
        paid += int(is_coverage and drop > 0)
        crossing += int(is_coverage and B > 1 and B-drop < 1)
        sn, delta, credit = step(table,j,a,r,s,B,h,drop,is_coverage)
        strict += int(sn > s and u > 0)
        cost = a-sum((w[i] for i in new),ZERO) if is_coverage else ZERO
        need(cost >= 0, "monotone loss")
        X += cost
        dc = E*sum((D[i] for i in new), ZERO)
        need(cost+dc+delta-h/2 <= drop*k(z)-credit, "combined step")
        spent += drop*k(z)-credit
        s, B, r = sn, B-drop, r+h
        need(ell(1-r)*r >= E*max(ZERO,min(B,c-B))/5, "entire drop")
        total += scores[winner]
        unseen -= new
        left.remove(winner)
        j1 = j+1
        need(all(j1*len(unseen & groups[d]) < n for d in columns), "JR")
        need(a*(sum(sorted(scores,reverse=True)[:j1])-total) <= X, "fractional gain")
        need(X+E*sum(D) <= E, "uniform guarantee")
    need(not left and not unseen and r == 1 and B == 0, "ranking")
    need(spent <= budget and X+E*sum(D) <= HALF+Q(0,table)+spent, "total saving")
    return m, cover, strict, paid, crossing


def main():
    table = knots(12)
    budget, margin = constants(table)
    print("cap", budget, "margin", margin)
    points = {F(i,24) for i in range(25)} | {CUT-F(1,100000),CUT,CUT+F(1,100000),F(2)}
    for x in points:
        for j in range(25):
            check_charge(x/E,F(j,24))
    cases = [(6,3,1,0,0),(8,4,1,1,0),(9,4,1,1,1),(5,2,1,2,3),
             (12,6,1,2,1),(7,3,1,1,2),(7,4,1,0,0),(8,4,1,0,0),
             (9,3,0,0,0,1,0),(12,2,0,0,0,0,1),(19,1,0,0,0,0,5)]
    tests = [trace(*profile(*case),table,budget) for case in cases]
    size, cov, strict, paid, crossing = map(sum,zip(*tests))
    need(0 < crossing < paid < cov, "coverage drop types")
    need(0 < cov < size and strict > 0, "branch coverage")
    broken = list(table)
    d,q,b = broken[4]
    broken[4] = (d,q+F(1,100000),b)
    ballots, lottery = profile(*cases[0])
    failures = [(constants,(broken,)),(constants,(knots(8),)),
                (constants,(table,F(1,40))),(constants,(table,ZERO)),
                (trace,(ballots,lottery,table,budget,True)),
                (trace,(ballots,lottery[:-1]+[ONE],table,budget)),
                (trace,(ballots+[set()],lottery,table,budget)),
                (trace,(*profile(8,1,2,0,0),table,budget))]
    for fn,bad in failures:
        try:
            fn(*bad)
        except ValueError:
            continue
        raise RuntimeError("accepted negative control")
    print("PASS",len(points)*25,"charges",len(tests),"profiles",size,"prefixes",
          cov,"coverage steps",paid,"with drop",crossing,"across one",strict,"strict score steps before full coverage",
          len(failures),"negative controls")


if __name__ == "__main__":
    main()
