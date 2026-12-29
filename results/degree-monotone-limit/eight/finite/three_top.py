"""Exact arithmetic checks for PROOF.md, independent of graph search."""
from itertools import product


def check(condition, details):
    if not condition:
        raise ValueError(details)


def budgets():
    orders = [n for n in range(34, 119) if (10*n+3) % 7 == 0]
    check(orders == list(range(34, 119, 7)), orders)
    for i, n in enumerate(orders):
        e = (10*n+3)//7
        check(12*(718*e-1025*n) == 3984+60*i, n)
    for j in range(1, 6):
        for r in range(j, 6):
            t = r-j
            balance = 3075+1233*r-1848*t
            if j >= 2:
                balance -= 1307*(5-r)+840*t
            if j >= 3:
                balance -= 920*j
            check(balance >= (1848 if j == 1 else 1176 if j == 2 else 1104), (j,r))
    check(2*(848+1540) == 4776 > 4704, "charged six")
    check(2*1848+4*384 > 4704, "adjacent fives")
    for b in range(1, 5):
        for t in range(5-b):
            for m in range(t+1):
                budget = 3081*b+1233*t
                floor = budget-2132*m-1188*(t-m)-1307*(4-b-t)
                check(floor == 4388*b+1352*t-944*m-5228, (b,t,m))
                if t == m:
                    check(budget-2132*m-431*(4-b-t) >= 384, (b,t))
                else:
                    check(floor >= 512 and floor+1188 >= 1700, (b,t,m))
                    if t-m >= 2:
                        check(floor >= 1864, (b,t,m))
                if b >= 2 and t:
                    check(floor >= 3956, (b,t,m))
            for l in range(5-b-t):
                budget = 3081*b+1233*(t+l)
                if not t:
                    check(budget-2154*l-431*(4-b-l) >= (4320 if b >= 2 else 318), (b,l))
                    continue
                floor = budget-4248*l-1188*t-3223*(4-b-t-l)
                check(floor == 6304*b+208*l+3268*t-12892, (b,t,l))
                if b >= 2 or t >= 3:
                    check(floor >= 2984, (b,t,l))
                if (b,t) == (1,2):
                    check(floor+1188 >= 1136, l)
    for a in range(1,5):
        for c in range(a//2+1):
            left = 4704-1872*a+1188*c
            if a == 1:
                check(left < 4404, left)
            elif (a,c) == (2,1):
                check(left < min(2*1136,2324), left)
            elif a >= 4:
                check(left < 0, left)
            else:
                check(left <= 960 < 1136, left)
    print("13 orders and local degree bounds passed")


def cubic():
    # Path order, indicators of low entrances at the ends. For a singleton
    # only the total number of entrances matters. Compute every input order.
    allowed = {}
    def add(name, n, lows, orders):
        high = len(orders)
        raw2 = 2*(624*n+1233*high-1842*lows-1293*orders.count(6))-1827*lows
        cost2 = raw2+431*lows+2*sum(431 if g<5 else 401 if g==5 else 0 for g in orders)
        if cost2 <= 2*4704:
            allowed[name] = (raw2, cost2, tuple(orders))
    for i in (0,1):
        add((1,i),1,i,[1+i]*(3-i))
    for n in range(2,7):
        for left,right in ((0,0),(0,1),(1,1)):
            if n == 2 and left == right == 1 or n == 6 and right:
                continue
            orders = []
            for j in range(n):
                order = max(j+1+left,n-j+right)
                orders.extend([order]*(1+int(j==0 and not left)+int(j==n-1 and not right)))
            add((n,left+right),n,left+right,orders)
    for n in range(3,7):
        add(("cycle",n),n,0,[n]*n)
    check(allowed == {
        (1,1):(669,2824,(2,2)), (2,1):(4383,7400,(3,3,2)),
        (3,2):(120,3568,(4,3,4)), (4,2):(3834,8024,(5,4,4,5)),
        (5,2):(2376,5704,(6,5,4,5,6)), ("cycle",6):(6768,6768,(6,)*6)
    }, allowed)
    check(2852+615+1724 == 5191 > 4704, "direct low")
    print("Cubic balances and simultaneous allowances passed")


def six():
    # Check the affine identity on a basis for each choice of S.
    for S in (0,1):
        M = 3-2*S
        for i in range(-1,11):
            R,J,b,T,h,P,F,q,Dp,Ds,u = [int(i==j) for j in range(11)]
            Q = 3*J-4*b-3*T+q+h-u
            Y = 3*M+F-q+u
            Z = Q+9*M-3*h-F-Dp+12*S+2*P-Ds
            d = Y+2*(3*S-P)+Ds+2*T-2*Q
            n2x2 = 4*R+2*Z+Y+2*T+Dp+Ds
            n3 = 4*R+Z+Y+3*T
            n4 = R-b+J+6*M-h+7*S+P
            weight = -6*307*n2x2+12*(52*n3+411*n4+1129)
            rhs = 2460+60*(R-J)+1724*b+1784*T+2584*h+1008*S+208*P
            rhs += 1144*F+252*q+1218*Dp+520*Ds+698*d-252*u
            check(weight == rhs, (S,i,weight,rhs))
            check((d-F+2*P-Ds-8*(b+T)+2*h)%3 == 0,(S,i))
    # Independently minimize the relaxation after dropping the term 60v.
    best = 10**9
    for S,b,T,h,F,Dp in product(range(2),repeat=6):
        M = 3-2*S
        for P,Ds,q,d in product(range(3*S+1),range(4*S+1),range(T+1),range(6)):
            base = 1724*b+1784*T+2080*h+1008*S+208*P+1144*F+252*q+1218*Dp+520*Ds+446*d
            for u in range(d+2*h+1):
                if (Dp+Ds)%2 or (3*M+F-q+u)%2 or (d-Dp)%2:
                    continue
                if (d-F+2*P-Ds-8*(b+T)+2*h)%3:
                    continue
                best = min(best, base+252*(d+2*h-u))
    check(best > 2244, best)
    print("Six identity and parity exclusion passed (no survivor through 2244)")


if __name__ == "__main__":
    budgets()
    cubic()
    six()
