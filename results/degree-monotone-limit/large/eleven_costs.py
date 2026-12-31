"""Check the order-eleven assignment with exact rational arithmetic."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement


def require(statement, label):
    if not statement:
        raise ArithmeticError(label)


def cubic_paths(a, L):
    # Independent finite regression. The proof handles unbounded q by counts.
    count = 0
    for q in range(10, 41):
        for m in range(1, q):
            for left in range(2):
                for right in range(2):
                    if m <= 2 and left + right == 2:
                        continue  # special Z or Y
                    if m == q - 1 and left + right:
                        continue
                    value = a*m
                    for i in range(m):
                        g = max(i+1+left, m-i+right)
                        h = 3-(i > 0)-(i+1 < m)-left*(i == 0)-right*(i == m-1)
                        require(1 <= h <= 3 and g < q, "degrees and prefixes")
                        if g == q-1 and h == 2:
                            price = -206
                        elif (g >= 5 and h >= 2) or g == q-1:
                            price = 0
                        elif g == q-2:
                            price = 38
                        else:
                            price = 170
                        require(price <= 170 and (g < q-2 or price <= 38), "prefix")
                        require(h == 1 or g < 5 or price <= 0, "multiple high inputs")
                        value += h*price
                    require(value > 314*(left+right), (q, m, left, right, value))
                    count += 1
        m = q-3
        bills = [0 if g == q-1 else 38 if g == q-2 else 170
                 for g in (max(i+3, m-i+2) for i in range(m))]
        require(m*a+sum(bills) > 2*L and bills.count(38) == 2, "row")
    return count


def check():
    target, r = Q(935, 644), Q(-610, 161)
    a, L, A, H = 50+r, 430-r, 530+r, 202+r/5
    W, C, B = A+H, L-a, 244
    P = (a+B)/2
    E, F, S = C-P, 3*C-A, 2*C-A
    M = 2*F-W
    N = 2*M-W
    require((1390-r)/960 == target == Q(60*14+95, 41*14+70), "weights")
    require(Q(425, 293) < target < Q(16, 11), "comparison")
    for value, lo in zip((a, L, A, H, W, C, P, E, F, S, M, N),
                         (46,433,526,201,727,387,145,242,636,248,545,363)):
        require(lo < value < lo+1, ("range", value, lo))
    require(L-2*P == C-B and min(L/2,P) > 120 and L-120 < 314, "payments")
    require(L-P < 289 and L/2 < 217 and L/2-a < E < B, "direct")
    require(2*C-B < 532 and (C+B)/2 < min(316,C-71), "shares")
    require(7*a+2*38+3*170 > 2*L, "row")
    require(a+340 > 314 and 3*a+3*170 > 628, "short")
    require(5*a+510 > 628 and 8*a+510 > 726 and 9*a+850 > 824, "long")
    count = cubic_paths(a,L)
    require(5*H == 1010+r and A+350 > 3*289 and max(38+2*B,510) < W,
            "special")
    require(5*H > 1005 and 4*289-5*H < 151 and 3*289 < 5*H, "five")
    for j in range(2,6):
        price = 350*(5-j)+151*(j-1)
        require(price <= 1201 and price-5*H < 196, ("five", j))
    require(max(202*6,289*5) < 1490+r and 480 > max(202,289), "higher")
    require(max(3*B-206,2*B+38) < A and 3*B-A < 206, "isolated")
    require(2*B < A and max(S/2, F+S-W) < 159, "short")
    require(F+(S-71)/2 < W and max(C+S/2,316+159,3*159) < A, "split")
    require(max(206+2*B,38+2*B,2*B+159,3*159,532+159) < W, "nonpeaks")
    require(max(170,170+2*B-A) == 170 and 170+2*B-A < 132, "long entrance")
    require(min(M,F-170) > N and C-B > 140 and min(M,N) > 280, "savings")
    require(max(2*289,289+2*159,3*159,N+340,N+289,N+2*159,
                2*N-280+170,M+170,M+159,3*N-420,2*S+159) < W, "remaining")
    D = 2*C-B
    require(3*289-A < 341 < D == Q(85516,161), "branch slots")
    require(2*D-W == Q(53912,161) and 2*D-W+L-P == Q(100390,161) < W,
            "direct bill beside a branch")
    require(2*N == W, "center")
    slots = (Q(B),(B+C)/2,C,L/2-a,E,L-P,L/2)
    require(tuple(322*x for x in slots) == (78568,101684,124800,54960,78076,92956,69840),
            "equality slots")
    require(322*A == 169440 and all(x+y != A for x,y in combinations_with_replacement(slots,2)),
            "two-slot equality")
    require(2*L-P < 723 < W < 2*(L-P)+L/2 and F+S/2 > W, "strict bills")
    print("ordinary path profiles", count, "rows", 31)
    print("density", target, "central residual", 2*N-W)


def finite():
    # Payment in units of 11d-32, at maximum degree four.
    budget = {"4":3, "Z":2, "Y":4, "M":6, "Q":8, "T":7, "other":10}
    length = {"4":0, "Z":1, "Y":2, "M":3, "Q":4, "T":1}
    table = {}
    for u,v in combinations_with_replacement(budget, 2):
        if u == v == "4":
            continue
        cost = 10-budget[u]-budget[v]
        if cost > 0:
            table[u+v] = cost, 9-2-length[u]-length[v]
    require(table == {"4Z":(5,6), "4Y":(3,5), "4M":(1,4),
                      "ZZ":(6,5), "ZY":(4,4), "ZT":(1,5),
                      "ZM":(2,3), "YY":(2,3)}, "finite bills")
    require(3*Q(1,2) < 3 and max(6+3,6+2*1,Q(1,2)+2*3) <= 9, "shares")
    for num,den,n in ((455,316,42),(9710,6707,48),(935,644,52)):
        require(den*(3*n-5) > 2*num*n and Q(16,11) > Q(num,den), "finite")
    print("maximum degree four", Q(16,11), "positive cases", len(table))


if __name__ == "__main__":
    check()
    finite()
