"""Exact checks of the inequalities and the degree vector for order ten."""

from fractions import Fraction as Q
from math import comb


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def check():
    r = Q(1130, 6707)
    a, low, A = 50+r, 430-r, 530+r
    H = 202+r/5
    W = A+H
    C = low-a
    B = (4*a+5*A/2+W/3-low)/5
    P = (a+B)/2
    E, h, G, D, T = C-P, B-A/2, A+a-2*B, A+W/3-2*B, 3*B-A
    F, J = 3*C-A, 115
    M = 2*F-W
    N = 2*M-W
    target = Q(9710, 6707)
    require((1390-r)/960 == target, "vertex weight")
    require(Q(950,657) < target < Q(139,96), "earlier interval")
    for value, lo in zip((B,C,E,h,G,D,T,F,M,N,P), (268,379,220,2,44,238,274,608,485,238,159)):
        require(lo < value < lo+1, ("range", value, lo))

    require((low/2-a <= E and 2*P <= low and low-2*P == C-B and
             2*C-B < 492 and low-P <= 310 and low/2 <= 215 and low-120 <= 310),
            "lows")
    require(6*a+2*(G+D-h) == 2*low, "row")
    require(a+380 >= 310 and 3*a+570 >= 620, "short paths")

    # Independent table of possible ordinary cubic paths and low placements.
    tested = 0
    for m in range(1, 9):
        for left in range(2):
            for right in range(2):
                if (m in (1,2) and left+right == 2) or (m == 8 and left+right):
                    continue
                total = m*a
                for i in range(m):
                    prefix = max(i+1+left, m-i+right)
                    higher = 3-(i>0)-(i+1<m)-left*(i==0)-right*(i==m-1)
                    if m <= 4:
                        bill = 0 if prefix == 5 and higher == 2 else 190
                    elif 0 < i < m-1:
                        bill = 190 if prefix <= 6 else 0
                    elif prefix == 8:
                        bill = -275 if higher == 2 else -55
                    elif prefix == 7 and higher == 2:
                        bill = -6
                    else:
                        bill = 0
                    require(bill <= 190, (m,i,"ordinary"))
                    require(higher == 1 or prefix <= 4 or bill <= 0, (m,i,"unique"))
                    require(prefix < 7 or bill <= G, (m,i,"seven"))
                    require(prefix < 8 or bill <= -a, (m,i,"eight"))
                    total += higher*bill
                require(total >= 310*(left+right), (m,left,right,total))
                tested += 1

    require(5*H == 1010+r and 190 < H < 230 and A+400 >= 3*310, "higher")
    require(G+2*B < W and 3*190 < W, "special")
    require(4*310-5*H <= 230 and 3*310 <= 5*H, "five")
    for j in range(2,6):
        require(max(400*(5-j)+230*(j-2),310*(5-j)+230*(j-1)) <= 5*H+230,
                (j,"five transfers"))
    require(max(6*230, 5*310-60, 4*310+2*60) <= 1490+r, "six")
    require(max(7*230, 6*310) <= 480*7-1390+r and 480 > 310, "seven and above")
    require(2*B-2*h == A and 3*B-275 < A and 2*B+G-a == A, "isolated")
    require(2*B-6 < A and B+2*G < A, "pair")
    require(A-B-D > 4*h and 275+4*h < W, "small triangles")
    require((2*C-A)/2 <= J and 380+J <= A and 4*J <= A, "short shares")
    require(max(6*J,4*J+244) <= W, "adjacent peaks")
    require(max(2*275, G+2*275) < W and 3*(D+2*B-A) == W, "three ends")
    require(max(3*J,F+J,275+2*J) <= W and 492 <= F, "branch")
    require(F-190 >= 2*P and M > 2*P and N > P > 120, "discounts")
    require(max(620,310+2*J,3*J,N+380,N+310+J,N+2*J,2*N+190,2*N+J,
                3*N,M+2*J,M+215,M+N,M+N-240+190) <= W, "outside")
    require(4*M-2*W == 3*P, "central pair")
    # Count from the unlifted incidence data.
    rows, cycles, stars, big = 60, 15, 40, 400
    I, j = rows, 2*rows
    short = 2*(I+j+3*stars)
    paired = 3*big
    long = (24-3)*big
    hubs, spare = divmod(stars+6*big,5)
    require(spare == 0 and 3*hubs <= stars+4*big, "hubs")
    require(paired == 2*short and j == 8*cycles and 3*stars == 2*rows, "ports")
    counts = (2*rows+paired+long,6*rows+8*cycles+short+paired+long,
              I+j+4*stars+14*big,hubs)
    n = sum(counts)
    e, rem = divmod(sum(i*v for i,v in enumerate(counts,2)),2)
    require(rem == 0 and Q(e,n) == target, "density")
    print("ordinary path profiles", tested)
    print("degree counts", *counts)
    print("order", n, "edges", e, "missing pairs", comb(n,2)-e)
    print("density", target, "central residual", 4*M-2*W-3*P)


if __name__ == "__main__":
    check()
