"""Exact scalar tests for the two large-triple estimates in BLOCKS.md."""
from fractions import Fraction as Q


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


U, N = Q(7, 4), 13
lo, mid, hi = Q(".80"), U / 2, Q(".93")
c, C = Q("1.88"), Q("1.285")
M, a = Q("1.132"), Q("1.025")
d, r = Q("1.05947"), Q("1.0344")

require(d**12 >= 2 and 3 * (3 / (2*d+1))**12 > c, "Holder coefficient")
require(r**12 >= Q(3, 2) and r < 2 and Q(3, 2)/(2-r)**12 - 1 < C,
        "triple loss coefficient")

def v(x):
    return U - 3*x/4

def cross(x):
    return 9*x/4 - 2*lo

def phi(x):
    return c*x**N + 4*v(x)**N - 4*cross(x)**N

def derivative(x):
    return N*(c*x**12 - 3*v(x)**12 - 9*cross(x)**12)


require(4*v(Q(".9"))**N - 4*cross(Q(".9"))**N - 3*(U-lo)**N > 8,
        "u at most .9")
require(M**N > 5 and 0 < cross(Q(".9")) < cross(M) < 1 and v(M) > 0,
        "ranges for powering")

for w in (lo, mid, hi):
    b = U-w
    small = C*w**N + min(b**N + 2*w**N, 3*b**N)
    large = C*w**N + b**N + min(w, b)**N + (Q(1, 4)+w/2)**N
    require(small < Q(".756"), "cost for u at most one")
    require(large < Q(".665"), "cost for u at least one")

require(c + 4 - Q(".756") - 4*cross(Q(1))**N > 5, "lower range")
require(1 < a < M and derivative(a) < 0 < derivative(M), "tangent slopes")
for x in (Q(1), M):
    require(phi(a) + derivative(a)*(x-a) > Q("5.674"), "tangent height")
require(Q("5.674") - Q(".665") > 5, "upper range")
print("All rational inequalities verified for the reduction to exponent 13.")


def high_triple():
    for N,t in [(13,1032),(14,102874)]:
        U,M,H=Q(7,4),Q(1132,1000),Q(93,100)
        c=Q(188,100)-Q(1285,1000)*Q(19,21)**N
        x=Q(t,1000 if N==13 else 100000)
        v=U-3*x/4
        val=c*x**N+4*v**N
        slope=N*(c*x**(N-1)-3*v**(N-1))
        lb=val+min(slope*(-x),slope*(M-x))-3*(U-H)**N-4*(9*M/4-2*H)**N
        target=5-3*Q(3,4)**N-4*Q(1,4)**N if N==13 else 5
        if not (M**13>5 and H<x<M and c>0 and 0<9*M/4-2*H<1 and lb>target):
            raise ArithmeticError((N,lb,target))
        print("exponent",N,"margin x 10^6 at least",int(10**6*(lb-target)))


if __name__ == "__main__":
    high_triple()
