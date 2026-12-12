"""Integer enclosures for the critical direction of two exponential maxima."""
from functools import lru_cache
from math import factorial
import json

S = 10**30
C0, C1 = 10660*S//1000, 10664*S//1000
X0, X1 = 6*S, 675*S//100
B0, B1 = 265*S//100, 29*S//10
P, Q = 6328*S//1000, 2766*S//1000


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def up(n, d=S):
    return -(-n//d)


@lru_cache(maxsize=100000)
def data(x):
    # All coordinates and bounds in units of 1/S. The first two entries bound exp.
    check(0 <= x <= 135*S, "exp range")
    if x == 0:
        return S, S, S, S, S, S, S//2, S//2
    l = h = S
    for j in range(29, 0, -1):
        den = 256*S*j
        l, h = S + x*l//den, S + up(x*h, den)
    h += up(2*S, factorial(30))
    for _ in range(8):
        l, h = l*l//S, up(h*h)
    # Near zero avoid cancellation. The integral defining F gives 1 <= F <= exp.
    # Also 1/F >= exp(-z) >= 1-z and 0 <= (log F)'' <= 1/4.
    if x <= S//10**9:
        return l, h, S, h, S-x, S, S//2, S//2 + up(x, 4)
    fl, fh = (l-S)*S//x, up((h-S)*S, x)
    ul, uh = S*S//fh, up(S*S, fl)
    dl, dh = S+(ul-S)*S//x, S+up((uh-S)*S, x)
    check(0 < fl <= fh and 0 <= ul <= uh and 0 < dl <= dh <= S, "bad bounds")
    return l, h, fl, fh, ul, uh, dl, dh


def exterior(x, X, b, B):
    # Lower bound for N and upper bound for D, using monotonicity of F(x+b)/F(x).
    a, y = data(x), data(x+b)
    r = y[2]*S//a[3]
    if X is None:
        u, v, g = 0, 0, S
        inv = S*S//data(B)[1]
    else:
        A, Y = data(X), data(X+B)
        u, v, g = A[4], Y[4], Y[7]
        inv = A[2]*S//Y[3]
    n = S + r + a[6]*(b+2*v)//S
    d = up(g*max(B-2*u, 0))-S-inv
    return n*S > C1*d


def outside():
    xs = [0, S, 2*S, 4*S, 5*S, X0, X1, 8*S, 16*S, 32*S, 64*S, 128*S, None]
    bs = [S, B0, B1, 7*S]
    count = depth = 0
    for x, X in zip(xs, xs[1:]):
        for b, B in zip(bs, bs[1:]):
            if x == X0 and b == B0:
                continue
            todo = [(x, X, b, B, 0)]
            while todo:
                a, A, t, T, j = todo.pop()
                if exterior(a, A, t, T):
                    count += 1
                    depth = max(j, depth)
                    continue
                check(j < 40, ("outside unresolved", a, A, t, T))
                if A is None or (A-a)*S < (T-t)*(a+S):
                    m = (t+T)//2
                    check(t < m < T, "b split")
                    todo.extend(((a, A, t, m, j+1), (a, A, m, T, j+1)))
                else:
                    m = (a+A)//2
                    check(a < m < A, "x split")
                    todo.extend(((a, m, t, T, j+1), (m, A, t, T, j+1)))
    return count, depth


class I:
    """Closed interval with scaled integer endpoints."""
    def __init__(self, a, b=None):
        self.l = a
        self.h = a if b is None else b
        check(self.l <= self.h, "reversed interval")

    def __add__(self, y):
        y = as_i(y)
        return I(self.l+y.l, self.h+y.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        y = as_i(y)
        z = [self.l*y.l, self.l*y.h, self.h*y.l, self.h*y.h]
        return I(min(z)//S, up(max(z)))

    __rmul__ = __mul__

    def inv(self):
        check(self.l > 0, "reciprocal sign")
        return I(S*S//self.h, up(S*S, self.l))


def as_i(x):
    return I(x*S) if type(x) is int else x


def values(x, X):
    a, A = data(x), data(X)
    u, d = I(A[4], a[5]), I(a[6], A[7])
    inv = I(x, X).inv()
    r = u*inv
    dp = inv*inv-r*(1+r)
    dpp = -2*inv*inv*inv+r*(1+r)*(1+2*r)
    return u, d, dp, dpp


def bounds(x, X, b, B, c):
    t = I(b, B)
    u, d, dp, dpp = values(x, X)
    v, g, gp, gpp = values(x+b, X+B)
    R = I(data(x+b)[2]*S//data(x)[3], up(data(X+B)[3]*S, data(X)[2]))
    U, V = -d*u, -g*v
    U2, V2 = (d*d-dp)*u, (g*g-gp)*v
    j, k = R+c*R.inv(), R-c*R.inv()
    h = g-d
    D = g*(t-2*u)-1-R.inv()
    L = 1+c+j+t*(d-c*g)+2*d*v+2*c*g*u
    dx = k*h+t*(dp-c*gp)+2*(dp*v+d*V)+2*c*(gp*u+g*U)
    db = k*g+d-c*g-c*t*gp+2*d*V+2*c*gp*u
    xx = (j*h*h+k*(gp-dp)+t*(dpp-c*gpp)
          +2*(dpp*v+2*dp*V+d*V2)+2*c*(gpp*u+2*gp*U+g*U2))
    xb = (j*h*g+k*gp+dp-c*gp-c*t*gpp
          +2*(dp*V+d*V2)+2*c*(gpp*u+gp*U))
    bb = j*g*g+k*gp-c*(2*gp+t*gpp)+2*d*V2+2*c*gpp*u
    return D, L, dx, db, xx, xb, bb


def interior():
    todo = [(X0, X1, B0, B1, 0)]
    count = depth = 0
    while todo:
        x, X, b, B, j = todo.pop()
        D, _, _, _, xx, xb, bb = bounds(x, X, b, B, I(C0, C1))
        if D.l > 0 and xx.l > 0 and (xx*bb-xb*xb).l > 0:
            count += 1
            depth = max(depth, j)
            continue
        check(j < 15, ("Hessian unresolved", x, X, b, B, xx.l, xb.h, bb.l))
        a, t = (x+X)//2, (b+B)//2
        check(x < a < X and b < t < B, "interior split")
        todo.extend((r, s, w, z, j+1) for r, s in ((x, a), (a, X))
                    for w, z in ((b, t), (t, B)))
    return count, depth


def main():
    check(X0<P<X1 and B0<Q<B1, "test point")
    _, L, dx, db, *_ = bounds(P, P, Q, Q, I(C0))
    tangent = L + dx*I(X0-P, X1-P) + db*I(B0-Q, B1-Q)
    check(tangent.l > 0, ("lower slope", tangent.l))
    val = bounds(P, P, Q, Q, I(C1))[1]
    check(val.h < 0, ("upper slope", val.h))
    print(json.dumps(dict(interior=interior(), exterior=outside(), scale=S,
                          lower_tangent=tangent.l, upper_value=val.h,
                          range_scaled=[C0, C1]), sort_keys=True))


if __name__ == "__main__":
    main()
