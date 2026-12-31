"""Check the 32 exact bounds in section 5 of THREE.md.

Run python3 -IB three.py. Uses only Python's standard library.
"""

from fractions import Fraction as F


E = beta = F(3, 5)
c = F(2, 5)
b = c * beta
step = F(1, 32)
tail = F(1, 25000)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def reserve(C):
    """Integrate the two parts of the reserve using 13 rational moments."""
    V = E*C
    U = 1-V
    check(0 <= C <= 1 and U > 0, "reserve domain")
    total = F(0)
    for i in range(13):
        left = 2*(U**(2*i+2)/(2*i+2) - 2*U**(2*i+3)/(2*i+3)
                  + U**(2*i+4)/(2*i+4))
        right = V*(U**(i+1)/((i+1)*(i+2)) - U**(2*i+2)/(i+1)
                   + U**(2*i+3)/(i+2))
        check(min(left, right) >= 0, "moment sign")
        moment = beta**(i+2)*(left+right)
        total += moment if i < 12 else moment/c
    return total


def kernel(y):
    z = 1/(1+y)
    bump = max(F(0), z-c-b)**2/(4*b)
    direct = E*(F(1001, 1000)*max(F(0), z-c)+bump-c*min(y, 1)*z*z)
    reduced = E*(F(601, 1000)*z+c*z*z-F(1001, 1000)*c+bump)
    check(0 <= y <= 1 and 0 <= direct == reduced, "kernel identity")
    return direct


def bounds():
    check(step*32 == 1 and E*beta <= c and (1+c/E)*beta == 1, "parameters")
    check((1/E-1)*E/10000 == tail, "tail allowance")
    check(4*220*171 > 386**2 and (3+5*F(19, 20))*62**2 == 29791 < 30000,
          "coverage constants")
    heights = [kernel(i*step) for i in range(33)]
    running = F(0)
    result = []
    for j in range(32):
        running += step*(heights[j]+heights[j+1])/2
        result.append(c+reserve(j*step)+running+tail)
    return result


def verify(values, limit):
    check(len(values) == 32, "missing interval")
    check(all(isinstance(v, F) and 0 < v < limit for v in values), "interval fails")
    worst = max(values)
    check(values.index(worst) == 25 and values.count(worst) == 1, "maximum cell")
    check(F(59879, 100000) < worst < F(59880, 100000), "reported enclosure")


def run():
    values = bounds()
    limit = F(599, 1000)
    verify(values, limit)
    check(limit+F(3, 20000) < E, "approximate scores")
    for trial, bound, why in [
            (values[:-1], limit, "missing interval"),
            (values, F(59879, 100000), "interval fails"),
            (values[:25]+[limit]+values[26:], limit, "interval fails"),
            (list(reversed(values)), limit, "maximum cell"),
            (values[:-1]+[F(1, 2)], limit, None)]:
        try:
            verify(trial, bound)
        except ValueError as exc:
            check(str(exc) == why, "wrong rejection")
        else:
            check(why is None, "negative control accepted")
    print("PASS 32 intervals, 4 negative controls, 1 positive control")
    print("unique maximum at j=25, strictly between 59879/100000 and 59880/100000")
    print("floor of 10^12 times maximum", (10**12 * max(values)) // 1)


if __name__ == "__main__":
    run()
