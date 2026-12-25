"""Exact binomial comparisons supplementing the analytic argument in SHIFT.md."""
import signal
from time import monotonic


def binomial_row(n):
    values = [1]
    for i in range(1, n + 1):
        values.append(values[-1]*(n-i+1)//i)
    return values


def packet(k, ell, x, y):
    left = binomial_row(k)
    right = binomial_row(ell)
    return sum(v * right[x*a//y+1] for a,v in enumerate(left))


def compare(k,m):
    n = 3*k+6+m
    d = 3 if m < 2 else 5
    y = d*k+1
    x = 2*y+d*d
    new = packet(k,2*k+4+m,x,y)
    old = packet(k+1,2*k+3+m,2*k+5,k+2)
    return n,new-old


def main():
    signal.alarm(25)
    start = monotonic()
    checked = 0
    for m in range(3):
        failures = []
        for k in range(2,512):
            n,gain = compare(k,m)
            if gain <= 0:
                failures.append(n)
            if n >= 168:
                assert gain > 0, (n,gain)
                checked += 1
        print("Residue",m, "last non-improvement for this choice of ratio:", max(failures))
    assert checked == 1541-168+1
    assert compare(11,0) == (39,33890076)
    # Rational inequalities used in the tail argument.
    assert 2*189*24 + 5*121*24 > 121*189
    assert 5**21 > 9*384*512*23*2**21
    print(f"Strict improvements at every n from 168 to 1541 ({checked} sizes)")
    print(f"All checks passed in {monotonic()-start:.2f}s")
    signal.alarm(0)


if __name__ == "__main__":
    main()
