"""Deterministic integer queue traces and rational integrals. No simulation."""
from fractions import Fraction as F
from itertools import product


def completions(v, x, arrivals):
    # Oldest to newest. Only initial customers' completions matter.
    stack = list(enumerate(v))
    if x:
        stack.append((-1, x))
    out = [None] * len(v)
    now = 0
    for at, size in list(arrivals) + [(None, 0)]:
        while stack and (at is None or now < at):
            who, left = stack.pop()
            if at is not None and now + left > at:
                stack.append((who, left - (at - now)))
                break
            now += left
            if who >= 0:
                out[who] = now
        now = at
        if size:
            stack.append((-1, size))
    return out


def queue(v, x, arrivals):
    delayed = completions(v, x, arrivals)
    original = completions(v, 0, arrivals)
    end0, end1 = sum(v), sum(v) + x
    cost = 0
    for at, size in arrivals:
        end0, end1 = max(at, end0), max(at, end1)
        cost += end1 - end0
        end0 += size
        end1 += size
    return [a - b for a, b in zip(delayed, original)], cost


def excursions(v, x, arrivals):
    roots = []
    work = end = 0
    for at, size in arrivals:
        if at >= end:
            roots.append([at - work, 0, 0])
            end = at
        roots[-1][1] += size
        roots[-1][2] += 1
        end += size
        work += size
    starts = [sum(v[i:]) for i in range(len(v))]
    delays = [x + sum(b for s, b, _ in roots if w < s <= w+x) for w in starts]
    cost = sum(max(0, min(x, sum(v)+x-s))*k for s, _, k in roots)
    return delays, cost


def trace_checks():
    tests = 0
    for marks in product([None, 0, 10, 30], repeat=4):
        # Distinct nonzero residues mod 10 exclude all completion/arrival ties.
        events = [(t, z) for t, z in zip([3, 16, 42, 69], marks) if z is not None]
        for counted in [True, False]:
            arrivals = [(t, z) for t, z in events if counted or z > 0]
            for v, x in product([(), (10,), (10, 20), (20, 10, 10),
                                 (10, 20, 10, 30)], [0, 10, 20, 50]):
                if not (queue(v, x, arrivals) == excursions(v, x, arrivals)):
                    raise AssertionError('Required: queue(v, x, arrivals) == excursions(v, x, arrivals)')
                tests += 1
    unequal = queue([10, 10], 10, [(15, 30)])
    if not (unequal == ([10, 40], 10)):
        raise AssertionError('Required: unequal == ([10, 40], 10)')
    print(f"Calendar queues vs. marked records: {tests} exact traces passed.")
    print("Unequal two-job delays and FCFS cost (ticks):", unequal)


def sweep(starts, x, tau, nu):
    # Integral of min(q,h/tau)^nu, with tau=0 meaning q^nu.
    if not starts:
        return F(0)
    v = max(starts)
    cuts = sorted(set([F(0), *starts, *(s+x for s in starts)]))
    result = F(0)
    for l, r in zip(cuts, cuts[1:]):
        q = sum(l >= s and r <= s+x for s in starts)
        if not q:
            continue
        if not tau or r <= v:
            cap = min(q, x/tau) if tau else q
            result += (r-l)*cap**nu
        else:
            def primitive(y):
                z = min(y, q*tau)
                return z**(nu+1)/((nu+1)*tau**nu) + (y-z)*q**nu
            result += primitive(v+x-l) - primitive(v+x-r)
    return result


def layers(starts, x, tau, nu):
    # At height t in (j-1,j), q >= j iff j consecutive windows overlap.
    if not starts:
        return F(0)
    end = max(starts) + x
    total = F(0)
    for j in range(1, len(starts)+1):
        low, high = F(j-1), min(F(j), x/tau) if tau else F(j)
        if high <= low:
            break
        def area(d):
            z = min(high, d/tau) if tau else high
            if z <= low:
                return F(0)
            return d*(z**nu-low**nu) - tau*nu*(z**(nu+1)-low**(nu+1))/(nu+1)
        right = F(0)
        for s, w in zip(starts, starts[j-1:]):
            l, r = max(right, w), s+x
            if l < r:
                total += area(end-l) - area(end-r)
                right = r
    return total


def geometry_checks():
    tests = 0
    for n in range(1, 6):
        for gaps in product([F(1,2), F(2)], repeat=n-1):
            starts = [F(1)]
            for gap in gaps:
                starts.append(starts[-1]+gap)
            for x, tau, nu in product(map(F, [0, 1, 2, 5]),
                                       [F(0), F(1,4), F(3,2), F(7)], [1, 2, 3]):
                val = sweep(starts, x, tau, nu)
                if not (val == layers(starts, x, tau, nu)):
                    raise AssertionError('Required: val == layers(starts, x, tau, nu)')
                if not tau:
                    # Second differences over consecutive spans, independent of sweep.
                    other = n*x
                    for i, l in enumerate(starts):
                        for k, r in enumerate(starts[i+1:], 1):
                            diff = (k+1)**nu - 2*k**nu + (k-1)**nu
                            other += diff*max(0, x-(r-l))
                    if not (val == other):
                        raise AssertionError('Required: val == other')
                tests += 1
    print(f"Sweep vs. height layers: {tests} exact integrals passed (including ties).")



def series_checks():
    # Cap a geometric count at four, use iid gaps 1 or 2. This checks the
    # finite-count identity underlying the stationary series by enumeration.
    rho, cap = F(1,2), 4
    weights = [rho**n * (1-rho if n < cap else 1) for n in range(cap+1)]
    if not (sum(weights) == 1):
        raise AssertionError('Required: sum(weights) == 1')
    lists = []
    for n in range(1,cap+1):
        for gaps in product([1,2], repeat=n-1):
            starts = [F(1)]
            for gap in gaps:
                starts.append(starts[-1]+gap)
            lists.append((weights[n]/(2**(n-1)), starts))
    tests = 0
    for x, tau, nu in product([F(1,2), F(5,2), F(6)],
                               [F(0), F(1,3), F(2), F(9)], [1,2,3]):
        direct = sum(prob*layers(starts,x,tau,nu) for prob,starts in lists)
        def primitive(j, y):
            if not tau:
                return j**nu*y
            z = min(y,tau*j)
            return z**(nu+1)/((nu+1)*tau**nu) + (y-z)*j**nu
        def moment(j):
            return sum(max(F(0),x-sum(gs)) for gs in
                       product([1,2],repeat=j))/2**j
        answer = F(0)
        for k in range(1,cap+1):
            def suffix(z):
                return sum(sign*(primitive(j,x)-primitive(j,min(z,x)))
                           for sign,j in [(1,k),(-1,k-1)])
            first = sum(suffix(sum(gs)) for gs in
                        product([1,2],repeat=k-1))/2**(k-1)
            excess = sum(weights[n]*(n-k) for n in range(k+1,cap+1))
            h = x/tau if tau else k
            increment = min(h,k)**nu-min(h,k-1)**nu
            answer += rho**k*first + excess*(moment(k-1)-moment(k))*increment
        if not (answer == direct):
            raise AssertionError('Required: answer == direct')
        tests += 1
    print(f"Renewal series vs. enumeration of capped geometric lists: {tests} passed.")


def coefficient_checks():
    # Positive component has support [2,infinity), mean 4, tail index 1 or 2.
    # All geometric integrals here are affine in positive x >= 2.
    mu, rho, lam, b = F(4), F(1,2), F(1,8), F(1,32)
    for nu in [1, 2]:
        C = (1-rho)**(-1-nu)
        for tau in [F(0), b/lam, b/(2*lam)]:
            answers = []
            for n in [2, 3]:
                starts = list(map(F, range(1, n+1)))
                future = lam*C*layers(starts, mu, tau, nu)
                full = (n/(1-rho))**nu + future
                # Independent decomposition into one core and 2(n-1) edge strips.
                core = n**nu*C*(1-lam*(n-1))
                edges = lam*C*(2*sum(j**nu for j in range(1,n))-tau*nu/(nu+1))
                if not (full == core + edges):
                    raise AssertionError('Required: full == core + edges')
                answers.append(full)
            print(f"nu={nu}, tau={tau}: n=2,3 and equiprobable mixture:",
                  *answers, sum(answers)/2)
        tau = b/lam
        # With two stationary jobs, equilibrium gap density is 1/mu on (0,2*tau).
        # Simpson is exact here on each polynomial piece of degree <= 3.
        def loss(d):
            starts = [F(1), 1+d]
            return sweep(starts, F(2), F(0), nu) - sweep(starts, F(2), tau, nu)
        def simpson(l, r):
            return (r-l)*(loss(l)+4*loss((l+r)/2)+loss(r))/6
        avg_loss = (simpson(F(0),tau)+simpson(tau,2*tau))/mu
        avg_loss += (1-2*tau/mu)*loss(2*tau)
        if not (avg_loss == tau * nu / (nu + 1) + (2 ** (nu + 2) - 1) * tau ** 2 * nu / (2 * mu * (nu + 2))):
            raise AssertionError('Required: avg_loss == tau * nu / (nu + 1) + (2 ** (nu + 2) - 1) * tau ** 2 * nu / (2 * mu * (nu + 2))')
        marginal = C*(2**nu-rho*(2**(nu-1)-1))
        print(f"Stationary M=2, nu={nu}: marginal and simultaneous:",
              marginal, marginal-lam*C*avg_loss)
    # M geometric with parameter rho and all gaps 1/n conditional on n.
    for n in range(1, 21):
        starts = [1+F(j,n) for j in range(n)]
        if not (sweep(starts, mu, F(0), 2) == n * n * mu - F(n * n - 1, 3)):
            raise AssertionError('Required: sweep(starts, mu, F(0), 2) == n * n * mu - F(n * n - 1, 3)')
    e2 = rho*(1+rho)/(1-rho)**2
    geometric = (23*e2+rho)/3
    if not (geometric == F(139, 6)):
        raise AssertionError('Required: geometric == F(139, 6)')
    print("Geometric M, gaps 1/n, nu=2, b=0:", geometric)
    print("Stationary geometric M, nu=1, b=0:", rho/(1-rho)**3)


if __name__ == "__main__":
    trace_checks()
    geometry_checks()
    series_checks()
    coefficient_checks()
