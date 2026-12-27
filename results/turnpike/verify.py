"""Compare the stopping recursion to unrestricted exact scheduling DP.

State coordinates count jobs at each remaining test length, then each
known residual. Values are total idle units scaled by den**untested.
No turnpike or holding rule is imposed on the direct Bellman calculation.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def model(m, a, k, long, den, counts, slack=2):
    short = den - long
    H = a * k * (m - 1) + 1
    F = lambda ell: H + 3 * m * (m - ell)
    band = lambda ell: F(ell) - 2 * m
    actions = {
        size: tuple(tuple(part.count(i) for i in range(a + k))
                    for part in combinations_with_replacement(range(a + k), size))
        for size in range(1, m + 1)}
    branches = {
        t: tuple(comb(t, i) * long**i * short**(t-i) for i in range(t + 1))
        for t in range(m + 1)}
    lat = (0,)*(a-1) + (m,) + (0,)*k

    def cost(state, action):
        tests = action[0]
        nxt = [u-v for u, v in zip(state, action)]
        for i in range(1, a + k):
            if i != a:
                nxt[i-1] += action[i]
        result = (m-sum(action))*den**sum(state[:a])
        d = nxt[-1]
        for ell, weight in enumerate(branches[tests]):
            nxt[-1] = d+ell
            result += weight*bellman(tuple(nxt))
        return result

    @lru_cache(None)
    def bellman(state):
        n = sum(state)
        if not n:
            return 0
        return min(cost(state, act) for act in actions[min(m, n)]
                   if all(v <= u for v, u in zip(act, state)))

    @lru_cache(None)
    def relaxed(n, ell, known, sigma):
        initial = sum((j+1)*c for j, c in enumerate(known))
        if ell >= m:
            return sum(comb(n,i)*long**i*short**(n-i)*
                       ((-initial - k*(ell+i) - sigma) % m)
                       for i in range(n+1))
        b = band(ell)
        check(n >= b, n, b)
        results = []
        if n > b:
            results.append(short*relaxed(n-1,ell,known,sigma)
                           + long*relaxed(n-1,ell+1,known,sigma))
        if n < b + m:
            known_now = known[:-1]+(known[-1]+ell,)
            full = []
            reduced = []
            for v in combinations_with_replacement(range(1, a+1), n):
                if sum(v) % m != sigma:
                    continue
                state = tuple(v.count(i) for i in range(1,a+1)) + known_now
                val = bellman(state)
                full.append(val)
                if n - state[a-1] < m:
                    reduced.append(val)
            check(min(full) == min(reduced), n, ell, sigma, known)
            counts['reserve reductions'] += 1
            results.append(min(full))
        return min(results)

    starts = [(0,)*k, (0,)*(k-1)+(1,)]
    if k >= 2:
        starts.append((1,)+(0,)*(k-1))
    for fresh in range(F(0), F(0)+slack):
        for older in ((), (1,), (a-1,1), (1,1,1)):
            u = tuple(older.count(i) for i in range(1, a)) + (fresh,)
            for known in starts:
                state = u + known
                n = sum(u)
                residue = sum((i+1)*v for i,v in enumerate(u)) % m
                exact = bellman(state)
                actual_lat = cost(state, lat)
                prediction = relaxed(n, 0, known, residue)
                check(exact == actual_lat == prediction, m,a,k,long,den,state,
                      exact,actual_lat,prediction)
                counts['threshold comparisons'] += 1
    def avoidable(state):
        u = sum((i+1)*t for i,t in enumerate(state[:a]))
        d = sum((i+1)*t for i,t in enumerate(state[a:]))
        n = sum(state[:a])
        rounding = sum(comb(n,i)*long**i*short**(n-i)*
                       ((-u-d-k*i) % m) for i in range(n+1))
        extra = bellman(state) - rounding
        check(extra >= 0, state, extra)
        return extra

    # Each value below is scaled by the same factor m and by den**n.
    size = F(0)+m
    coeff = {}
    for rho in range(m):
        t = (a*size + rho) % m
        for ell in range(m):
            state = (0,)*(a-2)+(t,size-t)+(0,)*(k-1)+(ell,)
            extra = avoidable(state)
            s = ((m-ell)*k+rho) // m
            perfect = (m-ell-1)*k+rho < m and ell*s <= rho
            check((extra == 0) == perfect, m,a,k,ell,rho,extra,perfect)
            coeff[ell,rho] = extra
            counts['zero coefficients' if perfect else 'positive coefficients'] += 1
    for h in range(m+2):
        n = size+h
        rho = (-a*n) % m
        state = (0,)*(a-1)+(n,)+(0,)*k
        ans = sum(comb(h,i)*long**i*short**(h-i)*coeff[i,rho]
                  for i in range(min(h+1,m)))
        check(avoidable(state) == ans, m,a,k,n,ans,avoidable(state))
        counts['finite formulas'] += 1
    states = bellman.cache_info().currsize
    counts['unrestricted Bellman states'] += states
    print(f'm={m} a={a} b={a+k} long={long}/{den}, cutoff {F(0)}, {states} states')
    relaxed.cache_clear()
    bellman.cache_clear()


def main():
    counts = Counter()
    for args in ((2,2,1,1,2),(2,2,2,1,5),(2,2,2,4,5),(2,3,1,2,3),(3,2,1,2,5)):
        model(*args, counts)
    for name, n in sorted(counts.items()):
        print(f'{name}: {n}')
    print('PASS')


if __name__ == "__main__":
    main()
