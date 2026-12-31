"""Exact finite checks for (6) and the pairwise law in section 4.

Run with python -IB verify.py or python -IBO verify.py.
These checks do not establish the asymptotic comparisons or the theorem.
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def rounded(mean):
    lo = mean.numerator // mean.denominator
    u = mean - lo
    return {lo: 1 - u, **({lo + 1: u} if u else {})}


def moments(law):
    return tuple(sum((mass * k**j for k, mass in law.items()), F(0))
                 for j in range(3))


def valid(law):
    require(all(mass >= 0 for mass in law.values()), "negative mass")
    require(sum(law.values()) == 1, "total mass")


def binomial(m, q):
    return {k: comb(m, k) * q**k * (1 - q)**(m - k)
            for k in range(m + 1)}


def count_law(m, q):
    law = {j: m * (1 - q) * mass / (m - j)
           for j, mass in rounded((m - 1) * q).items()}
    law[m] = 1 - sum(law.values())
    return law


def check_count(m, q):
    law = count_law(m, q)
    valid(law)
    _, first, second = moments(law)
    require(first == m * q, "(6) first moment")
    require(second - first == m * (m - 1) * q*q,
            "(6) factorial second moment")
    require(second - first*first == m * q * (1 - q), "(6) variance")
    require(sum(mass * (m - j) for j, mass in law.items())
            == m * (1 - q), "(6) missing count")
    require(sum(mass * j * (m - j) for j, mass in law.items())
            == m * (m - 1) * q * (1 - q), "(6) mixed moment")


def parameters(k, r, m, q):
    n = r*k + m
    require(k >= 2 and m >= k and r >= 1 and 0 < q < 1,
            "finite mixture domain")
    require(k >= n*q, "empty branch condition")
    ts = {}
    for s in (k, m):
        u = s*q - (s*q).numerator // (s*q).denominator
        ts[s] = u * (1 - u) / (s*q*(1 - q))
    xi = max(ts.values())
    require(0 <= xi < 1, "variance mixture domain")
    lambdas = {s: (xi - t) / (1 - t) for s, t in ts.items()}
    b = (1 - xi) / (k - xi)
    w = b*q*(1 - q)
    branches = [1 - b] + [w]*r + [w*m/k, b*q*q,
                   b*(1 - q*q) - w*n/k]
    valid(dict(enumerate(branches)))
    return xi, lambdas, b, w, branches


def check_mixture(k, r, m, q):
    xi, lambdas, b, w, branches = parameters(k, r, m, q)
    require(b*(k - 1) == (1 - b)*(1 - xi), "cancellation")
    require(branches[-1] == b*(1 - q)*(1 + q - q*(r*k + m)/k),
            "empty branch factorization")
    for s in (k, m):
        lam = lambdas[s]
        require(0 <= lam <= 1, "binomial mixture weight")
        _, a, a2 = moments(rounded(s*q))
        mean = (1 - lam)*a + lam*s*q
        second = (1 - lam)*a2 + lam*(s*q*(1 - q) + (s*q)**2)
        require(mean == s*q, "main count mean")
        require(second - mean**2 == xi*s*q*(1 - q),
                "main count variance")
        pair = (second - mean) / (s*(s - 1))
        require(pair == q*q - (1 - xi)*q*(1 - q)/(s - 1),
                "main within-group pair")
        total_pair = (1 - b)*pair + w*(k - 1)/(s - 1) + b*q*q
        require(total_pair == q*q, "mixture within-group pair")
    require((1 - b)*q + w + b*q*q == q, "mixture marginal")
    cross = (1 - b)*q*q + b*q*q
    require(cross == q*q, "mixture cross-group pair")
    ratios = (F(0), F(1, 3), F(1, 2), F(3, 4), F(1))
    for a in ratios:
        require(((1 - b)*q + w + b*q*q)*a == q*a,
                "asymmetric thinning marginal")
        for c in ratios:
            require(total_pair*a*c == (q*a)*(q*c), "thinned within pair")
            require(cross*a*c == (q*a)*(q*c), "thinned cross pair")


def uniform_subsets(indices, law):
    out = {}
    for size, mass in law.items():
        for subset in combinations(indices, size):
            mask = sum(1 << i for i in subset)
            out[mask] = mass / comb(len(indices), size)
    return out


def add(out, mask, mass):
    out[mask] = out.get(mask, F(0)) + mass


def independent_union(left, right):
    out = {}
    for a, pa in left.items():
        for b, pb in right.items():
            add(out, a | b, pa*pb)
    return out


def thin(law, ratios):
    out = {}
    for mask, mass in law.items():
        branch = {0: mass}
        for i, ratio in enumerate(ratios):
            if mask & (1 << i):
                next_branch = {}
                for a, pa in branch.items():
                    add(next_branch, a, pa*(1 - ratio))
                    add(next_branch, a | (1 << i), pa*ratio)
                branch = next_branch
        for a, pa in branch.items():
            add(out, a, pa)
    return out


def check_distribution(law, marginals):
    valid(law)
    for i, p in enumerate(marginals):
        require(sum(mass for mask, mass in law.items() if mask & (1 << i))
                == p, "direct marginal")
        for j in range(i):
            bits = (1 << i) | (1 << j)
            require(sum(mass for mask, mass in law.items()
                        if mask & bits == bits) == p*marginals[j],
                    "direct pair")


def direct_mixture(k, r, m, q):
    _, lambdas, b, w, branches = parameters(k, r, m, q)
    groups = [tuple(range(j*k, (j + 1)*k)) for j in range(r)]
    groups.append(tuple(range(r*k, r*k + m)))
    main = {0: F(1)}
    for group in groups:
        s = len(group)
        counts = {}
        for count, mass in rounded(s*q).items():
            add(counts, count, (1 - lambdas[s])*mass)
        for count, mass in binomial(s, q).items():
            add(counts, count, lambdas[s]*mass)
        main = independent_union(main, uniform_subsets(group, counts))
    law = {mask: (1 - b)*mass for mask, mass in main.items()}
    for group in groups[:-1]:
        add(law, sum(1 << i for i in group), w)
    for mask, mass in uniform_subsets(groups[-1], {k: F(1)}).items():
        add(law, mask, w*m/k*mass)
    n = r*k + m
    add(law, (1 << n) - 1, b*q*q)
    add(law, 0, branches[-1])
    check_distribution(law, [q]*n)
    ratios = [F(0), F(1), F(1, 3), F(3, 4), F(1, 2), F(2, 3), F(4, 5)][:n]
    law = thin(law, ratios)
    # An independent product coordinate tests every cross-group pair with E.
    law = independent_union(law, {0: F(3, 5), 1 << n: F(2, 5)})
    check_distribution(law, [q*a for a in ratios] + [F(2, 5)])


def main():
    qs = sorted({F(a, d) for d in range(2, 11) for a in range(1, d)})
    count_cases = count_noninteger = 0
    for m in range(1, 21):
        for q in qs:
            check_count(m, q)
            count_cases += 1
            count_noninteger += ((m - 1)*q).denominator != 1
    baseline_cases = 0
    for m in range(1, 9):
        for q in (F(1, 5), F(2, 5), F(1, 2), F(2, 3), F(4, 5)):
            law = binomial(m, q)
            y = binomial(m - 1, q)
            for j in range(m):
                require(m*(1 - q)*y[j]/(m - j) == law[j],
                        "binomial version of (6)")
            baseline_cases += 1
    mixture_cases = mixture_noninteger = prescribed_cases = 0
    for k in range(2, 9):
        for r in range(1, 4):
            for m in (k, k + 1, k + 3):
                for q in qs:
                    if (r*k + m)*q <= k:
                        check_mixture(k, r, m, q)
                        mixture_cases += 1
                        mixture_noninteger += (k*q).denominator != 1 or (m*q).denominator != 1
    # The prescribed choice with delta=1/10, including a nonempty remainder.
    for n in (100, 121, 144, 200, 400):
        for q in (F(1, 10), F(1, 11), F(1, 12), F(1, 15), F(1, 20)):
            lower = max(n*q, 1/q)
            k = -(-lower.numerator // lower.denominator)
            r = n // (10*k)
            if r:
                check_mixture(k, r, n - r*k, q)
                prescribed_cases += 1
    direct_count_cases = 0
    for m in range(2, 6):
        for q in (F(1, 3), F(1, 2), F(3, 5)):
            ratios = [F(0), F(1), F(1, 3), F(3, 4), F(1, 2)][:m]
            law = uniform_subsets(tuple(range(m)), count_law(m, q))
            check_distribution(law, [q]*m)
            check_distribution(thin(law, ratios), [q*a for a in ratios])
            direct_count_cases += 1
    tiny = ((2, 1, 2, F(1, 3)), (2, 2, 2, F(1, 3)),
            (3, 1, 3, F(2, 5)), (3, 1, 4, F(2, 5)),
            (2, 1, 3, F(2, 5)))
    for case in tiny:
        direct_mixture(*case)
    print(f"PASS: (6)={count_cases} (noninteger={count_noninteger}); "
          f"binomial identities={baseline_cases}; mixture={mixture_cases} "
          f"(noninteger={mixture_noninteger}); prescribed={prescribed_cases}; "
          f"direct counts={direct_count_cases}; direct mixtures={len(tiny)}")
    print("Exact finite moments and tiny distributions only; no asymptotic or payoff proof.")


if __name__ == "__main__":
    main()
