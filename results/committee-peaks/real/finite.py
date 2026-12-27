"""Integer interval certificate for c = 1/4 and 0 <= x <= 4/5."""
from argparse import ArgumentParser
from functools import lru_cache
from math import comb

S = 1 << 64
TERMS = 22
MAX_DEPTH = 48
# 2 S (1/3)^(2 TERMS+1) / (1 - 1/9) < 1, even dropping the odd divisors.
if 9 * S >= 4 * 3 ** (2 * TERMS + 1):
    raise ArithmeticError("log series tail bound failed")
ERR = 6 * TERMS + 1


def reduced_log(n, d):
    """Return L with L <= S log(n/d) <= L + ERR for 1 <= n/d <= 2."""
    if not 0 < d <= n <= 2 * d:
        raise ValueError("ratio outside [1,2]")
    z = S * (n - d) // (n + d)
    power = z
    total = 0
    for j in range(1, 2 * TERMS, 2):
        total += power // j
        power = power * z // S
        power = power * z // S
    return 2 * total


LN2 = reduced_log(2, 1)


def log_bounds(n, d):
    """Outward integer bounds on S log(n/d), n >= d > 0."""
    if not 0 < d <= n:
        raise ValueError("log ratio below one or undefined")
    if n == d:
        return 0, 0
    e = n.bit_length() - d.bit_length()
    if (d << e) > n:
        e -= 1
    lo = e * LN2 + reduced_log(n, d << e)
    return lo, lo + (e + 1) * ERR


@lru_cache(maxsize=4096)
def w_upper(p, q):
    return log_bounds(q, q - p)[1]


def losses(m, bins, p, q, indices):
    """Upper bounds on S log(B_k/W_k(p/q)) for increasing positive k."""
    if not 0 <= 5 * p <= 4 * q or q <= 0:
        raise ValueError("bad endpoint")
    base = 4 * m * q
    t = 4 * m * p
    h_prev, h = 0, 1
    den = num = 1
    j = 0
    out = []
    for k in indices:
        while j < k:
            j += 1
            h_prev, h = h, t * (h + (j - 1) * (q - p) * h_prev)
            den *= base
            num = base * num + (bins[j] - bins[j - 1]) * h
        out.append((k, log_bounds(bins[k] * den, num)[1]))
    return out


def verify_m(m):
    half = m // 2
    bins = [comb(m, j) for j in range(half + 1)]
    central = log_bounds(bins[half], 1)[0]
    ks = range(1, half)
    lam = [log_bounds(m, m - k)[0] for k in range(half)]
    if min(lam[1:]) <= 0:
        raise ArithmeticError("insufficient precision for lambda")
    covered = [0] * half
    leaves = deepest = 0
    worst = None

    def visit(i, depth, active):
        # x in [4i/q, 4(i+1)/q]. Each active loss is at the left endpoint.
        nonlocal leaves, deepest, worst
        q = 5 << depth
        w = w_upper(4 * (i + 1), q)
        pending = []
        for k, loss in active:
            gap = central * lam[k] - (lam[k] + w) * loss
            if gap <= 0:
                pending.append((k, loss))
                continue
            covered[k] += 1 << (MAX_DEPTH - depth)
            leaves += 1
            deepest = max(deepest, depth)
            record = (gap // lam[k], m, k, i, depth)
            if worst is None or record < worst:
                worst = record
        if pending:
            if depth >= MAX_DEPTH:
                raise ArithmeticError(
                    f"unresolved m={m}, k={pending[0][0]}, i={i}, depth={depth}")
            visit(2 * i, depth + 1, pending)
            right = losses(m, bins, 4 * (2 * i + 1), 2 * q,
                           (k for k, _ in pending))
            visit(2 * i + 1, depth + 1, right)

    visit(0, 0, losses(m, bins, 0, 5, ks))
    if any(covered[k] != 1 << MAX_DEPTH for k in ks) or worst is None:
        raise ArithmeticError(f"incomplete coverage for m={m}")
    return len(ks), leaves, deepest, worst


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-m", type=int, default=158)
    end = parser.parse_args().max_m
    if end < 4 or end % 2:
        parser.error("--max-m must be even and at least 4")
    pairs = leaves = deepest = 0
    worst = None
    for m in range(4, end + 1, 2):
        n, count, depth, record = verify_m(m)
        pairs += n
        leaves += count
        deepest = max(deepest, depth)
        if worst is None or record < worst:
            worst = record
    if pairs != (end // 2) * (end // 2 - 1) // 2:
        raise ArithmeticError("wrong number of pairs")
    bound, m, k, i, depth = worst
    print(f"PASS even m=4..{end}, 1 <= k < m/2, 0 <= x <= 4/5")
    print(f"pairs={pairs} accepted_intervals={leaves} max_depth={deepest}")
    print(f"minimum rounded lower bound on log gap={bound}/{S}")
    print(f"attained by certificate at m={m} k={k} i={i} depth={depth}")


if __name__ == "__main__":
    main()
