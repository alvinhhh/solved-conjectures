"""Check labelled coalitions, paired subsets and the sharp family using integers."""

from math import comb, factorial


def partitions(total, least=1):
    if not total:
        yield ()
        return
    for first in range(least, total + 1):
        for tail in partitions(total - first, first):
            yield (first,) + tail


def labelled_totals(marked, m, scale):
    """Count each labelled coalition for every quota at which it is minimal."""
    weights = marked + (1,) * m
    n = len(weights)
    quotas = sum(weights) + 1
    counts = [0] * quotas
    shares = [0] * quotas
    weight = [0] * (1 << n)
    lightest = [quotas] * (1 << n)
    marked_bits = (1 << len(marked)) - 1
    for mask in range(1, 1 << n):
        bit = mask & -mask
        previous = mask ^ bit
        voter = weights[bit.bit_length() - 1]
        weight[mask] = weight[previous] + voter
        lightest[mask] = min(lightest[previous], voter)
        share = (mask & marked_bits).bit_count() * (scale // mask.bit_count())
        # Deleting the lightest voter leaves the most weight behind.
        for quota in range(weight[mask] - lightest[mask] + 1, weight[mask] + 1):
            counts[quota] += 1
            shares[quota] += share
    return counts, shares


def grouped(marked, m, quota, scale):
    """Compute the grouped shares and check the inequality for each pair."""
    size = 1 << len(marked)
    mass = [0] * size
    units = [0] * size
    count = 0
    share = 0
    for mask in range(size):
        members = [w for i, w in enumerate(marked) if mask & (1 << i)]
        weight = sum(members)
        needed = max(0, quota - weight)
        if needed > m or any(weight + needed - w >= quota for w in members):
            continue
        ways = comb(m, needed)
        mass[mask] = ways * (scale // (len(members) + needed))
        units[mask] = needed * mass[mask]
        count += ways
        share += len(members) * mass[mask]

    case = (marked, m, quota)
    if count <= 0 or share + sum(units) != scale * count:
        raise ValueError("Invalid total", case)
    weight = sum(marked)
    d = m - weight
    pairs = 0
    if d > 0:
        for i in range(len(marked)):
            bit = 1 << i
            for mask in range(size):
                if mask & bit:
                    continue
                larger = mask | bit
                if d * mass[larger] > 2 * (units[mask] + units[larger]):
                    raise ValueError("Pair inequality failed", case, i, mask)
                pairs += 1
        if d * share > 2 * len(marked) * sum(units):
            raise ValueError("Summed inequality failed", case)
    if (m + weight) * share > 2 * weight * scale * count:
        raise ValueError("Power bound failed", case)
    return count, share, pairs


def main():
    games = coalitions = pairs = 0
    for weight in range(9):
        for marked in partitions(weight):
            for m in range(11):
                n = m + len(marked)
                if n > 12 or n == 0:
                    continue
                # Every possible coalition size divides n factorial.
                scale = factorial(n)
                counts, shares = labelled_totals(marked, m, scale)
                for quota in range(1, m + weight + 1):
                    count, share, checks = grouped(marked, m, quota, scale)
                    if (count, share) != (counts[quota], shares[quota]):
                        raise ValueError("Grouping mismatch", marked, m, quota)
                    games += 1
                    coalitions += count
                    pairs += checks

    # Example 5.1. Check larger instances without enumerating all unit subsets.
    for k in range(2, 129):
        scale = factorial(k)
        count, share, _ = grouped((k,), k - 1, k, scale)
        if (count, share) != (1, scale):
            raise ValueError("Sharp family failed", k)

    if (games, coalitions, pairs) != (6770, 510589, 19040):
        raise ValueError("Unexpected coverage", games, coalitions, pairs)
    print(f"{games} games, {coalitions} minimal coalition occurrences, "
          f"{pairs} subset pairs, 127 sharp family checks")


if __name__ == "__main__":
    main()
