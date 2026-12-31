"""Compute the eccentricity vector of the switched graph by a distance matrix."""


def adjacent(x, y):
    if x == y:
        return False
    if x > y:
        x, y = y, x
    if (x, y) in ((0, 1), (3, 33)):
        return False
    if (x, y) in ((0, 3), (1, 33)):
        return True
    i, j = divmod(x, 5)
    k, t = divmod(y, 5)
    if i < 5 <= k:
        return (t - j - i * (k - 5)) % 5 == 0
    return i == k and (t - j) % 5 in ((1, 4) if k < 5 else (2, 3))


def check():
    # A_ij has index 5i+j. B_ij has index 25+5i+j.
    vertices = range(50)
    dist = [[0 if x == y else 1 if adjacent(x, y) else 51
             for y in vertices] for x in vertices]
    if any(row.count(1) != 7 for row in dist):
        raise ValueError("wrong vertex degree")
    for k in vertices:
        for row in dist:
            via = row[k]
            for j in vertices:
                row[j] = min(row[j], via + dist[k][j])
    ecc = [max(row) for row in dist]
    outer = [i for i, value in enumerate(ecc) if value == 3]
    if ecc.count(2) != 28 or outer != [
            0, 1, 3, 4, 7, 11, 15, 24, 25, 26, 28, 31, 33,
            35, 36, 38, 40, 41, 43, 45, 46, 48]:
        raise ValueError(ecc)
    print("Distance matrix confirms 28 centers and the 22 listed noncenters.")


if __name__ == "__main__":
    check()
