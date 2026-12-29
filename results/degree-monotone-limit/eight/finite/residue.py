"""Least construction orders and the disjoint residue sets for saturation at order eight."""

def require(test,detail):
    if not test:
        raise ValueError(detail)


def padding():
    # (order, size) from the finite proof, including the last two additions.
    prior = [(21,30), (28,40), (35,50), (36,52), (38,55), (43,62),
             (45,65), (54,78), (191,273), (370,529), (544,777),
             (717,1024), (186,266)]
    families = [(718,1025), (334,477), (640,914), (666,951), (692,988)]
    bases = [0, 136, 252, 168, 84]
    for i, (n, e) in enumerate(families):
        require(718*e - 1025*n == bases[i] and bases[i] % 5 == i, i)
    new = [(n+7*j, e+10*j) for n, e in families for j in range(3)]
    blocks = [(n, 718*e - 1025*n) for n, e in prior + new if 718*e > 1025*n]
    inf = 10**9
    length = [0] + [inf]*717
    for a in range(1, 718):
        length[a] = min([inf] + [length[a-d] + n for n, d in blocks if d <= a])
    for a, n in enumerate(length):
        require((n < inf) == (a >= bases[a % 5]), ("attainment", a, n))
        if n < inf:
            require((1025*n + a) % 718 == 0, ("congruence", a, n))
    counts = [sum(n < inf for n in length[i::5]) for i in range(5)]
    maxima = [max(n for n in length[i::5] if n < inf) for i in range(5)]
    require(counts == [144, 117, 94, 110, 127] and sum(counts) == 592, counts)
    require(maxima == [770, 768, 1081, 918, 923] and max(maxima)-717 == 364, maxima)
    require(len({(-1025*n) % 718 for n in range(718)}) == 718, "permutation")
    print("Attained counts", counts, "total", sum(counts), "maxima", maxima)
    print("Uniform order threshold", max(maxima)-717)


    exact = {a for a in range(718) if length[a] < inf}
    excluded = {a for a in range(1,84) if a % 5}
    require(not exact & excluded and len(excluded)==67, "overlap")
    missing = set(range(718))-exact-excluded
    require(len(missing)==59, missing)
    for n in range(364, 364+718):
        a = -1025*n % 718
        if a in exact:
            require(n >= length[a] and (n-length[a]) % 718 == 0, n)
    print("Strict classes",len(excluded),"settled",len(exact|excluded),"open",len(missing))
    print("Outstanding excesses",*sorted(missing))


if __name__ == "__main__":
    padding()
