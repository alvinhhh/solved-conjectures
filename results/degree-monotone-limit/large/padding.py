"""Integer checks for the finite padding range. No graph search."""
from math import comb


def require(ok, context):
    if not ok:
        raise ValueError(context)


def groups(h, s):
    copies, rem = divmod(4*h, s)
    lengths = [s]*copies
    if rem in (1, 2):
        lengths.pop()
        lengths += [3, s+rem-3]
    elif rem:
        lengths.append(rem)
    require(sum(lengths) == 4*h and min(lengths) >= 3 and max(lengths) == s, (h,s))
    ids = [i for i, size in enumerate(lengths) for _ in range(size)]
    for j in range(h):
        a, b = ids[j], ids[j+h]
        require(a != b and lengths[a] == lengths[b] == s, (h,s,j))


def check():
    count = 0
    for q in range(8, 81):
        D = q-3
        u = D-1
        a = D//2
        L = 2**(a+1) if D%2 else 3*2**(a-1)
        B = 41*(L-2)+70
        M = 60*(L-2)+95
        floor = 15*(q-1)
        require(B >= 316 and 60*B-41*M == 305 and 305*(B+floor) <= 82*q*B, q)
        require(floor+41*u < 56*q and u >= 4, q)
        seen = set()
        for r in range(floor, 56*q):
            if q < 10:
                c, = [c for c in range(5) if (r-c*q)%5 == 0]
                v, e = c*q, c*comb(q,2)
                require(e <= 16*q, (q,r))
            else:
                d = 2+(r-2)%5
                s = q-d-1
                v, e = 5*s+d, 8*s+5*s*d+comb(d,2)
                require(s >= 3 and v-1 > 5+d and 3+d >= 5, (q,r))
                require(5*e-8*v <= 150*q, (q,r))
                if (s,s) not in seen:
                    groups(s,s)
                    seen.add((s,s))
            h, rem = divmod(r-v, 5)
            require(v <= 5*(q-1) and rem == 0 and h >= 2*(q-1), (q,r))
            if (h,q-1) not in seen:
                groups(h,q-1)
                seen.add((h,q-1))
            require(41*(e+8*h)-60*r < 41*38*q, (q,r))
            count += 1
    print(f'{count} padding pairs, 8 <= q <= 80, 15(q-1) <= r < 56q')


if __name__ == '__main__':
    check()
