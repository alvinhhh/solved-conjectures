"""Finite arithmetic checks for the discharging bounds. No graph hypotheses are tested here."""


def check():
    base = lambda d: 12*(359*d-1025)
    if not ([base(d) for d in range(1, 6)] == [-7992, -3684, 624, 4932, 9240]):
        raise AssertionError('balances.py failed at check 6')
    if not (1233*4 == base(4) and 1848*5 == base(5)):
        raise AssertionError('balances.py failed at check 7')
    if not (624+1233-1842 == 15):
        raise AssertionError('balances.py failed at check 8')
    if not (624+1233-2*1842 == -1827):
        raise AssertionError('balances.py failed at check 9')
    if not (4*(624+1233)-2*3684 == 2*(431-401)):
        raise AssertionError('balances.py failed at check 10')
    if not (2*401+431 == 1233):
        raise AssertionError('balances.py failed at check 11')
    if not (2*349-15 == 683 and 2*698-15 == 1381):
        raise AssertionError('balances.py failed at check 12')
    if not (2*(215.5+349) == 1129 and 2*1611.5 == 3223):
        raise AssertionError('balances.py failed at check 13')
    if not (215.5+1611.5 == 1827 and 215.5+698 == 913.5):
        raise AssertionError('balances.py failed at check 14')
    if not (215.5+1307 == 609+913.5):
        raise AssertionError('balances.py failed at check 15')
    if not (3*1827-1233 == 4248 and 2*1827+683-1233 == 3104):
        raise AssertionError('balances.py failed at check 16')
    if not (3*1129-1233 == 2154 and 2*1827-2*1233 == 1188):
        raise AssertionError('balances.py failed at check 17')
    if not (3*3104+4248 == 2*6780):
        raise AssertionError('balances.py failed at check 18')
    if not (3*1307 == 1233+2688):
        raise AssertionError('balances.py failed at check 19')

    for r in range(6):
        b = 3075+1233*r
        for j in range(r+1):
            t = r-j
            if j == 0:
                if not (b >= 1848*t):
                    raise AssertionError('balances.py failed at check 26')
                if not ((b == 1848*t) == (r == 5)):
                    raise AssertionError('balances.py failed at check 27')
            elif j == 1:
                if not (b > 1848*t+609*(5-r)):
                    raise AssertionError('balances.py failed at check 29')
                if not (b+920 >= 1848*t+1307*(5-r)):
                    raise AssertionError('balances.py failed at check 30')
            else:
                if not (b > 2688*t+1307*(5-r)+(920*j if j >= 3 else 0)):
                    raise AssertionError('balances.py failed at check 32')
    # The two margins for d >= 6, written with nonnegative variables.
    # For a charge, r >= 1. Otherwise use r <= d.
    if not (3075-1848+1233 == 2460):
        raise AssertionError('balances.py failed at check 35')
    if not (2460*6-12300 > 0):
        raise AssertionError('balances.py failed at check 36')
    if not (3075-1307 == 1768 and 1233-1848+1307 == 692):
        raise AssertionError('balances.py failed at check 37')
    if not (1768*6+692-12300+1848 > 0):
        raise AssertionError('balances.py failed at check 38')
    for r in (3, 4):
        if not (1233*r-1827*(4-r) > 594*r):
            raise AssertionError('balances.py failed at check 40')

    for b in range(1, 5):
        for t in range(5-b):
            for leaves in range(5-b-t):
                low = 4-b-t-leaves
                budget = 3081*b+1233*(leaves+t)
                if not (budget > 431*low+2154*leaves+1188*t):
                    raise AssertionError('balances.py failed at check 47')
                if t >= 1:
                    margin = budget-3223*low-4248*leaves-1188*t
                    if not (margin == 6304*b+208*leaves+3268*t-12892):
                        raise AssertionError('balances.py failed at check 50')
                    if (b, t) == (1, 1):
                        if not (margin+1188 == -(2132, 1924, 1716)[leaves]):
                            raise AssertionError('balances.py failed at check 52')
                    elif (b, t, leaves) == (1, 2, 0):
                        if not (margin == -52 and margin+min(1188, 3223-1827) > 0):
                            raise AssertionError('balances.py failed at check 54')
                    else:
                        if not (margin > 0):
                            raise AssertionError('balances.py failed at check 56')
                    if t == 1 and b >= 2:
                        if not (budget > 572+1827*low+4248*leaves):
                            raise AssertionError('balances.py failed at check 58')
                if leaves == 0 and (b, t) != (1, 0):
                    for m in range(t+1):
                        direct = 0 if m == t and t > 0 else 1307*low
                        if not (budget > 2132*m+1188*(t-m)+direct):
                            raise AssertionError('balances.py failed at check 62')

    if not (4248+3104-6780 == 572 == 6780-2*3104):
        raise AssertionError('balances.py failed at check 64')
    if not (3104+1827 < 5547):
        raise AssertionError('balances.py failed at check 65')
    if not (4314-2*1827 > 572 and 5547-max(4248, 3104+1827) > 572):
        raise AssertionError('balances.py failed at check 66')
    if not (624*27-16608 >= 0):
        raise AssertionError('balances.py failed at check 67')
    print('All finite budget comparisons passed.')


if __name__ == '__main__':
    check()
