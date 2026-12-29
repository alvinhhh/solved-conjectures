"""Read the two finite tables and verify all order and edge-count joins."""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def rows(path):
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("|"):
            yield tuple(x.strip() for x in line.split("|")[1:-1])


def ceiling(n):
    return (1025*n+717)//718


def verify():
    small = {21: 30, 28: 40}
    for row in rows(HERE/"CONSTRUCT.md"):
        if row[0] == "n" and row[1] != "m":
            break
        if row[0].isdigit():
            n, m, extra = map(int, row[:3])
            check(n not in small and m == ceiling(n)+extra, row)
            small[n] = m
    check(small[24] == 36, small)
    four = {int(row[0]): row for row in rows(HERE/"FOUR_SMALL.md")
            if row[0].isdigit() and len(row) == 4 and row[0] in ("4", "5", "6")
            and "(" in row[2]}
    check("22" in four[4][1].split(", ") and "(24,35)" in four[5][2], four)
    small[24] = 35
    check(set(small) == set(range(20, 34)), small)
    ans = {}
    for row in rows(HERE/"TABLE.md"):
        if not row[0].isdigit():
            continue
        n, c, m, deficit, limit = map(int, row)
        check(n not in ans and (c, m) == (ceiling(n), small[n]), row)
        check((deficit, limit) == (3*n-2*(m-1), 7*(m-1)-10*n), row)
        for e in range(m):
            L = 7*e-10*n
            check(3*n-2*e >= 2, ("one or two peaks", n, e))
            check(L < 7, ("degree at least five", n, e))
            check((L != 0 and L < 4) or (L == 4 and n == 22),
                  ("degree four", n, e))
        ans[n] = m
    check(ans == small, ans)
    for row in rows(HERE.parent/"SMALL.md"):
        if len(row) != 3 or not re.fullmatch(r"\d+(?: to \d+|(?:, \d+)*)", row[1]):
            continue
        L = int(re.sub(r"[\\()]", "", row[0]))
        check(row[2] in (r"\(C\)", r"\(C+1\)"), row)
        if " to " in row[1]:
            a, b = map(int, row[1].split(" to "))
            check(a <= b and (b-a) % 7 == 0, row)
            orders = range(a, b+1, 7)
        else:
            orders = list(map(int, row[1].split(", ")))
        for n in orders:
            check(n not in ans and 7*ceiling(n)-10*n == L, (n, row))
            ans[n] = ceiling(n)+int("+" in row[2])
    check(set(ans) == set(range(20, 157)), sorted(ans))
    extra = {22, 145, 152}
    for start, stop in [(20, 118), (23, 156), (25, 130)]:
        extra.update(range(start, stop+1, 7))
    for n, value in ans.items():
        check(value == ceiling(n)+int(n in extra), (n, value))
    check(len(extra) == 54 and len(ans)-len(extra) == 83, extra)
    print("20–156:", len(ans), "orders,", len(ans)-len(extra), "at C,", len(extra), "at C+1")


if __name__ == "__main__":
    verify()
