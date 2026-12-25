"""Independent finite tests for the two-chain inputs. Standard library, Python 3.9+."""
from functools import lru_cache


def schedules(k, exact):
    @lru_cache(None)
    def step(left, right, previous=0, run=0):
        # The root remains until the last step. One signed run per color.
        def advance(color, l, r, root=False):
            if previous and previous != color and exact and run < k:
                return False
            length = run + 1 if color == previous else 1
            if length > k:
                return False
            if root:
                return not exact or length == k
            return step(l, r, color, length)

        if not (left or right):
            return advance(1, 0, 0, True)
        return bool(left and advance(1, left - 1, right)
                    or right and advance(-1, left, right - 1))
    return step


def count_test(left, right, k, exact):
    # Every component word ends in A. The number of A runs equals
    # the number of B runs, or exceeds it by one.
    low = k if exact else 1
    for b in range(1, right + 1):
        if b * low <= right <= b * k:
            if any(a * low <= left + 1 <= a * k for a in (b, b + 1)):
                return True
    return False


def main():
    tests = yes = pairs = 0
    for k in range(1, 8):
        for exact in (True, False):
            run = schedules(k, exact)
            for left in range(1, 29):
                for right in range(1, 29):
                    ok = run(left, right)
                    if ok != count_test(left, right, k, exact):
                        raise ValueError((left, right, k, exact, "schedule discrepancy"))
                    if ok and left + 1 > k * (right + 1):
                        raise ValueError("count bound")
                    tests += 1
                    yes += ok
            for n in range(1, 9):
                right = n * k
                if not run((n + 1) * k - 1, right) or run((n * k + 2) * k - 1, right):
                    raise ValueError((k, n, "substitution"))
                pairs += 1
            run.cache_clear()
    print(f"{tests} forks, {yes} accepted, {pairs} separating pairs")


if __name__ == "__main__":
    main()
