"""Seven-job priority reversal. Python 3, standard library, exact arithmetic."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

# Label the seven jobs. Jobs 2 through 6 belong to one identical class.
service = (F(5, 4), F(1)) + (F(1, 10**6),) * 5
death = (F(2000001, 10**8), F(1, 40)) + (F(1, 20),) * 5
jobs = tuple(range(7))


def subgroups(group):
    for size in range(len(group) + 1):
        yield from combinations(group, size)


def omit(group, i):
    return tuple(j for j in group if j != i)


def total(group):
    return sum((death[i] for i in group), F(0))


@lru_cache(None)
def event_choice(group, i):
    """First event after commitment, counting reward at completion."""
    waiting = omit(group, i)
    answer = service[i] * (1 + event_value(waiting))
    for j in waiting:
        answer += death[j] * event_choice(omit(group, j), i)
    return answer / (service[i] + total(waiting))


@lru_cache(None)
def event_value(group):
    return max((event_choice(group, i) for i in group), default=F(0))


@lru_cache(None)
def finish_choice(group, i):
    """Integrate independent survival events over the actual service time."""
    waiting = omit(group, i)
    answer = F(1)
    mass = F(0)
    for kept in subgroups(waiting):
        departed = tuple(j for j in waiting if j not in kept)
        base = service[i] + total(kept)
        probability = sum((-1) ** len(extra) * service[i] / (base + total(extra))
                          for extra in subgroups(departed))
        if not (probability > 0):
            raise AssertionError("Failed check at original line 52")
        mass += probability
        answer += probability * finish_value(kept)
    if not (mass == 1):
        raise AssertionError("Failed check at original line 55")
    return answer


@lru_cache(None)
def finish_value(group):
    return max((finish_choice(group, i) for i in group), default=F(0))


def main():
    for i, j in combinations((0, 1, 2), 2):
        if not (service[i] > service[j]):
            raise AssertionError("Failed check at original line 66")
        if not (service[i] * death[i] > service[j] * death[j]):
            raise AssertionError("Failed check at original line 67")

    checks = 0
    for group in subgroups(jobs):
        for i in group:
            if not (event_choice(group, i) == finish_choice(group, i)):
                raise AssertionError("Failed check at original line 72")
            checks += 1
        if 0 < len(group) < 7:
            if not (event_choice(group, group[0]) == event_value(group)):
                raise AssertionError("Failed check at original line 75")
    if not (checks == 448):
        raise AssertionError("Failed check at original line 76")
    q1, q2, q3 = [event_choice(jobs, i) for i in range(3)]
    if not (all(event_choice(jobs, i) == q3 for i in jobs[2:])):
        raise AssertionError("Failed check at original line 78")
    if not (F(5, 10**9) < q2 - q1 < F(6, 10**9)):
        raise AssertionError("Failed check at original line 79")
    if not (q3 < F(11, 10) < F(29, 10) < q1):
        raise AssertionError("Failed check at original line 80")
    print("Exact agreement on", checks, "state-action pairs")
    print("Priority optimal on all proper subsets")
    print("Q2 - Q1 =", q2 - q1)
    print("Q3 < 1.1 < 2.9 < Q1 < Q2, with 5e-9 < Q2 - Q1 < 6e-9")


if __name__ == "__main__":
    main()
