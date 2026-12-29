"""Arithmetic checks for the small-surplus proof, without graph generation."""


def require(condition, data):
    if not condition:
        raise ValueError(data)


# In units of 1/4, a triangle starts with 48 and may retain at most 24.
# One of its six slots supplies four lower vertices. Each Z can account
# for two lows. Each Y position accounts for the partner's low only.
for z in range(6):
    for y in range(6 - z):
        require(48 - 6 * min(2 * z, y) > 24, (z, y))


# After the diamond exclusion each r=3 vertex has at most one tip.
# Each such tip requires two r=3 neighbors. Reserve its full deficit,
# and include unavoidable leaves even allowing every donor pair adjacent.
for k in range(1, 4):
    for tips in range(k // 2 + 1):
        leaves = max(0, 3 * k - k * (k - 1) - 2 * tips)
        require(3 * k - 2 * tips + 2 * leaves > 6, (k, tips, leaves))


# Each side records cubic order and the maximum additional low prefix
# available when traversing it first. H means a direct high.
sides = {"H": (0, 0), "W": (1, 0), "Z": (1, 1), "Y": (2, 1),
         "P3": (3, 1), "P4": (4, 1), "P5": (5, 1)}


def bounds(a, b, high_length):
    m, extra = sides[a]
    n, _ = sides[b]
    if not m:
        return 0, 0
    through_low = m + extra + 1
    return through_low, through_low + n + high_length


def possible(a, b, high_length):
    low, path = bounds(a, b, high_length)
    return low >= 7 or path >= 8


def excluded(a, b, high_length):
    for left, right in ((a, b), (b, a)):
        require(not possible(left, right, high_length), (left, right, high_length))


for other in ("H", "W", "Z", "Y"):
    excluded("W", other, 2)
excluded("P3", "H", 2)
require(bounds("P3", "W", 2) == (5, 8), "singleton reverse boundary")
require(2 + 3 - 1.5 > 2, "singleton reverse balance")
for a, b in (("P3", "Z"), ("Z", "P3"), ("Y", "Y")):
    low, path = bounds(a, b, 2)
    require(low + 1 < 8 and path == 8, (a, b, low, path))
for a in ("W", "Z", "Y", "P3"):
    for b in ("Z", "H"):
        excluded(a, b, 1)
excluded("P4", "H", 1)
require(bounds("P5", "H", 1)[0] == 7, "five-path threshold")
require((5 + 1) % 4 != 0 and 2 % 4 != 0, "high incidence residues")
print("PASS: triangle, donor, low path and incidence bounds")
