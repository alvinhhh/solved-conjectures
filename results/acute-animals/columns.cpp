// Enumerate full acute animals by occupied columns, without using row orders.
// The origin is bit 32. With at most 22 sites neither end of the word is reached.
#include <bit>
#include <cstdint>
#include <iostream>

namespace {
using Mask = std::uint64_t;
constexpr int origin = 32;
constexpr Mask root = Mask{1} << origin;
constexpr int limit = 22;
std::uint64_t counts[limit+1][limit][limit][limit+1] = {};

void visit(int area, Mask previous, Mask current, Mask seen, Mask twice, int central) {
    if (current) {
        const int below = origin - std::countr_zero(seen);
        const int above = std::bit_width(seen) - 1 - origin;
        ++counts[area][below][above][central];
    }
    if (area == limit) return;

    // The candidate needs an incoming edge and two earlier neighboring sites.
    // The latter can be on the same row or one on each side.
    const Mask support = previous | (current << 1) | (current >> 1);
    const Mask eligible = root | (twice << 1) | (twice >> 1) |
                          ((seen << 1) & (seen >> 1));
    const Mask available = support & eligible;
    for (Mask next = available; next; next = (next - 1) & available) {
        const int size = area + std::popcount(next);
        if (size <= limit)
            visit(size, current, next, seen | next, twice | (seen & next),
                  central + ((next & root) != 0));
    }
    // A horizontal edge can cross one empty column. Never count that gap
    // as a second copy of the animal ending immediately before it.
    if (current) visit(area, current, 0, seen, twice, central);
}
}

int main() {
    visit(1, 0, root, root, 0, 1);
    for (int n = 1; n <= limit; ++n) {
        for (int low = 0; low < n; ++low)
            for (int high = 0; high < n; ++high)
                for (int p = 1; p <= n; ++p)
                    if (const auto count = counts[n][low][high][p])
                        std::cout << n << ' ' << low << ' ' << high << ' ' << p << ' '
                                  << count << '\n';
        std::cout.flush();
    }
    return std::cout ? 0 : 1;
}
