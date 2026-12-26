# Fixed-injection pattern counts in §3

`VtOrbitalCount.lean` counts functions on an observed finite domain. A pattern
is constant on each color fiber and applies the prescribed label reversal when
the ordered pair is swapped. The color of the swapped pair must be the
transpose of the original color. Color transpose is involutive. Label reversal
is injective and has at most one fixed point.

The proof orders the colors and packs two patterns into a single function on
all colors. On a nontrivial transpose pair, the lower color records the first
pattern and the higher color records the second. Reversal recovers the other
labels. A fixed color forces its observed labels to be fixed by reversal.
Unobserved colors need no choices from the pattern and receive a default.
This gives the square bound even when the number of colors is odd.

The second section pulls a host coloring back along a specified injection
of labelled vertices. Its domain consists of all ordered pairs of distinct
labels. A row meeting every color gives a surjection from host vertices onto
the colors plus one diagonal symbol. Thus a host with m vertices has at most
m − 1 off-diagonal colors. For this injection, the squared cardinality is at
most 2^(m − 1) for Boolean comparisons and 3^(m − 1) for induced oriented
patterns. The latter use `none` for no arc and the two Boolean values inside
`some` for the two directions.

The finite results assume the row and transpose properties of the host
coloring. They do not formalize the group action, graph containment, a count
of partition types, a sum over injections or orders, or asymptotics.
