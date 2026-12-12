# Inequivalent representations of the same code loop

[Question and references](README.md) · [Lean proof](../../lean/CodeLoopTypes.lean) · [Exact check](verify.py)

**Priority correction, 11 December 2026.** See the [earlier-dated disproof](https://github.com/mjkang-estrella/math/commit/cc90695e0b90a3abdd89f91584d3b2ce8f4aeafd) and the [comparison of constructions](README.md). The argument here supplies a separate rank-four example.

The example refutes Conjecture 2 on [p. 35 of Grichkov and Pires, 2014](https://arxiv.org/pdf/1412.2185#page=35), restated as Conjecture 1 on [p. 15 of Pires, Grishkov and Rasskazova, 2019](https://arxiv.org/pdf/1909.05143#page=15). Both are assertions about representations of a fixed code loop. No minimality is required. The [2026 paper](https://arxiv.org/abs/2601.02332), a revision under a new identifier, omits this conjecture. Its remark on types of minimal representations and determination of loops is a different question.

## The two representations

Let an integer from 1 to 15 denote its binary column, least significant bit at the top. The generator matrices of two codes A and B have the following columns, with exponents denoting repetition.

    A   1  2  3  4^5  5  6  7^5  9^2  10^2  13^2  14^2
    B   1  2  3  5^5  4  7  6^5  9^2  10^2  13^2  14^2

Each matrix has rank four because it contains columns 1,2,4,9. Both have length 23. Two coordinates coincide on every codeword exactly when their columns are identical. Therefore both codes are reduced and have type (1,1,1,1,1,2,2,2,2,5,5).

For each message x from 0 through 15, read in the same bit order, its encoded word consists of the dot products of x with the displayed columns. The resulting weights are

    A   0 12 12 12 16 12 12 16  8 12 12  4 16 12 12 16
    B   0 12 12 20 16 12 12  8  8 12 12 12 16 12 12  8

In particular the codes are doubly even. Code A has a word of weight four, while B has none. Thus no coordinate permutation carries A to B. Yet corresponding weights agree modulo eight. To see why, note that four copies of each of 4 and 7 are replaced by four copies of each of 5 and 6, with unchanged XOR of the pair. Thus the change in the number of dot products equal to one is a multiple of eight.

## One multiplication for both codes

Here is a common factor set that directly verifies the same loop is represented. Write a,b,c,d for the message bits of x in order and A′,B′,C′,D′ for the corresponding bits of y. Work modulo two and set

    f(x,y) = aA′ + bB′ + aB′ + abC′ + bcA′ + caB′.

The diagonal of $f$ is $q(x)=a+b+ab+abc$, the parity of one quarter of either weight by the sixteen entries above. The factor exponent $f$ vanishes on pairs with a zero argument. The sum f(x,y)+f(y,x) is q(x+y)+q(x)+q(y), precisely the parity of half the support intersection of the encoded words. The sum f(x,y)+f(x+y,z)+f(y,z)+f(x,y+z) is the determinant of the first three message coordinates, which is the parity of the triple intersection. Indeed the columns with odd multiplicity are all seven nonzero columns on the first three bits. Counting solutions of the three dot-product equations with right hand side one gives one solution when the matrix is invertible, otherwise zero or an even number. These are exactly the factor-set conditions on [p. 1 of the 2026 revision](https://arxiv.org/pdf/2601.02332#page=1).

Consequently both codes represent the same signed multiplication on the 32 ordered pairs of a sign bit and a message,

    (s,x) (t,y) = (s+t+f(x,y), x+y).

For either encoder $E$, the map $(s,x)\mapsto((-1)^s,Ex)$ is a bijection onto the signed code and preserves multiplication by linearity. The determinant is one on messages 1,2,4, so the loop is nonassociative. This proves the claimed counterexample even for reduced representations.
