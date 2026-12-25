# The second uptimal as the unique normalized unit of 0.51:0.17

## 1. Statement

Kai Liang, [*The Budgetary Hierarchy of Partizan Octal Games*, Problem 8.5](https://arxiv.org/pdf/2612.33204v1#page=21), ends with
the question

> are there games whose only witness is 1 + ∗ or another positive game not covered by the current list?

The reference list comes from [Section 6.2](https://arxiv.org/pdf/2612.33204v1#page=14). Liang reports the four types 1, 1/2, ↑ and 1 + ∗ for the 225 witness pairs after normalization. The argument here needs only the list of types, independently of the count.

In `0.51:0.17` there are two witness pairs. Both have the same normalized positive generator, the classical second uptimal ↑². Thus the answer to the second alternative is yes when the witness means the positive game, as in the question. We explain the distinction between a unit and a pair in Section 2. For the notation ↑² = {0 ∣ ↓∗}, see [*Playing Bynum’s Game CAUT*, §3.1](https://math.colgate.edu/~integers/vb12/vb12.pdf#page=4).

This also places one of the 45 outstanding games in [Problem 8.1](https://arxiv.org/pdf/2612.33204v1#page=19) in alternative (i). It belongs to the hierarchy even though the finite search missed its supports. Liang’s Proposition 2.6 therefore rules out an outcome DFA. Interchanging Left and Right negates heap values and weights, preserving the pairs and their normalized positive generator.

**Theorem.** Consider `0.51:0.17` under normal play, let G(h) be the value of a single heap of size h,
and put u = −G(6). Then u = {0 | ↓∗} > 0, and:

1. G(6) = −u, G(12) = 0, G(18) = u, G(24) = 2u. Heap 6 is the only heap with outcome R, heap 12 is
   the only heap with outcome P, and every heap h ≥ 47 has outcome L.
2. The pair budgets are exactly: f = t·(1, −1) on {18, 6} and f = t·(2, −1) on {24, 6}, for integers
   t ≥ 1. So the game is partial budgetary.
3. A set S carries a mixed budget if and only if 6 ∈ S ⊆ {6, 12, 18, 24} and S meets {18, 24}. In
   particular no cofinite set carries a mixed budget, so the game is not almost budgetary: it is
   properly partial budgetary.
4. The normalized generator of each of the two pairs is u. No generator of any pair budget of this
   game, normalized or not, is 1, 1/2, ↑ or 1 + ∗; more generally none is a number, a number plus ∗,
   an integral multiple of ↑, or such a multiple plus ∗.

All four statements remain true under the weaker reading of "budget" discussed in Section 7.

The proof is computer-assisted: it uses the finite facts F1–F5 of Section 3, which concern heaps of
size at most 50 (and F6 for Section 7 only). Everything else is proved by hand below.

**Scope.** This answers only the last question of Problem 8.5, and only its second alternative. It
does not characterize the properly partial budgetary games, does not address decidability from the
rules, and says nothing about games whose only generator is 1 + ∗.

## 2. Conventions

**Rules.** In the octal code `0.51:0.17` Left has digits d₁ = 5, d₂ = 1 and Right has e₁ = 1, e₂ = 7,
read as in Section 2.1 of the paper. Explicitly, on a heap of size h:

* Left may remove a heap of size 1; remove a heap of size 2; or, if h ≥ 3, remove one token and split
  the rest into two nonempty heaps, h → (i, h−1−i) with 1 ≤ i ≤ h−2.
* Right may remove a heap of size 1; remove a heap of size 2; if h ≥ 3, remove two tokens,
  h → (h−2); or, if h ≥ 4, remove two tokens and split the rest, h → (i, h−2−i) with 1 ≤ i ≤ h−3.

A position is a multiset of heaps, written (h₁, …, h_k). The player unable to move loses.

**Values and outcomes.** We use the standard theory of short games. For a game X: X ≥ 0 iff Right
moving first loses, iff Left moving first wins from every Right option of X; X ≤ 0 symmetrically.
The outcome is L, R, P, N according as X > 0, X < 0, X = 0, or X is fuzzy with 0. "Left moving first
wins X" means that some Left option of X is ≥ 0, and is equivalent to X ≰ 0. The value of a position
is the sum of the values of its heaps. We write ∗ = {0 | 0}, ↑ = {0 | ∗}, ↓ = −↑, ↑∗ = ↑ + ∗ =
{0, ∗ | 0}, ↓∗ = −↑∗ = {0 | 0, ∗}. We use that ↑ > 0 and that ↑ and ↑∗ are
infinitesimal: each is smaller than every positive number.

**Budgets.** As in Section 2.3 of the paper, for a nonempty set S of heap sizes and f : S → ℤ, write
val(M) for the sum of f(h) over the heaps of M. Then f is a *budget* on S if for every finite multiset
M of heaps from S,

    val(M) > 0 ⇒ o(M) = L,    val(M) < 0 ⇒ o(M) = R,    val(M) = 0 ⇒ o(M) = P.

It is *mixed* if it takes a positive and a negative value. A *pair budget* is a mixed budget on a
two-element set. The game is *partial budgetary* if it has a pair budget, *almost budgetary* if some
cofinite S carries a mixed budget, and *properly partial budgetary* if it is partial but not almost
budgetary. A set that carries a mixed budget is called a mixed budget support. Zero weights are
allowed by this definition, which is why heap 12 appears in statement 3.

**Generators.** The paper does not define "witness" or "generator" formally, so we fix a reading.
A *witness* is a pair {a, b} carrying a pair budget, with G(a) > 0 > G(b). A *generator* of the
witness is a short game V > 0 with G(a) = kV and G(b) = −lV for positive integers k, l; it is
*normalized* if gcd(k, l) = 1. A normalized generator, if it exists, is unique. Indeed m·(a) + n·(b)
has value (mk − nl)V and hence outcome given by the sign of mk − nl, so the ratio k : l, and with it
the coprime pair (k, l), is determined by the game; and choosing integers x, y with xk − yl = 1 gives
V = xG(a) + yG(b). A generator that is not normalized need not be unique, and statement 4 is
therefore proved for all generators.

**"Only witness."** The game below has two witness pairs, so it is not an example if "only witness"
is read as "exactly one pair". We read the question as asking for a game all of whose witnesses have
a generator outside the list. Statement 4 gives this in the strongest form available: both witnesses
have the same normalized generator u, and no generator at all is on the list.

## 3. Finite facts

Let A be the set of heap sizes h with G(h) ≥ 0, that is, with outcome L or P.

* **F0** (by hand, Section 4). G(1) = G(2) = ∗, G(3) = ↑, G(4) = ↓∗, G(5) = {0, ↑∗ | 0}, G(6) = {↑∗ | 0}.
* **F1.** The outcomes of the heaps 1, …, 46 are, in order,
  `NNLNNRNNLNLPNNLNLLNNLNLLNNLNLLLLLNLLLLLNLLLLLN`.
  So among heaps up to 46: R only at 6; P only at 12; N exactly at
  1, 2, 4, 5, 7, 8, 10, 13, 14, 16, 19, 20, 22, 25, 26, 28, 34, 40, 46; and L otherwise.
* **F2.** Left moving first wins (x, y) for each of the 58 pairs of N heaps x ≤ y ≤ 46 with x + y ≥ 45.
* **F3.** Left moving first wins (6, y) for y = 39, …, 46.
* **F4.** G(9) = ↑, G(12) = 0, G(18) + G(6) = 0, G(24) + 2G(6) = 0.
* **F5.** Left moving first wins G(a) − ↑ for a = 11, 17, 23, 29, 32, 38, 44, 50, and wins 2G(30) − ↑.
* **F6** (used only in Section 7). For no N heap h ≤ 46 do the positions (h, 6) and (h, h, 6) both
  have outcome R.

F1–F6 are statements about finitely many finite games. Each is an outcome statement: for instance
G(9) = ↑ says that the position (9) together with one copy of ↓ has outcome P, and G(24) + 2G(6) = 0
says that (24, 6, 6) has outcome P. The accompanying [verify.py](verify.py) and [check_outcomes.py](check_outcomes.py) verify them independently. Both enumerate the option sets from the two octal digits, including the cases with no residual heap. Splits can be restricted to unordered pairs since disjunctive addition is commutative. Every move decreases the total number of tokens. Both programs therefore cover all options by recursion, using domination and reversibility to simplify games. The order test for X ≤ Y rules out a Left option of X at least Y and a Right option of Y at most X. The second program also computes selected outcomes directly from legal moves on positions without using values.

## 4. The values of small heaps

G(1) = G(2) = {0 | 0} = ∗, since either player can only remove the heap.

G(3): Left moves to (1, 1) = 0 and Right to (1) = ∗. So G(3) = {0 | ∗} = ↑.

G(4): Left moves to (1, 2) = 0; Right moves to (2) = ∗ or (1, 1) = 0. So G(4) = {0 | 0, ∗} = ↓∗.

At size 5 Left can reach (2, 2) or (1, 3), of values 0 and ↑∗. Right can reach (1, 2) or (3), of values 0 and ↑. The latter is dominated, so G(5) = {0, ↑∗ | 0}.

G(6): Left moves to (1, 4) = ∗ + ↓∗ = ↓ or to (2, 3) = ↑∗. Right moves to (4) = ↓∗, to (1, 3) = ↑∗,
or to (2, 2) = 0. So G(6) = {↓, ↑∗ | ↓∗, ↑∗, 0}. Now simplify.

* ↓ < ↑∗, so Left's option ↓ is dominated; ↓∗ < ↑∗, so Right's option ↑∗ is dominated. This leaves
  {↑∗ | ↓∗, 0}.
* This game is ≤ 0: Left's only move is to ↑∗, and Right answers ↑∗ → 0. Hence Right's option
  ↓∗ = {0 | 0, ∗} is reversible through its Left option 0, and is replaced by the Right options of 0,
  of which there are none.

Therefore G(6) = {↑∗ | 0}. Right wins it moving first (he moves to 0), so with the previous bullet
G(6) < 0. Thus u = −G(6) = {0 | ↓∗} and u > 0. Consequently ku > 0 for every integer k ≥ 1.

## 5. Two lemmas

**Lemma 1.** G(h) ≥ 0 for every h ≥ 47. Hence 6 is the only heap of outcome R.

*Proof.* By strong induction on h ≥ 47. Assume G(k) ≥ 0 for 47 ≤ k < h. With F1, a heap k < h lies
in A unless k = 6 or k is one of the N heaps of F1.

*Claim.* For every k < h with k ≠ 6 and k ≠ 12, Left has a move from (k) to a position of value ≥ 0.
If k ≤ 46 this holds because k has outcome L or N. If 47 ≤ k < h and k ≠ 50, Left plays
k → (3, k−4), of value ↑ + G(k−4); here k − 4 ≥ 43 and k − 4 ≠ 46, so k − 4 ∈ A by F1 or by
induction. If k = 50, Left plays 50 → (18, 31), and 18, 31 ∈ A by F1.

We must show that after each move of Right from (h), Left has a reply to a position of value ≥ 0.

(a) Right plays h → (h−2). Since 45 ≤ h − 2 < h, the Claim applies to k = h − 2.

(b) Right plays h → (x, y) with x + y = h − 2 ≥ 45. Both heaps are smaller than h.

* *Both x and y are N heaps.* Then x, y ≤ 46 and F2 applies.
* *One of them is 6.* The other is z = h − 8 ≥ 39. If z ≤ 46, F3 applies. If z ≥ 47 and z ≠ 50,
  Left plays z → (3, z−4), reaching the value (↑ − u) + G(z−4). Here ↑ − u ≥ 0 by Lemma 2 below
  with k = 1, and z − 4 ∈ A as in the Claim. If z = 50, Left plays 50 → (18, 31), reaching
  G(6) + G(18) + G(31) = G(31) ≥ 0 by F4 and F1.
* *Otherwise* neither heap is 6 and at least one of them, call it w, is not an N heap; so w ∈ A.
  Let z be the other heap. If z ≠ 12, Left moves in z as in the Claim, and the total is ≥ 0. If
  z = 12, then G(z) = 0 by F4 and w = h − 14 ≥ 33 is neither 6 nor 12, so Left moves in w as in
  the Claim.

This proves G(h) ≥ 0. For the last sentence, a heap of outcome R is at most 46 by what was just
proved, and is 6 by F1. ∎

(Lemma 2 does not depend on Lemma 1, so there is no circularity.)

**Lemma 2.** ku ≤ ↑ for every integer k ≥ 0.

*Proof.* Write g = G(6) = {↑∗ | 0}. We use ∗ + ↑∗ = ↑, and ↑ + ↑∗ = ⇑∗, whose canonical form is
{0 | ↑}, and {0 | ↑} + ↑∗ = 3↑. Whether a sum is ≥ 0 depends only on the values of its summands, so
we may play each summand in the form written. Consider the statements

    A(k):  ↑ + k·g ≥ 0,        B(k):  {0 | ↑} + k·g ≥ 0        (k ≥ 0).

A(0) and B(0) hold, since ↑ > 0 and ⇑∗ = {0 | ↑} ≥ 0. We prove A(k) and B(k) for k ≥ 1 by induction,
assuming A(j) and B(j) for j < k. In each case Right moves first and we give Left's reply.

*A(k).* If Right plays ↑ → ∗, Left plays g → ↑∗, reaching ∗ + ↑∗ + (k−1)g = ↑ + (k−1)g ≥ 0 by
A(k−1). If Right plays g → 0, the position is ↑ + (k−1)g with Left to move. For k = 1 Left plays
↑ → 0. For k ≥ 2 Left plays g → ↑∗, reaching ↑ + ↑∗ + (k−2)g = {0 | ↑} + (k−2)g ≥ 0 by B(k−2).

*B(k).* If Right plays {0 | ↑} → ↑, Left plays g → ↑∗, reaching {0 | ↑} + (k−1)g ≥ 0 by B(k−1). If
Right plays g → 0, the position is {0 | ↑} + (k−1)g with Left to move. For k = 1 Left plays
{0 | ↑} → 0. For k ≥ 2 Left plays g → ↑∗, reaching 3↑ + (k−2)g = 2↑ + (↑ + (k−2)g) ≥ 0 by A(k−2).

A(k) is the assertion ↑ − ku ≥ 0. ∎

## 6. Proof of the Theorem

**Proposition 1.** Every heap a ≥ 47 satisfies G(a) ≰ ↑. Hence every heap a ≥ 47 has outcome L.

*Proof.* We show that Left moving first wins G(a) − ↑. If a ≠ 50, Left plays a → (3, a−4), reaching
↑ + G(a−4) − ↑ = G(a−4), and a − 4 ∈ A by F1 and Lemma 1 since a − 4 ≥ 43 and a − 4 ≠ 46. If
a = 50 this is part of F5. Finally G(a) ≥ 0 by Lemma 1 and G(a) ≠ 0 because 0 ≤ ↑. ∎

**Proposition 2.** If a heap a has outcome L and 2G(a) ≤ ↑, then a = 18 or a = 24.

*Proof.* Let a have outcome L, a ∉ {18, 24}. If G(a) ≰ ↑ then 2G(a) ≰ ↑, because G(a) ≤ 2G(a).
So it suffices to prove G(a) ≰ ↑, except for a = 30 where we prove 2G(a) ≰ ↑ directly.

* a ≥ 47: Proposition 1.
* a = 3 or 9: G(a) = ↑ by F0 and F4, and 2↑ ≰ ↑ since ↑ > 0.
* a ∈ {15, 21, 27, 31, 33, 35, 36, 37, 39, 41, 42, 43, 45}: then a − 4 has outcome L by F1, and Left
  wins G(a) − ↑ by playing a → (3, a−4), exactly as in Proposition 1.
* a ∈ {11, 17, 23, 29, 32, 38, 44}, and a = 30: F5.

By F1 these are all the heaps of outcome L up to 46 other than 18 and 24. ∎

**Proof of statement 1.** The four values are F0 and F4 with u = −G(6). The outcome claims are
Lemma 1, Proposition 1 and F1.

**Proof of statements 2 and 3.** Let f be a mixed budget on a set S. Applying the definition to a
single heap h ∈ S: f(h) > 0 forces outcome L, f(h) < 0 forces outcome R, and f(h) = 0 forces outcome P.

* Some heap has negative weight, and it has outcome R; by statement 1 it is 6. So 6 ∈ S,
  f(6) = −q with q ≥ 1, and every other heap of S has weight ≥ 0.
* A heap of S with weight 0 has outcome P, so it is 12.
* Let a ∈ S with f(a) = p > 0, so G(a) > 0. The position consisting of q copies of a and p copies
  of 6 has val = 0, hence outcome P, hence value 0:

      q·G(a) = p·u.                                                    (1)

  By Lemma 2, 2q·G(a) = 2p·u ≤ ↑, and 2G(a) ≤ 2q·G(a) because G(a) > 0. So 2G(a) ≤ ↑, and
  a ∈ {18, 24} by Proposition 2. If a = 18, then (1) and G(18) = u give (q − p)u = 0, so p = q.
  If a = 24, then (1) and G(24) = 2u give (2q − p)u = 0, so p = 2q.

Hence S ⊆ {6, 12, 18, 24}, 6 ∈ S, S meets {18, 24}, and f(6) = −q, f(18) = q, f(24) = 2q, f(12) = 0
wherever defined. Conversely, let S be such a set and define f by these formulas with q ≥ 1. Since
G(6) = −u, G(18) = u, G(24) = 2u and G(12) = 0, every position M on S has value (val(M)/q)·u, where
val(M)/q is an integer; as ku > 0 for k ≥ 1, the outcome of M is L, R or P according to the sign of
val(M). So f is a mixed budget on S. This proves statement 3, and statement 2 is the case |S| = 2.
All mixed budget supports are finite, so none is cofinite. In Liang’s notation this gives exactly Dᵤ = {6, 12, 18, 24}. Indeed, each listed heap belongs by F4 and the definition of u. Any heap with value an integral multiple of u could be added to {6, 18} with that multiple as weight, so the support classification excludes every other heap. ∎

**Proof of statement 4.** For {18, 6} we have G(18) = 1·u and G(6) = −1·u; for {24, 6} we have
G(24) = 2·u and G(6) = −1·u. Both are normalized, so u is the normalized generator of each.

Now let V > 0 be any generator of either pair. Then G(6) = −lV for some integer l ≥ 1, that is,
lV = u. Recall 0 < u, u ≤ ↑ and 2u ≤ ↑ (Lemma 2).

* If V is a number, then u = lV is a positive number x; but u ≤ ↑ < x. This excludes 1 and 1/2.
* If V is a number plus ∗, then u = lV is a number, excluded above, or x + ∗ with x a number. In
  the second case x > 0, because x + ∗ is negative for x < 0 and fuzzy for x = 0. Then
  x = u + ∗ ≤ ↑∗, which is impossible for a positive number x, as ↑∗ is infinitesimal. This
  excludes 1 + ∗.
* If V = m↑ or m↑ + ∗ for an integer m, then 2u = 2lm↑ since 2∗ = 0. For m ≤ 0 this is nonpositive. For m ≥ 1 it is at least 2↑ > ↑. Both contradict 0 < 2u ≤ ↑. ∎

## 7. The weak reading of "budget"

The introduction of the paper describes a budget informally by "the sign determines the winner", and
adds that in complete budgetary games total weight zero also corresponds to a second-player win. This
suggests a weaker notion, which the paper does not define: call f a *weak budget* on S if
val(M) > 0 ⇒ o(M) = L and val(M) < 0 ⇒ o(M) = R, with no condition when val(M) = 0. Every budget is a
weak budget. The formal definition in Section 2.3 of the paper is the one used above; we record what
survives under the weak one.

**Proposition 3.** Let f be a mixed weak budget on S for `0.51:0.17`. Then 6 ∈ S and f(6) = −q < 0;
every other heap of S has weight ≥ 0; the heaps of positive weight are among 18 and 24, with
f(18) = q and f(24) = 2q; and the only heap that can have weight 0 is 12. Consequently every mixed
weak budget is a budget in the sense of Section 2, and statements 2, 3 and 4 hold verbatim for weak
budgets.

*Proof.* A heap of negative weight has outcome R, so it is 6; a heap of positive weight has outcome L.

Let f(a) = p > 0. Choose integers m ≥ 2 and n ≥ 1 with mp < nq. The position with m copies of a and
n copies of 6 has val < 0, so its value mG(a) − nu is negative. With Lemma 2, mG(a) < nu ≤ ↑, and
2G(a) ≤ mG(a) since G(a) > 0. So 2G(a) ≤ ↑ and a ∈ {18, 24} by Proposition 2. If a = 18, the
position (18, 6) has value 0 and outcome P, so its val, p − q, can be neither positive nor negative:
p = q. If a = 24, the same argument for (24, 6, 6) gives p = 2q.

Let f(h) = 0 with h ∈ S. The position (h, h, 6) has val = −q < 0, so 2G(h) < u ≤ ↑. If h had
outcome L, Proposition 2 would give h ∈ {18, 24}; but then 2G(h) is 2u or 4u, which is not < u.
Heap h is not 6, the only heap of outcome R, because f(6) ≠ 0. So h has outcome P or N; by
statement 1 it is 12 or an N heap, and all N heaps are at most 46. Suppose h is an N heap. The
positions (h, 6) and (h, h, 6) have val = −q < 0, so both have outcome R, contradicting F6. Hence
h = 12.

Thus f has the form found in Section 6: S ⊆ {6, 12, 18, 24}, f(6) = −q, f(18) = q, f(24) = 2q,
f(12) = 0. It was shown there that every such f is a budget. ∎

So under either reading the witnesses are {18, 6} and {24, 6}, their generator is u, and the game is
properly partial budgetary.

## 8. Verification scope

The [Lean proof](../../lean/OctalBudget.lean) treats sums in a partially ordered abelian group. The structure [HeapFacts](../../lean/OctalFacts.lean) records the two order implications of the legal moves, the bound of Lemma 2, the value of heap 3 and the finite evaluations from F1–F5. The move implications say that winning on each Right reply suffices for nonnegativity, and that a game is never less than or equal to one of its Left options. They hold for short games by the order definition.

Under precisely these hypotheses [OctalInduction](../../lean/OctalInduction.lean) proves the induction for heaps of all sizes, including uniqueness of the negative and zero heaps and the restriction on small positive values. The induction uses the nonnegative and comparison bounds together. `HeapBudget.HeapFacts.supports` proves both directions of statement 3 for positive heap sizes. Its budget predicate quantifies over all finite lists, allowing repetitions. Every multiset has such a list, and both sums are independent of order.

The game interpretation, the finite computations, the uniform bound, the classification of all weight multiples and generators, and the weak-budget variant are outside the Lean proof. The remaining questions in Problem 8.5, including the specific unit 1 + ∗, are outside this result.
