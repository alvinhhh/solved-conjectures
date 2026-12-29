# Lean scope for the order-eight formula

[EightExcess.lean](../../../../lean/EightExcess.lean) proves the arithmetic reduction used in [the sharp bound](SHARP.md). The declarations below lie in the namespace `EightExcess`.

Put \(C=\lceil1025n/718\rceil\), \(a=718C-1025n\), and \((c_0,c_1,c_2,c_3,c_4)=(0,136,252,168,84)\). In Lean these are `ceiling n`, `excess n` and the five values of `threshold`. The function `prediction` is
\[
  p(n)= C+\mathbf1_{a<c_{a\bmod5}}.
\]
The main theorem `arithmetic` gives \(H=p(n)\) for every natural number \(n\ge157\) under four graph-theoretic hypotheses. For the application take \(H=h(n,8)\).

1. The [two adjacent bounds](CUTOFF.md) give \(C\le H\le C+1\).
2. If \(H=C\), \(a\le247\), \(n\ge145\), and \(7H<10n\), there is a `Census n H`. This is the structural implication justified by the [sharp bound](SHARP.md) using the [full count](ALL.md).
3. There is a predicate \(F(m,D)\) satisfying `Bricks F`. In the application it means that a ready saturated graph of order \(m\) and excess \(D\) exists. In particular the excess must come from an integral edge count. Ready graphs can be joined by disjoint union, adding orders and excesses.
4. \(F(n,a)\) implies \(H\le C\). For a ready witness the excess determines its edge count, which is \(C\).

The [incidence conditions](ALL.md) in `Census` use natural numbers throughout. The fields `Y` and `Z` are the totals \(Y_*\) and \(Z_*\), while `dp` and `ds` are \(D_p,D_s\). The field `pairs` says that \(Y_*\) is even. The other inputs are the counts in (1), (2) and (4), the definition of \(d\), inequality (3), the ranges \(J\le R\), \(q\le T\), \(P\le3S\), the implication \(S=0\Rightarrow D_s=0\), and ordinary vertex and degree sums. The proof derives both parity conditions on \(d,D_p,D_s\) and the full cost identity (6) with \(v=R-J\). The theorem `Census.lower` uses the [subadditive prices](PROGRESSIONS.md) to prove \(D\ge c_{D\bmod 5}\). It does not require the congruence modulo three. Theorem `trigger` proves the three numerical restrictions in item 2 from the strict inequality defining the correction. Theorem `forced` consequently gives the extra edge under items 1 and 2 alone, without the assumption \(n\ge157\).

The finite inputs of `Bricks` are exactly the 27 blocks in [the five progressions](PROGRESSIONS.md). Each `Seed F m D` supplies the three choices \((m+7j,D+5j)\) for \(j=0,1,2\). The proof extends these to all nonnegative \(j\). Theorem `Bricks.representative` produces a block of order at most 874 for every permitted excess below 718. The theorems `congruent_order` and `Bricks.attain` show that copies of the block of order 718 then reach every target order at least 157 in the correct class.

The identity `translate` gives \(p(n+718)=p(n)+1025\) for all natural \(n\), and `value_at_156` gives \(p(156)=223\). The graph definitions, saturation and readiness checks, structural and discharging arguments, and the proof that \(h(156,8)=224\) remain in the written and computational parts.
