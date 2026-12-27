# Three product formulas for restricted overpartitions

[Catalogue](../../README.md) · [Elementary proof modulo five](ROGERS.md) · [Degree eleven](ELEVEN.md) · [Dissections modulo three](PROOF.md) · [Modular proof](PREDICTIONS.md) · [Formal scope](FORMAL.md) · [DissectionSections](../../lean/DissectionSections.lean)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 27 December 2026 UTC**

We prove the two product predictions modulo three in the [unnumbered displays on p. 23 of Alanazi and Saikia](https://arxiv.org/pdf/2612.27900v1#page=23). We include a proof of the accompanying formula modulo five without claiming priority for it. See [related identities](#related-identities) below. For both counting functions, parts divisible by $\ell$ are forbidden. In $\overline P_{\ell,\mu}$ no overlined part is divisible by $\mu$. In $B_{\ell,\mu}$ the same restriction applies to nonoverlined parts. Put $f_d=\prod_{j\ge1}(1-q^{dj})$.

$$
\begin{aligned}
\sum_{n\ge0}\overline P_{5,4}(5n+1)q^n
&\equiv 2\frac{f_1^4 f_4^2}{f_2^2} &&\pmod5,\\
\sum_{n\ge0} B_{11,3}(9n+8)q^n
&\equiv 2q^2\frac{f_{33}f_{66}}{f_{11}f_{22}} &&\pmod3,\\
\sum_{n\ge0}\overline P_{32,3}(27n+13)q^n
&\equiv \frac{f_{12}f_{18}}{f_2f_3f_4f_6} &&\pmod3.
\end{aligned}
$$

The authors describe how such identities imply weaker congruences and ask for elementary proofs on [p. 22](https://arxiv.org/pdf/2612.27900v1#page=22). The arguments here use elementary dissections and finite exact polynomial calculations.

- [A Rogers–Ramanujan dissection](ROGERS.md) gives the first formula and (7.5), $\overline P_{5,4}(25n+16)\equiv0\pmod5$.
- [A theta identity and a change of variable](ELEVEN.md) give the second formula and the $B_{11,3}$ half of (7.4), $B_{11,3}(27n+8)\equiv0\pmod3$. The $B_{7,6}$ half is separate.
- [A quadratic recursion](PROOF.md) gives the third formula and both parts of (7.1), $\overline P_{16,3}(27n+24)\equiv\overline P_{32,3}(81n+40)\equiv0\pmod3$. The product in the third formula also gives a [prime factor test](ARITHMETIC.md) for each coefficient.

The [second proof of the first two formulas](PREDICTIONS.md) uses modular forms and explicit Sturm bounds. The authors already indicate a Radu–Sellers approach to the weaker progressions. Their separately numbered Conjectures 7.1 and 7.2 concern different progressions. See the earlier public arguments for [7.1](https://github.com/aggie7375/solved-conjectures/commit/551ad42e180e81f373f7ebdb1bb77987c2f6691b) and [7.2](https://github.com/12fn/open-math-progress/commit/36bcd6b2dfc53753356ba248117379e96fcb64b8), and [Jandhyala](https://doi.org/10.5281/zenodo.25525569).

## Related identities

For the first formula put $M_4=f_2f_4/(f_1^2f_8)$. By (1.1) the full generating function is $M_4(q)/M_4(q^5)$. Thus the first display is equivalent to the $5n+1$ section of $M_4$ being $2f_1^2 f_4^3/(f_2 f_8)$ modulo five. The related [study cited as SC23](https://doi.org/10.1007/s41478-022-00464-4) treats overpartitions with regular overlined parts. We have not established whether it contains this extraction.

For the second formula, [Johnson and Fathima](https://arxiv.org/pdf/2612.39548) study the same counting function with different congruences. The right side is $2q^2\sum_{j\ge0}a_3(j)q^{11j}$, where $a_3$ counts 3-regular cubic partitions. The vanishing $a_3(3j+2)\equiv0\pmod3$ also follows from [Gireesh, Shivashankar and Mahadeva Naika, (9) and (11)](https://cs.uwaterloo.ca/journals/JIS/VOL23/Gireesh/gireesh1.pdf#page=3).

The arithmetic of the third product is classical. See [Berkovich and Yesilyurt, Corollary 4.2](https://arxiv.org/pdf/math/0611300#page=12). The third dissection identifies the overpartition subsequence with that product modulo three.

## Verification

Run these commands in this directory with Python 3.8 or later. Only the standard library is needed.

    python3 -IB rogers.py
    python3 -IB eleven.py
    python3 -IB verify.py
    python3 -IB independent.py
    python3 -IB sturm.py

The first two programs check finite polynomial identities for the first two dissections. The next two use different reductions for the third dissection and its companion modulo three. The last verifies the modular bounds and every required coefficient. Sample coefficients serve as error checks in the elementary arguments. No conclusion about an infinite series relies on extrapolation from those samples.

The [Lean results](FORMAL.md) verify conditional algebra and the extraction of coefficients. The product identities, dissection inputs and finite polynomial comparisons are established in the accompanying proofs and programs.
