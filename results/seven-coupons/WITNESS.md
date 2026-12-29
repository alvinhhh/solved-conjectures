# No common comparison for omitted triples

**Theorem.** In the seven-coupon model with three omissions per draw, there is a law for which **no single member** of the family in [Zderzhikov and Shabanov, §8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38) matches or exceeds its completion probability at every deadline. Draws 3 and 380 already suffice. The result holds even if the four complementary probabilities may be unequal.

**Prior result.** [TrureTuring, Theorems 1.1–1.5](https://github.com/the-omega-institute/trureturing/blob/5de34377ad71bb9762b3c97e08b7bed3d103dffa/Blueprint/D5/S3/Combinatorics/Probability/CouponMissingTripleCounterexample.md) proved the negative answer with two atoms of mass $47/100$ and six of mass $1/100$, using draws 3 and 400. The [written proof](https://github.com/the-omega-institute/trureturing/issues/47384) covers unequal complementary weights and records a [323-draw variant](https://github.com/the-omega-institute/trureturing/issues/47384#issuecomment-8087847222). [TrureTuring #47399](https://github.com/the-omega-institute/trureturing/pull/47399) formalized the canonical 400-draw counterexample. The argument below uses the same support, gives a range of weights, and specializes to draws 3 and 380 at $v=1/96$. We claim no priority for the negative answer.

## Two sides with one shared coupon

Choose $0<v<1/54$. Use this law independently in every round.

| Omitted triple | Probability of each triple |
|---|---:|
| $123,456$ | $1/2-3v$ |
| $127,137,237,457,467,567$ | $v$ |

The sides $1237$ and $4567$ each have total mass $1/2$. Each of the first six coupons has omission probability $m=1/2-v$. The seventh has omission probability $6v<m$.

Write $F_k$ for the probability of failure by draw $k$, meaning that the intersection of all $k$ omitted triples is nonempty. Three triples on the same four-point side always intersect. In a mixed list, a common coupon can only be 7. Therefore
$$
 F_3=2(1/2)^3+(6v)^3-2(3v)^3=\tfrac14+162v^3.
$$

Now give any one triple mass $h$, with all other mass on triples in its four-point complement. Its failure probability at three is
$$
 f_3(h)=h^3+(1-h)^3=\tfrac14+3(h-\tfrac12)^2.
$$
Indeed a mixed list succeeds, and each unmixed list fails. As $f_3(m)-F_3=3v^2(1-54v)>0$, every comparison matching or beating this law at three must have $h>m$. But repeating the distinguished triple forces failure with probability at least $h^k$, while a union bound over the seven coupons gives $F_k\le7m^k$. Thus every such comparison eventually loses.

## Two explicit deadlines

Set $v=1/96$. Then
$$
 m=47/96,\qquad F_3=4099/16384=f_3(63/128).
$$
A comparison with at least as high a completion probability at three must have $h\ge63/128$, so $h/m\ge189/188$. The binomial theorem gives
$$
 (189/188)^{380}>\sum_{j=0}^4 2^j/j!=7.
$$
For $1\le j\le4$ each numerator factor in $380\cdot379\cdots(381-j)$ is at least $377>2\cdot188$. Hence $h^{380}>7m^{380}\ge F_{380}$. No labeling or choice of probabilities in the proposed family can satisfy both comparisons. This is consistent with a different comparison working at all [sufficiently late deadlines](TAIL.md).

## Verification

[SevenSurvival](../../lean/SevenSurvival.lean) defines the failure probability recursively from the remaining coupons. After omitting $X$, the remaining set $S$ becomes $S\cap X$. It proves the union and repetition bounds and identifies the three-draw probability with the finite event sum. [SevenFans](../../lean/SevenFans.lean) defines the eight weights, numbering the coupons from 0 to 6, and [SevenFanEvents](../../lean/SevenFanEvents.lean) computes their three-draw failure. [SevenWitness](../../lean/SevenWitness.lean) proves the two strict alternatives in `SevenCoupons.fan_obstruction` and the negative answer in `SevenCoupons.no_common_law`. The numerical comparison uses $380=19\cdot20$, $(189/188)^{19}\ge221/200$ and $(221/200)^{20}>7$.

The optional [exact check](witness.py) enumerates the 512 ordered three-draw outcomes and computes failure at 380 by inclusion-exclusion.
