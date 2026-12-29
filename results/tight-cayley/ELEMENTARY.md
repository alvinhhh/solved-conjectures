# Why a prime weighted cover has defect one

Here is an elementary proof of the prime obstruction in
[the cubic classification](CUBIC.md). It works for shifts on any
abelian group, including infinite groups. It uses the prime-period
argument of [Szegedy](https://doi.org/10.1109/SFCS.1998.743437)
in the polynomial form of [Horak and Kim, Theorem 16 and Remark 17](https://arxiv.org/pdf/1603.00051#page=9).
See also their [Corollaries 11–12](https://arxiv.org/pdf/1603.00051#page=6)
for ordinary tilings. Here repetitions are allowed among the shifts.

Let $D$ be a nonempty finite list of elements of an abelian group $H$.
Append $r>0$ zeros to obtain a list $(a_i)_{i\in I}$ of prime length
$p=|D|+r$. Suppose $f:H\to\{0,1\}$ satisfies

$$
  \sum_{i\in I} f(x+a_i)=r\qquad (x\in H).
$$

Then **$r=1$**. The arrangement of the entries, their distinctness
and generation of $H$ are immaterial.

## Dilation

Write $T_a g(x)=g(x+a)$ and $A=\sum_i T_{a_i}$. For any prime $q$,
expanding the $q$th power of a sum of commuting shifts modulo $q$ gives

$$
  \sum_i f(x+q a_i) \equiv A^q f(x) = p^{q-1}r \pmod q .
$$

For $q=p$ the sum is a multiple of $p$ between $0$ and $p$. Thus
all $p$ summands coincide, and a zero shift identifies the common
value as $f(x)$. In particular $p a_i$ is a period for each $i$.

For $q>p$ the sum lies in $[0,p]$, so the congruence makes it a
constant $c$, independent of $x$. Apply $A$ to this new equation,
or apply $\sum_i T_{q a_i}$ to the old one. Commutation gives
$pc=pr$, hence $c=r$. Iterating works for any positive multiplier
all of whose prime divisors exceed $p$.

This large-prime step is also an immediate application of
[Greenfeld and Tao, Lemma 3.1(i)](https://arxiv.org/pdf/2010.03254#page=10).
For fixed $x$ take the set of negative coordinate vectors in
$\mathbb Z^I$ and the function $g(n)=f(x+\sum_i n_i a_i)$. This
keeps repeated shifts distinct before projecting to $H$.

For $1\le t<p$ take a positive integer $m$ congruent to $t$ modulo
$p$ and to $1$ modulo $(p-1)!$. Such an $m$ exists by the Chinese
remainder theorem and has only prime divisors larger than $p$.
The periods let us replace $m$ by $t$. We have proved

$$
   \sum_i f(x+t a_i)=r \qquad (x\in H,\ 1\le t<p).
$$

## The line count

Fix any $s$ in $D$. When $f(x)=1$, the appended zeros already account
for the entire right side, so $f(x+ts)=0$ for $1\le t<p$. For every
$y$ at most one term of $f(y+js)$, $0\le j<p$, is one. Indeed the
difference of any two such indices would contradict the preceding
vanishing, even if points of the progression repeat.

Now sum the original equation over $x=js$, $0\le j<p$. For each
$i$ the progression starting at $a_i$ contributes at most one.
Consequently $pr\le p$, proving the claim.

In a tight embedding use $D=S$, $r=d-k$, $f=1_W$. Every visible
vertex has exactly $r$ neighbors in $W$, and at each omitted vertex
only the $r$ zero shifts contribute. Thus $2d-k$ prime implies $d=k+1$.
For a cubic input this rules out $d=5$.

The proofs in Lean are [the prime expansion](../../lean/TightFrobenius.lean),
[the large multipliers](../../lean/TightDilate.lean),
[the periods and all dilations](../../lean/TightPeriod.lean),
[the line count](../../lean/TightPrime.lean), and
[the graph corollaries](../../lean/TightPrimeGraph.lean).
