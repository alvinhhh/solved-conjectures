# A closed formula for the tilt and the denominator

Use the [uniform construction](UNIFORM.md) after choosing the orientation with $F\le q/2$. In this note $A_n=a_{6n}$, $x_n=2^n-1$ as in the [word calculation](WORD.md), and $Z=q\mu$. Then
$$
 Z=\max(-3\ell,3gF-4\ell),\qquad
 B=\operatorname{lcm}\left(F,\frac{4\ell q+HZ}{\gcd(q,Z)}\right)
$$
where $B$ is the least common denominator of the grid vector. Thus the tilt needs no enumeration of triples. In particular $B\ge T\ge\ell>42g$.

## The largest complementary sum

It suffices to prove
$$
 V(u)+V(v)+V(w)\le 5\ell
 \qquad (0\le u\le v\le w,\quad u+v+w\le H)
$$
at integer arguments. We will also give a witness of equality when the extra bound on $Z$ is needed.

**A bound on decreases.** Over any forward displacement in $[0,p+D]$ the value of $V$ drops by at most $18g$. Over a displacement of at least 24 it cannot drop at all.

To see this, $a_i\le a_j$ for $j-i\ge4$. In one block the only nontrivial comparisons at distance at least four start at residues 0 or 1. In the next block, residue 0 dominates the previous residues through 2, and each residue from 1 onward dominates the whole preceding block since $A_{n+1}+x_{n+1}=A_n+4x_n+1$. Two blocks later the start alone suffices. For an $h$-fold convolution the same comparison holds over distance at least $4h$. Given a minimizing tuple for the larger index, truncate each digit $r$ to capacity $\max(0,r-4)$. The sum of these capacities is at least the smaller target. Fill to that target within the capacities. Each new digit costs at most the corresponding original digit.

This proves the large-distance assertion separately on the three word intervals, even for reversed words with negated heights. On $[0,D]$ the first ramp enters the reversed third word. If the later point is at least 12 steps into this word it is no lower than the join value. Otherwise, for a gap of 24 or more the earlier point lies at least 13 steps down the preceding ramp, more than the maximum possible dip $3(6g-A)\le9g$ below the join. On $[p,p+D]$ the input enters the rising join and the join enters the reversed second word. For the former transition use distance 4 back from the input endpoint, or at most $6g-A\le3g$ excess if closer. For the latter use distance 8 into the second word, or at most $2(6g-A)\le6g$ dip if closer. The remaining distance on the linear segment compensates in each case. The input maximum $\ell+6g$ lies below the second word's minimum $2\ell-12g$. Crossing the intervening $\ell$ plateau between the third word and the input causes no decrease. The bound $18g$ for arbitrary displacements follows from the same ranges and the increasing linear segments.

**Case $w\ge2p$.** Put $z=H-w\in[u+v,p+D]$. Then $u\le p$. If $u\ge24$, the preceding bound gives $V(v)\le V(z)$ and $V(u)\le\ell$. Otherwise $V(u)\le23g$ and $V(v)-V(z)\le18g$. In both cases $V(u)+V(v)-V(z)\le\ell$. Apply reflection.

**Case $w\le2p$.** All values are at most $2\ell$, so $u\le p$ suffices. If $u>m$ then all three arguments lie on the join since $w\le H-2m=m+K$. Their height sum is at most $4\ell$. Otherwise write $u=p+i$, $0<i\le L$. When $v\le m+K$ we have $V(v)\le2\ell-2A$, both on the join and on the earlier inputs. Since $a_i\le6g\le2A$, the desired inequality follows.

If both $v,w\ge m+K$, then $v,w\le H-(p+i)-(m+K)<p+D$. Write them as $H-2p-j,H-2p-k$. Thus $j,k\le2L$ and $j+k\ge D+i$. Consequently $j\ge L+K+i$, so both entries forming $b_j$ have indices at least $i+4$. In particular $b_j\ge a_i$, proving the bound.

When $3gF\le\ell$, we have $F\le16$ by $\ell\le46g$. The hypotheses give $p\ge 2D+F$ since $q\ge320N\ge7D+4F$. Set
$$
 u=D,\qquad v=p+D,\qquad w=2p-D-F.
$$
These sum to $H-F$. The last two points lie in the middle flat, so the sum of the heights is $5\ell$. When $3gF>\ell$ the slope bound already exceeds $-3\ell$. This proves the formula for $Z$ in all cases.

## Arithmetic

On the long arc the ordinates have common denominator $4\ell q+HZ$ with numerators $qV(i)+Zi$. The gcd of these numerators divides $Z$ by taking the increment at $p$. It divides $q$ by subtracting that increment from the one at $p+6$. Conversely every numerator and the common denominator are divisible by $\gcd(q,Z)$. The complementary arc has least denominator $F$ from the ramp, proving the claimed lcm.

## Slopes

For $F$ in the chosen orientation, multiply the slopes in the grid coordinate by $T$. The input contributes
$$
 \{\mu+x_i,\ \mu-3x_i:0\le i<N\}.
$$
Only $x_0=0$ gives a repeated value, so this set has $2N-1$ elements. The transfer property for both convolutions shows that their steps occur among the input steps. Reversing a list while subtracting its heights from a constant preserves slope. The flat pieces and joins already use slopes in this set after tilting.

The other arc contributes $-T/F$. This equals the least input slope when $3gF\ge\ell$ and is strictly smaller otherwise, by the formula for $Z$. Hence the number of slopes is $2N-1$ in the first case and $2N$ in the second. Rescaling the domain and reversing its orientation preserve the count.
