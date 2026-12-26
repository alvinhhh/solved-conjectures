# Adjacent comparisons in frustrated parking functions

Joshua Hallam, Jenson Molebash and Chris Porter ask for the distribution of ascents, descents and plateaus in [*Parking with Frustrated Drivers*, Question 4.2, p. 19](https://arxiv.org/pdf/2609.35638v1#page=19) (v1, 28 September 2026). The answer below gives a recurrence for their joint distribution, refined by the lucky cars. It also gives a finite sum for the plateau polynomial. [MEANS.md](MEANS.md) evaluates all three means. The [joint limit](LIMIT.md) includes the asymptotic independence of the plateau count and the normalized ascent count.

A car parks at its preference if possible. Otherwise it takes the **largest** still vacant spot strictly to the right of its preference. A word $a=(a_1,\dots,a_n)$ on $[n]$ is successful if all $n$ cars park. A lucky car parks at its preference. A lucky spot holds a lucky car. We compare the *preferences* of successive cars, as in the weakly increasing and weakly decreasing subfamilies in the paper. There are no end comparisons. Put
\[
 A=\#\{i<n:a_i<a_{i+1}\},\qquad D=\#\{i<n:a_i>a_{i+1}\},\qquad
 P=\#\{i<n:a_i=a_{i+1}\}.
\]
For $n\ge1$, let $F_n(x,y,z;u)$ be the sum of $x^Ay^Dz^Pu^{\#\mathrm{lucky}}$ over the successful words.

## 1. A code with local comparisons

**Theorem.** Successful words correspond bijectively to sequences of pairs $(h_i,r_i)$ satisfying
\[
 (h_1,r_1)=(1,1),\qquad 1\le h_{i+1}\le h_i+1,\qquad 1\le r_i\le h_i.
\]
Car 1 is lucky. Car $i+1$ is lucky exactly when $h_{i+1}=h_i+1$. The comparison at $i$ is
\[
\begin{array}{rl}
 \text{ascent} & r_i< r_{i+1},\\
 \text{plateau} & r_i=r_{i+1}\ \text{and}\ h_{i+1}\le h_i,\\
 \text{descent} & \text{otherwise}.
\end{array}
\]
The heights are those just after the up steps of the Dyck path of Definition 2.10 in the source. The ranks specify a labeling adapted to adjacent comparisons.

**Encoding.** Keep a boundary $b$ initially $n+1$. Change it only at an unlucky car, setting it to the spot taken by that car. All spots at least $b$ are occupied. All occupied spots below $b$ hold lucky cars, since the unlucky spots strictly decrease. Every successful preference is below the boundary just before its car arrives, since otherwise the car could neither park there nor move right. After the arrival its preference is still below the updated boundary.

After car $i$, keep the occupied spots strictly below $b$ in increasing order. Let $h_i$ be their count and $r_i$ the rank of $a_i$ in this list. There are $i$ occupied spots, so $h_i=i-(n+1-b)$. A lucky arrival inserts a new distinct spot into the list. An unlucky arrival takes the current largest vacancy $t<b$, discards from the list the $b-1-t$ occupied spots above $t$, and repeats the preference of a remaining spot below $t$. It must leave at least one list entry. These are exactly the height constraints. On insertion at rank $s$, the previous preference is smaller precisely when its old rank is less than $s$, and equality of preferences is impossible. On repetition the discarded entries form a final segment. If the previous preference was discarded it is larger than every survivor. Otherwise it has its old rank. This proves the comparison rule in all cases.

**Decoding.** Maintain an ordered list of symbols, initially empty. A symbol stands for a lucky spot, and can occur in the word multiple times. Keep $b=n+1$ initially. Treat $h_0=0$.

* On a rise, insert a new symbol at rank $r_i$ and write it as the preference of car $i$.
* Otherwise put $c=h_{i-1}-h_i$. Remove the $c$ largest symbols in decreasing order and assign them, in that order, the spot values $b-1,b-2,\ldots,b-c$. Reserve the spot $t=b-c-1$ for unlucky car $i$, set $b=t$, and write as its preference the symbol of rank $r_i$ among the survivors.
* At the end assign the remaining symbols the values $1,\ldots,h_n$ in increasing order. Substitute every symbol's value throughout the word.

Indeed, after car $i$ the maintained boundary equals $n+1-i+h_i$, so no reserved spot falls outside $[n]$ and at the end $b=h_n+1$. Each new assignment uses a disjoint interval. Every surviving symbol and every subsequently inserted symbol receives a value below the new boundary. Removing only from the largest end ensures that any two symbols present together have their indicated order in the final assignment. At any rise the spot assigned to the new symbol has never been occupied. At a non-rise, the reserved spot $t$ is vacant, all larger spots are occupied, and the preferred survivor already occupies its spot strictly below $t$. Thus the parking process uses exactly the reserved spots at the prescribed times. In the forward construction the discarded spots are precisely the consecutive occupied spots just below the old boundary, so every assigned value is forced. The procedures are inverse. $\square$

For example, the source's word $(2,1,2,3,1,6,3,1)$ has heights $(1,2,2,3,3,4,3,3)$ and ranks $(1,1,2,3,1,4,3,1)$. Its first comparison is a descent despite the equal ranks. The second car inserts a new smallest preference.

### Equivalent insertion rule

The proof in Lean uses a second description of the same labeling. Number spots and ranks from zero, keeping the height unchanged. Decode from left to right on a street with exactly as many spots as arrivals so far. Let $h$ be the previous height, initially zero, and $(t,r)$ the next label, so $t\le h+1$ and $0\le r<t$. Create one new spot at
$$
 p=\begin{cases}r& t=h+1,\\ t& t\le h.\end{cases}
$$
Increase each old preference at or above $p$ by one. Append preference $r$. The old run still takes the same spots after relabeling. Indeed, $p\le h$ lies at or below the smallest previously unlucky spot, with $h$ equal to the old street length when there was no such spot. Every old unlucky choice therefore stays above the new vacancy. The last car parks at the remaining vacancy $p$, and it is lucky precisely when $t=h+1$. The resulting boundary, in zero-based coordinates, is $t$.

Conversely, remove the last car and close the gap at its spot. That spot was vacant before the last step. Each earlier unlucky car took the greatest available spot, hence it took a spot above the gap. Every earlier preference avoids the gap. Closing the gap preserves each earlier step and decreases the boundary by one. This determines the previous run and recovers the label uniquely. The increasing relabeling preserves all earlier comparisons. The comparison just added compares the relabeled previous rank with $r$, giving exactly the table in §1.

## 2. Joint distribution

Let $B_i(h,r)$ be the total weight of length-$i$ codes ending with the indicated pair, with $B_1(1,1)=u$. Count each code once at this stage, independently of how many extensions it has. Unlisted entries are zero. For $1\le s\le t\le i+1$ set
\[
 B_{i+1}(t,s)=
 u\left(x\sum_{r<s}B_i(t-1,r)+y\sum_{r\ge s}B_i(t-1,r)\right)
 +\sum_{h=t}^{i}\left(
 x\sum_{r<s} B_i(h,r)+z B_i(h,s)+y\sum_{r>s}B_i(h,r)\right).
\]
Then
\[
 \boxed{F_n(x,y,z;u)=\sum_{1\le r\le h\le n}B_n(h,r).}
\]
Use $F_0=1$ if the empty word is included. The first term is the unique possible predecessor height for a lucky arrival. The other terms are all possible predecessor heights for a repeated preference. The code proves both exhaustiveness and absence of multiplicities. Taking $u=1$ answers Question 4.2. Replacing $x,y,z$ by position-specific weights and $u$ by a car-specific weight also counts any prescribed pattern of comparisons and lucky positions.

For each layer, form $S(t,r)=\sum_{h\ge t}B_i(h,r)$ by downward summation. Prefix and suffix sums in $r$ for the rows of $B_i$ and $S$ give each entry of the next layer in a constant number of ring operations. This uses $O(n^3)$ ring operations and $O(n^2)$ ring elements with rolling layers. Counting operations on expanded coefficients or bits would require additional factors.

For example,
\[
 F_3(x,y,z;1)=x^2+7xy+y^2+2xz+3yz+z^2.
\]
For $n=4$, the marginal coefficient lists from degree zero upwards are $(14,61,29,1)$ for ascents, $(8,59,37,1)$ for descents and $(59,36,9,1)$ for plateaus.

## 3. A finite sum for plateaus

Set $T_{n,k}=\sum_a\binom{P(a)}k$ for $0\le k<n$. Then
\[
 \boxed{\displaystyle T_{n,k}=
 \frac1{k!}\sum_{j=0}^{n-k-1}\frac{(n-k-j)(n+j-1)!}{2^j j!},\qquad
 F_n(1,1,z;1)=\sum_{k=0}^{n-1} T_{n,k}(z-1)^k.}
\]

**Matching construction.** Use each height sequence to draw a Dyck path. Start with an up step $U_1$, place $h_i+1-h_{i+1}$ down steps between $U_i$ and $U_{i+1}$, and end with $h_n$ down steps. Pair each up step with a later down step, processing the up steps from right to left. At $U_i$ the available down steps to its right number exactly $h_i$, since each subsequent up step has already used one. Thus each choice in $[h_i]$ can be turned into a mate.

When $i<n$ and $h_{i+1}\le h_i$, put the available down steps to its right in increasing position order and give the first one the label $r_{i+1}$, then label the rest in increasing order with the remaining elements of $[h_i]$. In all other cases simply use increasing labels. Match $U_i$ to the down step labeled $r_i$. The special labeling is valid because $r_{i+1}\le h_i$ in that case. The immediately following down step is necessarily available. This is invertible by the same right-to-left scan, since $r_{i+1}$ has already been recovered. Every perfect matching determines its Dyck path by marking smaller endpoints up and larger endpoints down. Hence we obtain all perfect matchings of $[2n]$ exactly once.

In this bijection a plateau at $i<n$ is exactly an adjacent pair with smaller endpoint $U_i$. The pair starting at the **last** up step must be excluded even if adjacent. On a rise the two up steps are consecutive, so no adjacent pair begins at the first of them.

**Marked adjacent pairs.** Delete $k$ marked eligible adjacent pairs. The matching left on $2m$ vertices, $m=n-k\ge1$, retains the original last up step. If that up step has position $\ell$, reinsertion places $k$ indistinguishable consecutive pairs in the $\ell$ gaps strictly before it, allowing any multiplicity. There are $\binom{\ell+k-1}{k}$ choices. Each order-preserving deletion and reinsertion recovers the distinguished pairs, even if other adjacent pairs are unmarked.

Write $d=2m-\ell$. The $d$ vertices following the last up step must all close pairs. There are $d$ choices for the mate of that last up step, then $(\ell-1)!/(\ell-d)!$ injections assigning the remaining closers to earlier vertices, then $(2m-2d-1)!!$ pairings of the unused vertices, with $(-1)!!=1$. The product is
\[
 \frac{d(2m-d-1)!}{2^{m-d}(m-d)!}.
\]
Multiply by the reinsertion count and sum over $1\le d\le m$. Substituting $j=m-d$ gives the displayed sum. The polynomial follows by expanding $z^P=(1+(z-1))^P$. $\square$

## Related constructions

The [outcome-fiber result](https://github.com/SCOPE-Science/SCOPE2026/blob/bd9bd34ead757497eebd9a525afb81a921790090/2026/10/25/outcome-fibers-and-modal-parking-orders-of-frustrated-parking-fu--0c01af7493c0/RESULT.md) counts words with a prescribed final parking order. That order alone does not specify adjacent comparisons. For example, $(1,1)$ and $(1,2)$ have the same parking order. [Construction C in the discussion of Question 4.1](https://github.com/the-omega-institute/trureturing/issues/26453) already uses ranks among eligible car positions for a different statistic. Here the rank of a preference in the list ordered by spot gives the local update for Question 4.2.
