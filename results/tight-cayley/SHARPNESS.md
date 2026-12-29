# When the quotient needs arbitrarily high order

The strict inequality $m<p(r+2)$ in the
[small-quotient criterion](COMPOSITE.md) is sharp for **every prime**.
At equality the least possible exponent $j$ in the balanced projection
can be arbitrarily large, even in cyclic hosts of fixed degree for each
prime.

Fix a prime $p$ and any $j\ge2$. Use the parameters

$$
 r=1\text{ if }p\ne3\quad\text{or}\quad
 r=2\text{ if }p\ne2,
 \qquad q=r+2,\qquad M=p^{j-1}.
$$

In $\Gamma=\mathbb Z/(pM)\times\mathbb Z/q$ write $R$ for the subgroup
of the second factor of order $r$. Thus $R=\{0\}$ when $q=3$, and
$R=\{0,2\}$ when $q=4$. Take the steps

$$
 \begin{aligned}
 S_0&=\{(aM,u):1\le a<p,\ u\in R\},\\
 S_+&=\{(1+aM,1):0\le a<p\},\qquad S_-=-S_+,\\
 S&=S_0\cup S_+\cup S_-.
 \end{aligned}
$$

The three subsets are disjoint by their second coordinates, even when
$p=2$. None contains zero. Their union is symmetric and contains the
generator $(1,1)$ because $\gcd(p,q)=1$. Thus the host is cyclic and
connected, of degree $d=(p-1)r+2p$.

Omit
$$
 W=\{0,1,\ldots,M-1\}\times R .
$$
These first coordinates form a complete set of representatives modulo
$M$. For an omitted vertex, a nonzero multiple $aM$ leaves that set,
and the steps of either sign with second coordinate $\pm1$ leave $R$.
Thus $W$ is independent.

For a visible vertex whose second coordinate lies in $R$, the first
coordinate is outside the chosen representatives. Exactly one nonzero
$a$ modulo $p$ takes it back by adding $aM$, and all $r$ corresponding
steps work. The other steps cannot reach $W$. For a vertex with second
coordinate outside $R$, no step in $S_0$ works. Exactly $r$ of the two
signs $\pm1$ take its second coordinate into $R$. Each such sign gives
exactly one step taking the first coordinate into the representative
set. Hence every visible vertex has precisely $r$ omitted neighbors.

The visible degree is $k=d-r$, the padded length is $m=d+r=p(r+2)$
and $p$ divides $b=m/\gcd(m,r)$. The visible part is connected since
$d>2r$ by [the detour argument](COMPONENTS.md). Independence and
regularity give tightness.

Project onto the first coordinate. Adding $r$ zero steps makes all $p$
lifts of zero modulo $M$ occur $r$ times each. Each sign contributes
uniformly on the lifts of its residue, including when those residues
coincide. Thus the required equal multiplicities hold at order $p^j$.

For $1\le l<j$, any surjection to $\mathbb Z/p^l$ is reduction of the
first coordinate followed by multiplication by a unit, since the
second factor has order coprime to $p$. Units preserve the condition
on lifts. Before multiplying by a unit the padded images consist of
$pr$ zeros and $p$ copies of each of $1,-1$. For $l=1$ and $p=2$ the
two counts are $2,4$. For $l=1$ and $r=2$ the counts at $0,1$ are $2p,p$. For
$l=1$, $r=1$ and $p>3$, residue 2 never occurs. For $l\ge2$ the lifts $0$ and $p^{l-1}$ of zero have counts
$pr,0$. None of these smaller quotients works.

For $r=1$ the omitted set is a perfect code. The padded set projects
to three consecutive points of the cycle of order $3M$ on factoring
out the first-coordinate subgroup of order $p$. It consists of whole
cosets of this subgroup. The construction is a special case of the
periodic reduction in
[Cameron, Yap and Zhou, Lemma 4.9](https://arxiv.org/pdf/2507.11871#page=15).
The quintic case $p=2$ also falls under the classification by
[Yang, Ma and Zeng](https://arxiv.org/pdf/2207.06743#page=3).
The calculation above concerns the first balanced order.
