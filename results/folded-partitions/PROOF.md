# Counting folded partitions

[Question and verification](README.md)

Robert Schneider and Faria Tasnim ask for closed formulas for the two columns of [Table 1](https://arxiv.org/pdf/2612.31666v1#page=12) in [footnote 1 on page 11](https://arxiv.org/pdf/2612.31666v1#page=11). We give a finite binomial sum for each count and a rational generating function for each Durfee size. The key is to record successive gaps modulo the fold period. One extra period at a gap suffices to compensate for any number of simultaneous violations across that boundary.

The strip description follows their Definitions 2.1 and 2.3. Their [Lemma 3.4 and Theorem 3.5](https://arxiv.org/pdf/2612.31666v1#page=10) give the allowed residues and the local compensation criterion. The restricted arm and leg partitions for $C$ are already described [after Theorem B](https://arxiv.org/pdf/2612.31666v1#page=2), with the paired arrays in Theorem 3.9. The one-sided product for $C$ below is a direct counting consequence. For $P$ a boundary can require compensation in several rows. We find the least admissible quotient for all those rows at once.

## A gap decomposition

For a nonempty partition of Durfee size $d$, write $a_i=\lambda_i-d$, $b_j=\lambda'_j-d$ for $1\le i,j\le d$. The pair of weakly decreasing nonnegative vectors $a,b$ is unrestricted and determines the partition, of size $d^2+|a|+|b|$. Set $a_{d+1}=b_{d+1}=0$ and $m=2d$. A folded strip of length $u$ visits the positions in the periodic word
$$
 d,d-1,\ldots,1,1,2,\ldots,d
$$
for its first $u$ letters. Let $f_h(u)$ count visits to $h$. In particular $f_h(u+m)=f_h(u)+2$. The folded height at $(i,j)$ is
$$
 1+f_j(a_i)+f_i(b_j).
$$
The count $P_d(n)$ requires these heights to be weakly decreasing in both directions. The count $C_d(n)$ requires every strip profile separately to be weakly decreasing. In both cases we count original partitions, including distinct partitions with the same height array.

Take two arbitrary words $r,s\in\{0,\ldots,m-1\}^d$ of **successive gap residues**, and write
$$
 A_i=\sum_{k=i}^d r_k,\quad B_i=\sum_{k=i}^d s_k,\qquad
 W(r)=\sum_{k=1}^d k r_k.
$$
Use least nonnegative remainders. For $1\le j<d$ let $e_j(r,s)$ equal one if some $i$ satisfies
$$
 A_i\bmod m=d-j,\qquad f_i(B_j)=f_i(B_{j+1}),
$$
and zero otherwise. Set $e_d=0$ and
$$
 S(r,s)=\sum_{j=1}^{d-1}j\big(e_j(r,s)+e_j(s,r)\big).
$$
Write $G(r)$ if every $A_i\bmod m$ belongs to $\{0,d,d+1,\ldots,m-1\}$. All these tests involve just two bounded words.

**Theorem.** With $D_d(q)=\prod_{j=1}^{d}(1-q^{mj})^2$, one has
$$
 \sum_n P_d(n)q^n=
 \frac{\sum_{r,s} q^{d^2+W(r)+W(s)+m S(r,s)}}{D_d(q)},\qquad
 \sum_n C_d(n)q^n=
 \frac{q^{d^2}\left(\sum_{r:G(r)}q^{W(r)}\right)^2}{D_d(q)}.
$$
In particular the numerator for $P_d$ has exactly $m^{2d}$ terms counted with multiplicity, one for every pair of residue words. The numerator for $C_d$ has $(d+1)^{2d}$, since suffix summation modulo $m$ is invertible.

**Proof.** Uniquely write the successive gaps as $a_j-a_{j+1}=r_j+m u_j$ and $b_j-b_{j+1}=s_j+m v_j$ with $u_j,v_j\ge0$. Along row $i$, the difference of the horizontal strip counts in columns $j,j+1$ is negative exactly when $A_i\bmod m=d-j$, and is then $-1$. Indeed each whole period contributes two visits to each column, and only a nonempty proper initial segment of the descending half of a period can cause an increase. The other contribution to the difference is
$$
 f_i(b_j)-f_i(b_{j+1})=f_i(B_j)-f_i(B_{j+1})+2v_j.
$$
The first difference on the right is nonnegative. Consequently **all** row inequalities across this boundary together are equivalent to $v_j\ge e_j(r,s)$. Even if several rows need compensation, a single additional period suffices simultaneously. Transposition gives precisely $u_j\ge e_j(s,r)$ on the other side. Adding the required periods creates no new ascents, as it leaves all residues unchanged. Removing these forced periods gives a bijection onto the two words and $2d$ arbitrary nonnegative integers. Each extra period at gap $j$ costs $mj$ cells. Summing the geometric series proves the first formula. For $C_d$, the necessary and sufficient conditions are $G(r),G(s)$, with no forced periods. This proves the second formula. $\square$

An alternative one-sided factor for $C_d$, writing $(z;z)_t=\prod_{i=1}^{t}(1-z^i)$, is
$$
 \sum_{\substack{(t_h)_{h\in H}\ge0\\\sum t_h=d}}
 \prod_{h\in H}\frac{q^{ht_h}}{(q^m;q^m)_{t_h}},
 \quad H=\{0,d,\ldots,2d-1\}.
$$
This counts the multiplicities of lengths in each admissible residue class, including zeros used for padding. Square the factor and multiply by $q^{d^2}$.

## Finite formulas with no coefficient extraction

Set $L=m\,\mathrm{lcm}(1,\ldots,d)$, and let $T$ range over all $2d$ integers $0\le t_{j,\ell}<L/(mj)$ for $1\le j\le d,\ \ell=1,2$. Put $V(T)=\sum_{j,\ell}mj t_{j,\ell}$. Let $B_d(x)=\binom{x+2d-1}{2d-1}$ for nonnegative integer $x$, and zero otherwise. Then, for $n\ge1$,
$$
 P(n)=\sum_{d=1}^{\lfloor\sqrt n\rfloor}\ \sum_{r,s,T}
 B_d\left(\frac{n-d^2-W(r)-W(s)-mS(r,s)-V(T)}{L}\right).
$$
For $C(n)$ use the same sum with $G(r),G(s)$ and omit $mS(r,s)$. Indeed, divide each free gap quotient by $L/(mj)$, retaining the remainder $t_{j,\ell}$. The remaining $2d$ quotients contribute equal units of size $L$ and stars and bars gives the formula. The empty partition contributes one to both counts if $n=0$. For computation the original rational forms are much smaller.


## Asymptotics for fixed Durfee size

Here $H=\{0,d,\ldots,2d-1\}$. Let $p_d(n)$ count all partitions of size $n$ with Durfee size $d$. For each fixed $d\ge3$,
$$
 \frac{P_d(n)}{p_d(n)}=1-\frac{\kappa_d}{n}+O_d(n^{-2}),
 \qquad \kappa_d=m(m-1)d(d-1)
 \frac{1}{m^2}\sum_{b,t=0}^{m-1}\left[1-(1-1/m)^{U(b,t)}\right],
$$
where $U(b,t)$ is the number of distinct positions in $[d]$ **missed** by letters $b+1,\ldots,b+t$ of the periodic word. The constant is strictly positive from the terms $t=0$. In comparison, for fixed $d\ge1$,
$$
 \frac{C_d(n)}{p_d(n)}=
 \frac{\#\{(h_1,\ldots,h_m)\in H^m:\ \sum h_i\equiv n-d^2\pmod m\}}{m^{m-1}}+O_d(1/n)
 \ \le\ \left(\frac{d+1}{2d}\right)^{2d-1}+O_d(1/n).
$$
Thus for each fixed $d\ge3$, almost all partitions of Durfee size $d$ fold to plane partitions, while the limiting upper bound for doing so with no compensation decreases exponentially in $d$. The estimates are not asserted uniform in $d$.

**Proof.** Write $F(k)=[z^k]\prod_{j\le d}(1-z^j)^{-2}$. At 1 the generating function has pole order $m$ with leading factor $1/(d!)^2$, and all other poles have order at most $2\lfloor d/2\rfloor$. Expanding the partial fractions gives
$$
 F(k)=\frac{k^{m-1}}{(m-1)!(d!)^2}+O_d(k^{m-2}),\quad
 F(k)-F(k-S)=\frac{S k^{m-2}}{(m-2)!(d!)^2}+O_d(k^{m-3})
$$
for $d\ge2$ and $S$ bounded in terms of $d$. For the difference use the factor $1-z^S$, or subtract the polynomial contributions of the pole at 1 directly. For $d=1$, both proportions equal 1.

For a pair of words with $W(r)+W(s)\equiv n-d^2\bmod m$, set $k=(n-d^2-W(r)-W(s))/m=n/m+O_d(1)$. It contributes $F(k)$ unrestricted and $F(k-S)$ when folding is required. The list of suffix residues of the two words is uniform among the $m^{m-1}$ lists with prescribed total residue. This proves the formula for $C_d$ directly, since the last residue is determined by the others. For $P_d$, the relative deficit is $m(m-1)\mathbb E[S]/n+O_d(n^{-2})$ under that uniform distribution.

If $d\ge3$, all $d$ arm residues and the two leg residues $B_j,B_{j+1}\pmod m$ are independent and uniform, because there is at least one unused leg residue to impose the sum. In particular $b=B_{j+1}\bmod m$ and $t=s_j$ are independent and uniform. Given them, the indices with no extra vertical visit at the boundary are exactly the $U(b,t)$ missed positions. Each corresponding arm independently has probability $1/m$ of needing compensation there. This gives the stated average for each $e_j$. Add the transpose and use $2\sum_{j<d}j=d(d-1)$. $\square$
