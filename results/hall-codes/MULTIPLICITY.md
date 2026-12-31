# The overlap distribution of prime-index lifts

Keep a local series $s$ and a prime $p$ allowed by the
[proper subgroup formula](SUBGROUP.md). How many different
lifts at this prime can count the same code? The whole distribution
is a finite matrix rank distribution. In particular it depends on
the series through very little data.

Put
$$
 V=G/(T_s+pG),\qquad Y=(D+T_s+pG)/(T_s+pG)\le V,\qquad
 a=\dim Y,\quad b=\dim(V/Y),\quad \ell=r-1-b.
$$
Dimensions are over $\mathbf F_p$. Thus $a\ge 1$ and $b\le r-1$,
since the $r-1$ nonzero cosets of $D$ have images spanning $V/Y$.
Let $\mathcal B_s$ consist of all normalized codes satisfying the
local tests in [(1) of the classification](LIFTS.md) on each coset,
without any requirement $B\subseteq K$.

**Theorem.** The set $\mathcal B_s$ has $m^{r-1}w_D(s)^r$ members.
For $B$ chosen uniformly from it, the number of prime-index lifts
of $s$ at $p$ that count $B$ has the distribution
$$
                 \frac{p^{a-R}-1}{p-1},
$$
where $R$ is the rank of a uniformly random $\ell$ by $a$ matrix
over $\mathbf F_p$. In particular the fraction missed by every
such lift is
$$
 \begin{cases}
 0 &\ell<a,\\
 \displaystyle\prod_{i=0}^{a-1}(1-p^{i-\ell}) &\ell\ge a.
 \end{cases}
$$
This is the fraction of **all** codes missed if $s$ is sharp in $D$.

Choose a local code independently and uniformly from $\mathcal F_D(s)$
for each coset, and on every nonzero coset translate it by an independent
uniform point of that coset. Keep the zero coset anchored at zero.
Each outcome has the same number $(|D|/m)^{r-1}$ of descriptions,
since reanchoring at any occupied point preserves all local tests.
This proves the count and uniformity.

Every local code is contained in $T_s$. Its translate projects to
one point of $V$, namely the image of the anchor. A lift counts
the code exactly when the corresponding nonzero functional on $V$,
up to scalar, vanishes on every one of these points. Every such
functional is automatically nonzero on $Y$, since the images span
$V/Y$. Split $V$ as a complement of $Y$ followed by $Y$. In the
matrix of the $r-1$ nonzero-coset images, the first $b$ columns
are fixed and linearly independent. The last $a$ columns are
independent random vectors, each uniform over all vectors of length
$r-1$ over the field. Apply fixed invertible row operations giving an
identity block above zero in the first $b$ columns. The last $a$
columns remain jointly uniform. Their bottom $\ell$ rows give the
matrix in the theorem. The kernel therefore has dimension $a-R$,
which gives the stated count of functional directions. The miss
probability is the probability of independent columns in this last
matrix, obtained by choosing one column at a time.

For instance with $G=\mathbf F_2^3$ and $A=D$ a plane we have
$(a,b,\ell)=(2,1,0)$, so every code occurs three times. With
$G=\mathbf Z_2\times\mathbf Z_3$ and $A=D$ the first factor we
have $(a,b,\ell)=(1,0,2)$ and three of four codes are missed.
The same formula applies to the optimizing lifts above any one
optimizing pair $(s,p)$. Intersections across different local
series are covered by [(4) of the classification](LIFTS.md).
