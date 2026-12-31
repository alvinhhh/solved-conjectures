# Strict log-concavity of the forest record numbers

For each $n\ge1$, let $R(n,k)$ count rooted forests on the label set $[n]$ with $k$ records. A vertex counts when its label is the largest on the path from its component root through that vertex. [Lillo, Rosas and Trandafir, §5.2](https://arxiv.org/html/2510.12536v1#S5.SS2) proved log-concavity for **trees** and reported numerical checks for forests through order 900.

**Theorem.** For all $2\le k<n$,
$$
 R(n,k)^2>R(n,k-1)R(n,k+1).
$$
In particular the rows are unimodal, with at most two adjacent maximizing indices. The proof uses exact finite inequalities.

## Coefficients at three neighboring indices

Use (1) from [the peak proof](PROOF.md). Equivalently, for $1\le j\le n$,
$$
 R(n,j)=n^{n-2}\prod_{i=1}^{j-1}(1-i/n)P_j,\qquad
 P_j=[x^{j-1}]\frac{j-D}{(1-x)^2}(1-D/n)^{n-j-1},\qquad
 D=\sum_{i\ge1}\frac{x^i}{i+1}.
$$
These quantities are positive, for example by considering endpoint-rooted paths with any prescribed record count.

Fix $2\le k<n$. Put $m=n-k-1$, $h=\sum_{i=1}^k 1/(i+1)$ and
$$
 A=\frac{(1-D/n)^m}{(1-x)^2}=\sum a_i x^i,\quad B=(1-x)A=\sum b_i x^i,\quad a=a_{k-1}.
$$
Here $A,B,a_i,b_i$ are local notation at the fixed value of $k$.
Then
$$
 P_{k-1}=[x^{k-2}] A(k-1-D)(1-D/n),\quad
 P_k=[x^{k-1}] A(k-D),\quad P_{k+1}=[x^k] A\frac{k+1-D}{1-D/n}.          \tag{2}
$$

We show that $1=b_0\ge b_1\ge\cdots\ge b_k\ge0$. Write
$$
 \frac{xB'}{B}=\sum_{i\ge1}q_i x^i=\frac{x}{1-x}-\frac mn\,G,
 \qquad G=\frac{xD'}{1-D/n}.
$$
The coefficients of $xD'$ increase from zero to one, so the coefficients $G_i$ are nondecreasing. For $1\le i\le k$,
$$
 \frac i{i+1}\le G_i\le\frac i{i+1}\frac1{1-h/n},\qquad
 \frac1{i+1}\le q_i\le\frac1{i+1}+\frac{k+1}n.
$$
For the upper bound on $G_i$, sum the geometric series through the needed degree using the sum of the coefficients of $D$ through degree $k$. The lower bound on $q_i$ follows since $m\le n-h$. Thus $q_i$ are nonincreasing, nonnegative and at most one. The recurrence
$$
 j b_j=\sum_{i=1}^j q_i b_{j-i}
$$
shows nonnegativity through degree $k$. Subtracting the recurrence at $j-1$ gives
$$
 j(b_j-b_{j-1})=(q_1-1)b_{j-1}+\sum_{i=2}^j(q_i-q_{i-1})b_{j-i}\le0.
$$
In particular $a_i=\sum_{r=0}^i b_r$ are nondecreasing through degree $k$ and $a\ge1$.

For any nonnegative nonincreasing list $v_1,\ldots,v_j$ and $1\le j\le k$,
$$
 \sum_{i=1}^j b_{j-i}v_i\le\frac{a_{j-1}}j\sum_{i=1}^j v_i.               \tag{3}
$$
This is the opposite-order sum inequality, obtained by summing $(b_{j-i}-b_{j-t})(v_i-v_t)\le0$ over $i,t$. In particular
$$
 [x^j] BD \le ah/j,\quad b_k\le a\left(\frac h{k^2}+\frac{k+1}{kn}\right).
$$

## First and second differences

We have
$$
 (k-h)a\le P_k\le ka,\qquad \delta=P_k-P_{k-1}\ge a.                 \tag{4}
$$
The value bounds follow from $0\le[x^{k-1}]AD\le ah$. By (2),
$$
 \delta=[x^{k-1}]\left(B(k-D)+xA+\frac{x}{n}AD(k-1-D)\right).
$$
The first term contributes at least $b_{k-1}$ by the lower bound on $q_i$ and the recurrence. The second contributes $a_{k-2}$. The coefficients of $AD$ through degree $k$ are nonnegative and nondecreasing, so $[x^{k-2}]AD^2\le h[x^{k-2}]AD$. Since $h\le k/2\le k-1$, the last contribution is nonnegative.

Let $J=P_{k+1}-2P_k+P_{k-1}$ and $S=(1-x)xD'=\sum_{i\ge1}x^i/(i(i+1))$. Then
$$
 \begin{aligned}
 J=[x^k]\bigg(&B+B S\frac{k+1-D}{n-D}\\
 &+\frac1n\left((1+x)BD(k-1-D)+2AD+AD^2\frac{k+1-D}{n-D}\right)\bigg).      \tag{5}
 \end{aligned}
$$
Indeed the terms in (2) without the changes of power give $B((1-x)(k-D)+1+x)$. Inside $[x^k]$, replace $k(1-x)B$ by $x((1-x)B)'$ and use $xB'/B=D+xD'(k+1-D)/(n-D)$. This yields the first line. In the remaining terms use
$$
 \frac{k+1-D}{1-D/n}-x^2(k-1-D)=(1-x^2)(k-1-D)+2+D\frac{k+1-D}{n-D}.
$$

Since $(k+1-D)/(n-D)=1-m/(n-D)$ is bounded coefficientwise above by the constant $(k+1)/n$, (3) and $\sum_{i=1}^k[x^i]S<1$ give
$$
 \frac Ja\le
 \frac h{k^2}+\frac1n\left(2+\frac2k+4h+\frac{k+1}{n}h^2\right).          \tag{6}
$$
In detail, $BS$ at degree $k$ contributes at most $a/k$ before multiplication by its rational factor. The two coefficients of $BD$ in the second line of (5) are bounded by $ah/k$ and $ah/(k-1)$. The coefficient of $AD$ is at most $ah$, and that of $AD^2$ at most $ah^2$, since the positive powers of $D$ only use coefficients of $A$ up to $a_{k-1}$. All comparisons are through the required degrees.

## A scalar inequality

We give a little slack to simplify the certificate. For $n\ge30$ and $2\le k<n$,
$$
 (k-1)\left(\frac h{k^2}+\frac{2+2/k+4h+(k+1)h^2/(n-h)}n\right)
 <1+\frac{(k-h)^2}{n-k}.                                               \tag{7}
$$
For $k\ge64$, $h\le\sqrt k/2$. This holds at 64 by direct summation, and $1/(k+2)\le1/(2(\sqrt{k+1}+\sqrt k))$ proves the induction. Thus $h\le k/16$, $(k+1)/(n-h)\le16/15$ and
$$
 2+2/k+4h+(k+1)h^2/(n-h)
 \le (3/64+1/4+4/15)k<(15/16)^2 k.
$$
This proves (7), using $(k-1)h/k^2<1$.

For $2\le k<64$, multiply right minus left in (7) by $n(n-k)(n-h)>0$. This gives the cubic
$$
 (1-(k-1)h/k^2)n(n-k)(n-h)+(k-h)^2n(n-h)
 -(k-1)((2+2/k+4h)(n-h)+(k+1)h^2)(n-k).
$$
At $n=\max(30,k+1)$ its value and first three forward differences are all positive for each of the 62 indices. [Exact arithmetic for these 248 comparisons](verify.py) is included. The Newton expansion in $\binom{n-\max(30,k+1)}i$ proves the assertion for arbitrarily large $n$.

## Conclusion

By (4), $0<P_{k-1}\le(k-1)a$. Combining (6)–(7), using the positive upper bound for $J$ even if $J<0$, gives
$$
 P_{k-1}P_{k+1}
 =P_k^2-\delta^2+P_{k-1}J
 <P_k^2-a^2+a^2(1+(k-h)^2/(n-k))
 \le \frac{n-k+1}{n-k}P_k^2.
$$
This is exactly strict log-concavity after restoring the factors in (2). For $n<30$ the included [checker](verify.py) uses the original forest recurrence to compare integers directly. This covers every interior index.
