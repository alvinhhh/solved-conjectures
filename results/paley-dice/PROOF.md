# Realizing the Paley tournament with $(p-1)/2$ faces per die

[Question and sources](README.md) · [Lean proof](../../lean/PaleyMain.lean) · [Example generator](verify.py)

In [Bednay and Bozóki, *Constructions for Nontransitive Dice Sets*](https://eprints.sztaki.hu/7623/1/Bednay_15_2507773_ny.pdf), the last paragraph of the introduction and Section 3 seek a general construction with $(p-1)/2$ faces for primes $p=8k+3$. They give the $8k+7$ case in Construction 7 and Proposition 10. Their introduction mentions individual solutions at $11,19,59$.

**Theorem.** Let $p>3$ be a prime congruent to $3$ modulo $4$ and put $m=(p-1)/2$. There are $p$ fair dice with $m$ faces each, labelled without repetition by $1,\dots,pm$, such that for distinct $i,j\in\mathbb F_p$ die $i$ beats die $j$ with probability strictly above $1/2$ if and only if $j-i$ is a square.

For $p=3$ a single face on each die gives a total order and cannot realize the directed triangle $0\to1\to2\to0$. The theorem makes no assertion of minimality.

## Choosing a cut

Write $R$ for the nonzero squares, $N$ for the nonsquares, $[x]$ for the representative in $\{0,\dots,p-1\}$, and $\chi$ for the quadratic character. We have $|R|=|N|=m$ and $\chi(-1)=-1$. Define

$$
H(t)=\sum_{x=1}^t\chi(x),\qquad
h=-\frac1p\sum_{x=1}^{p-1}x\chi(x).
$$

The integer sums of representatives in $R,N$ are both multiples of $p$. Indeed, multiplication by any fixed element of $R\setminus\{1\}$ permutes both sets, so each sum is zero modulo $p$. Their sum is $pm$, so $h$ is an odd integer and in particular nonzero. Set $e=\operatorname{sgn}(h)$ and $b=|h|$.

A translation will balance the total keys for the two square classes. To also orient the edges at zero we need control of a second partial sum. We will find an integer $0\le t\le m$ with

$$
H(t)=h,\qquad eH(m-t)<b. \tag{1}
$$

Put $B=\sum_{x=1}^{p-1}x\chi(x)=-ph$. Reducing $2x$ modulo $p$ and changing variables gives

$$
\chi(2)B=\sum_{x=1}^{p-1}[2x]\chi(x)
=2B-p\sum_{x=m+1}^{p-1}\chi(x)=2B+pH(m).
$$

Thus $H(m)=(2-\chi(2))h$. If $\chi(2)=1$, take $t=m$.

Suppose $\chi(2)=-1$ and write $m=2a+1$. The even integers in $[1,m]$ are $2x$ for $1\le x\le a$, and the odd ones are $p-2x$ for $a+1\le x\le m$. Since $\chi(-2)=1$,

$$
H(m)=-H(a)+H(m)-H(a).
$$

Consequently $H(a)=0$. For $u$ from $a$ through $m$, follow the pair

$$
(eH(u),eH(m-u)).
$$

It starts at $(0,\pm1)$ and ends at $(3b,0)$. Both starting coordinates are at most $b$. Each coordinate changes by one in absolute value at each step. The coordinates have opposite parity throughout since $H(x)\equiv x\pmod 2$ and $m$ is odd. At the first $u$ with maximum at least $b$, one coordinate equals $b$ and the other is strictly smaller. Use the index of the former, either $u$ or $m-u$, as $t$. This proves (1).

## The dice

Use one row for each $r\in R$. First make a table with columns $x\in\mathbb F_p$. In row $r$, sort the nonzero columns $x$ in increasing order of

$$
f_t(rx)=[t-rx].
$$

The keys are distinct. Insert column zero at the median, with $m$ columns below it and $m$ above. Number the rows $s=0,\ldots,m-1$ in any order and let $\rho_s(x)$ be the rank of column $x$, starting at one. Give die $i$ the face values

$$
D(i,s)=sp+\rho_s(ei).
$$

Thus for $h<0$ we negate the column labels. Each row uses its entire interval of $p$ integers once because $i\mapsto ei$ permutes the field. The intervals are consecutive, giving precisely the required labels. Each face is equally likely, the rolls are independent, and higher values win.

It suffices to compare entries in the same row, since for each pair of distinct rows the two assignments of rows to dice split one win apiece. Thus the signed excess of wins over losses among the $m^2$ outcomes is precisely the signed excess over the $m$ rows.

## Verification

First compute the margins between columns of the table, before assigning them to dice. As $r$ ranges over $R$, $ri$ ranges exactly once over $R$ or $N$ according to $\chi(i)$. For nonzero $x$,

$$
f_t(x)=t-[x]+p\mathbf 1_{[x]>t}.
$$

Hence the difference between the sums of keys over $R$ and $N$ is

$$
\sum_{x=1}^{p-1}\chi(x)f_t(x)=-B-pH(t)=0.
$$

Therefore every nonzero column has the same sum of keys. For distinct nonzero $i,j$ let $L$ be the number of rows in which $i$ loses to $j$. On each row $f_t(ri)-f_t(rj)$ equals $[r(j-i)]$ on a win and $[r(j-i)]-p$ on a loss. Summing,

$$
0=\sum_{r\in R}[r(j-i)]-pL
=\frac p2\big(m-\chi(j-i)h\big)-pL.
$$

Thus the signed margin is $m-2L=h\chi(j-i)$.

For zero versus a nonzero $j$, the $m$ smallest available keys are $0,\dots,m$ with $t$ removed, since the missing key comes from $x=0$. They correspond exactly to the nonzero $x$ in the interval $t-m,\dots,t$ reduced modulo $p$. The difference between the numbers of squares and nonsquares in this set is

$$
M=H(t)-H(m-t).
$$

When $j\in R$, the number of rows where zero wins is the number of squares there, so the signed margin is $M$. When $j\in N$ it is $-M$. By (1), $eM=b-eH(m-t)>0$.

Finally $\chi(e)=e$ since $\chi(-1)=-1$. Substituting $ei,ej$ for the column labels gives the signed margins between the dice,

$$
\#\text{wins of }i-\#\text{losses of }i=
\begin{cases}
b\,\chi(j-i) & i,j\ne0,\\
eM\,\chi(j-i) & i=0\text{ or }j=0.
\end{cases}
$$

The case $j=0$ also uses antisymmetry. Both coefficients are positive. Since there are $m^2$ equally likely pairs and no ties, the winning probability is $1/2$ plus this margin divided by $2m^2$. This proves the desired orientation for every distinct pair. $\square$

## Example

For $p=11$ the nonzero squares are $1,3,4,5,9$. Here $h=1$ and $t=3$ works. Both margin sizes are one. In increasing order of the row multipliers, die zero receives $6,17,28,39,50$ and die one receives $3,12,33,43,49$. Die zero beats die one in $13$ of $25$ outcomes, as $1-0$ is square. The two margin sizes can differ for larger primes.
