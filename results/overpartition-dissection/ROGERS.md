# A five-dissection for $\overline P_{5,4}$

Here is a direct proof of the first prediction on [p. 23](https://arxiv.org/pdf/2612.27900v1#page=23) using classical product identities and an exact finite Laurent polynomial calculation. Everything below is in characteristic five. There is no truncation in the infinite series.

## Two product identities

To distinguish the two conventions, write
$$
\rho(t)=\frac{(t,t^4;t^5)_\infty}{(t^2,t^3;t^5)_\infty},\qquad
R(t)=t^{1/5}\rho(t),\qquad S(u)=u^{-1}-1-u.
$$
Thus $\rho$ is the $R$ of Alanazi and Saikia. Their [equation (2.17)](https://arxiv.org/pdf/2612.27900v1#page=7) reads
$$
f_1(t)=t f_{25}(t)S(R(t^5)).
\tag{1}
$$
See also [Hirschhorn, (4)–(6)](https://web.maths.unsw.edu.au/~mikeh/webpapers/paper171.pdf#page=5) for a triple-product proof.

For $u=R(t^5)$ and $v=R(t^{10})$ we use
$$
g(u,v):=v^2u^3+u^2+v^3u-v=0.
\tag{2}
$$
This is [Rogers's relation (5.4)](https://qseries.org/fgarvan/references/rogers/387.pdf#page=5). Here is a derivation by residue classes, following the approach of [Tang, Theorem 1.1](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol55_2024_1_ART05.pdf#page=2). By (1) and Gauss's identity,
$$
 B=\frac{S(v)^2}{S(u)}
 = t^{-3}\frac{f_{25}(t)}{f_{50}(t)^2}
 \sum_{j\ge0}t^{j(j+1)/2}.
$$
The triangular numbers have residues $0,1,3$ modulo five. Thus $B=B_0+B_2+B_3$ where $B_j$ includes exponents congruent to $j$, including negative exponents. The series $u,v$ have residues $1,2$. Comparing classes $0,1,4,2$ successively in $S(u)B=S(v)^2$ gives
$$
 B_0=1,\qquad B_2=u^2+u/v^2,\qquad
 B_3=u^{-2}-v^2/u,\qquad B_3/u-B_2=2v.
$$
Substituting in the last equation and multiplying by $u^3v^2$ gives $-(v+u^2)g(u,v)=0$. Since $v+u^2$ begins with $2t^2$, (2) follows.

## The selected polynomial

Put $E_i=q^{2^i/2} f_{12\cdot2^i}(q)$ and $X_i=R(q^{12\cdot2^i})$, $S_i=S(X_i)$ for $0\le i\le3$. Allow Laurent series in $q^{1/10}$. From (1),
$$
 E_i(q)=E_i(q^{25})S_i(q^5),\qquad S_i^5=E_i^{-24}
$$
by Frobenius. As in the [generating-function reduction](PREDICTIONS.md), it suffices to prove
$$
 U_5 A=2 E_0^4 E_2^3/E_1,\qquad A=E_0^8 E_1 E_2 E_3^4.
\tag{3}
$$

For an exponent vector $a$ let $W(a)=a_0+2a_1+4a_2+8a_3$. Form the Laurent polynomial $P=S_0^3 S_1 S_2 S_3^4$, and let $C$ be its sum of terms $X^a$ with $5\mid W(a)$. In
$$
 A(q)=A(q^{25})E_0(q^5)^{-24}P\big(X_0(q^5),\ldots,X_3(q^5)\big)
$$
the prefactor has integral exponents divisible by five. A monomial in the last factor has exponents congruent to $12W(a)$ modulo five. Thus only integral exponents need be extracted, and
$$
 U_5 A = A^5 E_0^{-24} C(X_0,\dots,X_3).
\tag{4}
$$
The lowest weight in $P$ is $-41$. The unique term of weight $-40$ has coefficient $-3=2$, from taking a constant in one of the three copies of $S_0$. Consequently $C$ begins with $2q^{-96}$.

## A polynomial certificate

At these four arguments we will prove
$$
 C^{12}=S_0^{30}S_1^{15}S_2^5 S_3^{50}.
\tag{5}
$$
For three consecutive arguments $u,v,w$ the relation
$$
 (uw+1)\left(v^2wu^2+(w-v^2)u-vw^2\right)
 =w^2g(u,v)-u g(v,w)
$$
is a polynomial identity. By (2) the right side vanishes. The factor $uw+1$ has constant term one, so
$$
 u^2=(w^{-1}-v^{-2})u+w/v,\qquad
 u^{-1}=(v/w)(u+v^{-2}-w^{-1}).
\tag{6}
$$
For the last pair (2) gives
$$
 u^3=v^{-1}-u^2v^{-2}-uv,\qquad u^{-1}=u/v+u^2v+v^2.
\tag{7}
$$
In particular no assumption about the other roots of three unrelated cubics enters the check.

The entire calculation is reproduced by `python3 -IB rogers.py`. The [code](rogers.py) expands $S(u)^k$ by choosing $i$ copies of $1/u$ and $j$ copies of $-u$, contributing $(-1)^{k-i}\binom{k}{i}\binom{k-i}{j}$ to exponent $j-i$. After combining coefficients modulo five, $P$ has 288 terms and $C$ has 56.

For each polynomial, reduce $X_0$ first and then $X_1$ by (6), keeping exponents zero and one. Reduce $X_2$ by (7), keeping exponents zero, one and two. The rule for a negative power increases that exponent toward the permitted range without overshooting it. The high-power rule decreases it, and changes only later variables. Each reduction preserves the value.

Reduce $C^2$ to $V$, then reduce $V V^5$ and $(S_0^6 S_1^3 S_2 S_3^{10})^5$, taking fifth powers by scaling exponents. The two coefficient dictionaries agree on all 1,339 remaining monomials. This proves (5) without a uniqueness requirement on remainders.

Now $2 E_0^{-12}E_1^{-6}E_2^{-2}E_3^{-20}$ has the same twelfth power by $S_i^5=E_i^{-24}$ and $2^{12}=1$. It has the same leading term $2q^{-96}$. The ratio is therefore one, since a first nonconstant term would survive taking the twelfth power. Substituting this value of $C$ in (4) proves (3).

## Consequence for equation (7.5)

As the authors suggest, write $f_1^4 f_4^2/f_2^2=\varphi(-q)\, f_1^2 f_4^2/f_2$. The first factor is supported on squares, of residues $0,1,4$. By [their (2.16)](https://arxiv.org/pdf/2612.27900v1#page=7) a term at $e=3j^2+2j$ in the second factor has coefficient $3j+1$. Unless it vanishes, $3e+1=(3j+1)^2$ is $1$ or $4$ modulo five, so $e$ is $0$ or $1$. No sum of these residues is $3$. Selecting $n=5k+3$ in the first prediction gives $\overline P_{5,4}(25k+16)\equiv0\pmod5$.
