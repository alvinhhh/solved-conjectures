# A finite check of two restricted-overpartition dissections

Write $\overline P_{\ell,3}(n)$ for the number of overpartitions of $n$ with
no part divisible by $\ell$ and no overlined part divisible by $3$. The
identities checked here, in $\mathbb F_3[[q]]$, are

$$
\sum_{j\ge0}\overline P_{16,3}(27j+24)q^j=0,\qquad
\sum_{j\ge0}\overline P_{32,3}(27j+13)q^j
=\psi(q^2)\psi(q^3)=\frac{f_{12}f_{18}}{f_2 f_3 f_4 f_6}.
$$

Here $f_r=\prod_{m\ge1}(1-q^{rm})$ and
$\psi(q)=\sum_{j\ge0}q^{j(j+1)/2}$. Since $j(j+1)$ is never $1\bmod 3$,
the second identity also gives $\overline P_{32,3}(81j+40)=0\bmod 3$.
These are the two progressions in (7.1) and the stronger prediction on
pp. 22–23 of [Alanazi and Saikia, *Two-Parameter Restricted Overpartitions and their Arithmetic Properties*](https://arxiv.org/pdf/2612.27900v1#page=22).

The authors state that a Radu–Sellers calculation can establish (7.1) and ask for elementary proofs. They also give the numerical product prediction and explain its implication for the second progression. We establish the product and supply a common dissection argument for both progressions. This argument uses exact polynomial arithmetic over a finite field. There is no bound on how many terms of an infinite series must be tested.

## Reproduction

Use Python 3.8 or later. The two scripts implement different polynomial reductions. The first follows the calculation below and the second uses the alternate reduction at the end.

    python3 -IB independent.py
    python3 -IBO independent.py

    python3 -IB verify.py
    python3 -IBO verify.py

Each script uses only the standard library, reads no data files and writes
only to standard output. Each check raises an exception on failure, including
under optimization. The exact part uses finite polynomials without a degree
cutoff. The coefficient samples at the end are separate diagnostics.

## From the allowed parts to three sections

Let $G_\ell(q)=\sum_{n\ge0}\overline P_{\ell,3}(n)q^n$.
For $\ell=16,32$, multiplying the factors
$(1+q^m)^{[3\nmid m]}/(1-q^m)$ over $\ell\nmid m$ gives

$$
G_\ell(q)=\frac{f_2 f_\ell^2 f_3 f_{6\ell}}{f_1^2 f_{2\ell} f_6 f_{3\ell}}
=\frac{\psi(q^\ell)}{\psi(q)}\quad\text{in characteristic }3.
$$

This uses $f_r^3=f_{3r}$ and $\psi(q)=f_2^2/f_1$. The latter follows from
the Jacobi triple product by summing $q^{j(j+1)/2}$ over all integers
and dividing by two. The same product gives [dissection (2.9)](https://arxiv.org/pdf/2612.27900v1#page=7)

$$
\psi(q)=\frac{f_6 f_9^2}{f_3 f_{18}}+q\psi(q^9).
$$

Indeed the indices $j=3h+1$ give the second term. The other two classes
together give $\sum_{h\in\mathbb Z}q^{(9h^2+3h)/2}$, whose product is
$f_9\prod_{m\ge1,\,3\nmid m}(1+q^{3m})$. In characteristic three
$f_6f_9^2/(f_3f_{18})=(f_1^5/f_2^2)^3$.

Work in $\mathbb F_3((t))$ with $q=t^{24}$. For $s=2^i$ put
$E_i=t^s f_s$, $X_i=E_{i+1}^2/E_i=t^{3s}\psi(q^s)$,
$A_i=E_i^4/X_i$ and $Z_i=E_i^8$. The dissection becomes

$$
X_i=A_i^3+X_i^9. \tag{1}
$$

The operator $U_D$ sends $t^{9j+3D}$ to $t^{3j+D}$ and discards all
other terms. For $k=4,5$ start with
$X_k/X_0=t^{3(2^k-1)}G_{2^k}(q)$. Applying $U_0,U_0,U_D$ in that
order retains $2^k-1+8n\equiv9D\pmod{27}$. The exponent is divided by
$27$. The two needed equalities are

$$
F_4=U_2 U_0^2(X_4/X_0)=0,\qquad
F_5=U_0^3(X_5/X_0)=X_1 X_0^3. \tag{2}
$$

The script applies the exponent rule to every index in a period. Adding
$27$ to the original index adds $24$ to the final exponent. The retained
indices and exponents are $(27j+24,24j+23)$ and $(27j+13,24j+15)$,
respectively. The target $X_1 X_0^3$ equals $t^{15}\psi(q^2)\psi(q^3)$.

## Direct Frobenius sections

For $E^a=\prod_{j=0}^6 E_j^{a_j}$ write $W_i(a)=\sum_{j=0}^i 2^j a_j$
and $W=W_6$. Suppose $W(a)$ is divisible by three. Choose all six
residues at once by $b_i=(-1)^{i+1}W_i(a)\bmod 3$ in $\{0,1,2\}$.
Put $b_{-1}=b_6=0$ and $x_j=2b_{j-1}-b_j$, so $E^x=\prod X_i^{b_i}$.
For $i<6$ we have $W_i(x)\equiv-2^i b_i\equiv W_i(a)\pmod3$.
The total weights also agree modulo three. Subtracting consecutive
prefixes shows that $a-x$ is coordinatewise divisible by three.

Since $A_i/X_i^3=Z_i/Z_{i+1}$, (1) says
$X_i=X_i^9(1+Z_i/Z_{i+1})^3$. Consequently

$$
\sqrt[3]{E^a}
=E^{(a+8x)/3}\prod_{i=0}^5(1+Z_i/Z_{i+1})^{b_i}. \tag{3}
$$

The routine `cube_root` multiplies by these linear factors one at a time.
For every resulting $E^e$, all exponents are $W(e)\bmod24$.
Keeping exactly $W(e)\equiv D\pmod3$ therefore gives $U_D$.
The intermediate sections with digit zero meet the domain condition
for the next cube root.

## Deriving the quadratic from the same dissection

Let $u_i^3=X_i^4$. This root exists because all exponents in $X_i$
are divisible by three. Its leading term is $t^{4s}$. Multiplying
(1) by $X_i^3$ gives $X_i^4=E_i^{12}+X_i^{12}$. Taking cube roots
and then using $Z_{i+1}=E_i^4 X_i^4$ yields the last two identities in

$$
u_i^2=u_{i+1}(1-u_{i+1}),\qquad
E_i^4=u_i(1-u_i^2),\qquad
Z_{i+1}=u_i^4(1-u_i^2). \tag{4}
$$

For the first, set $v=u_i^2$ and $w=u_{i+1}$. Equating the two
expressions for $Z_{i+1}$ gives

$$
0=w^2(1-w^2)^2-v^2(1-v)
=(v+w^2-1)(v+w^2-w)(v+w^2+w).
$$

The first factor has constant term $-1$. The last starts with
$2t^{8s}$. Hence the middle factor vanishes. The script checks this
factorization in the free polynomial ring $\mathbb F_3[v,w]$ before
using any quadratic reduction. For $0\le i\le5$ it also checks that
(3) gives $A_i+X_i^3$ for the cube root of $X_i$ and that the
substitution for $Z_i$ agrees with the square of $u_i-u_i^3$.

## Clearing exponents and checking the target

For each $F_k$ let $m$ be the coordinatewise minimum of its support
in the $E$ variables. The script verifies $a-m\in8\mathbb Z_{\ge0}^7$ for
every term and forms $P=F_k/E^m$ as a polynomial in the $Z_i$. With
the reference vector $v$ below, $L=(v-m)/8$ and $H=Z^L$, equivalently
$P=HF_k/E^v$.

| $k$ | Section sizes | $v$ | Computed $L$ | Reduced terms of $P$ |
|---|---|---|---|---|
| 4 | 2, 37, 97 | $(-5,10,0,0,21,-2,0)$ | $(0,2,1,1,4,0,0)$ | 0 |
| 5 | 2, 37, 177 | $(-5,10,0,0,0,-3,6)$ | $(0,2,1,1,1,1,1)$ | 347 |

Substitute $Z_0=u_0^2(1-u_0^2)^2$ and the last formula in (4) for
$Z_1,\ldots,Z_6$. Consume the variables in order. At step $i<5$
replace each power $u_i^{2d+r}$ by $u_i^r u_{i+1}^d(1-u_{i+1})^d$,
where $r=0,1$. The exponent of $u_5$ is unrestricted. Integer tuples
record all exponents, and equal monomials are combined modulo three.
Only forward identities are needed, so the proof requires no algebraic
independence of the series. The empty result for $k=4$ proves $F_4=0$.

For $k=5$ the script checks the target in **two ways**. First write
$T=X_1 X_0^3=E^a$. Here
$a-m=(2,11,10,8,8,11,2)$. Pairing factors of $E_i^4$ into $Z_i$
gives the direct test

$$
P^4=(T/E^m)^4
=Z^{(1,5,5,4,4,5,1)}(u_1-u_1^3)(u_5-u_5^3).
$$

Both reduced polynomials have 1,419 terms and agree coefficientwise.
Second, $E^v=X_0^5 X_5^3$, so
$(T/E^v)^4=X_1^4/(X_0^8 X_5^{12})=1/((1-u_1^3)u_5^9)$ by (4).
The separate denominator test is

$$
u_5^9(1-u_1^3)P^4=H^4. \tag{5}
$$

Both sides have 712 terms after reduction. The left uses a convolution
of $P$ with its Frobenius cube. The right substitutes directly into
$Z^{4L}$. The script compares the full coefficient dictionaries.

Finally, $F_5$ has just one monomial of weight at most 15, of weight
15 and coefficient 1. Thus $F_5$ and $T$ both start with $t^{15}$.
Their ratio has fourth power 1 and constant term 1. A first nonconstant
coefficient would survive multiplication by 4 in characteristic three,
so the ratio is 1. This proves (2).

## Error controls and coefficient samples

* Replacing $1-u_1^3$ in (5) by $1+u_1^3$ or by $1-u_2^3$ must
  fail the coefficient comparison. The script rejects each separately.
* Using $U_1$ in place of the final $U_2$ for $\ell=16$ selects
  $27j+6$. The constant coefficient after removing $t^7$ is then
  $\overline P_{16,3}(6)=32\equiv2\pmod3$.
* Independent integer counts multiply the allowed part factors through
  $n=726$ for $\ell=16$ and $n=715$ for $\ell=32$. All these counts
  enter the normalization check $G_\ell\psi(q)=\psi(q^\ell)$ modulo
  three. At the start and after each section, 27 coefficients of the
  Euler expansion are compared with the corresponding counts.
* Triangular-number sums and Euler factors also check the first 27
  coefficients of (1), each formula in (4) after removing its leading
  power, and the target product. For (4) use $u_i=t^{4s}\psi(t^{8s})^4$
  and expand in $t^{8s}$. The $81j+40$ progression is checked directly
  for $0\le j\le8$.

The formal series inputs and the leading-term arguments are justified
above. The program verifies the finite algebra exactly. None of the
sample bounds is used to infer an infinite identity.


## Alternate reduction

In the second implementation, $w$ is the same weight as $W$ above, and $K$ denotes a vector of integer exponents.

For $a\in\mathbb Z^7$ use $E^a=\prod_{i=0}^6 E_i^{a_i}$ and $w(a)=\sum_i2^i a_i$. To section a monomial whose weight is divisible by 3, factor it as
$$
 E^a=(E^K)^3\prod_{i=0}^5 X_i^{b_i},\quad 0\le b_i\le2.
$$
Starting with $v=a$, at index $i$ take $b_i=-v_i\bmod 3$ and add $b_i$ to $v_i$, subtracting $2b_i$ from $v_{i+1}$. This removes $X_i^{b_i}$. The last component is automatically divisible by 3 since each $X_i$ has weight divisible by 3 and $2^6$ is a unit modulo 3. Set $K=v/3$. By (1) the desired section equals
$$
 \sum_{\substack{0\le r_i\le b_i\\ w(K)+\sum 2^i r_i\equiv D\ (3)}}
 E^K\prod_{i=0}^5\binom{b_i}{r_i} A_i^{r_i} X_i^{3(b_i-r_i)}. \tag{6}
$$
Indeed the pre-section terms are cubes of the displayed monomials with their binomial factors. Each cube root has exponents in one residue class modulo 3 because $w(A_i)=2^i$ and every $f_s$ is a series in $t^{24}$. In particular the output for $D=0$ is suitable for another step.

The sparse polynomial keys encode $u_5^n$ times a squarefree monomial in $u_0,\ldots,u_4$ by $32n$ plus the bit mask. Multiplication by a repeated $u_i$ replaces its square using (4), always passing to a larger index. Computing $p^4$ as $p\,p^3$ uses Frobenius. No polynomial independence assumption is needed, since only the forward substitutions are used.

For each of the two outputs we use the reference vector $v$ from the table. Subtract $v$ from every exponent vector and divide by eight. The vector $L$ clears negative powers by taking the negative of each column minimum, capped below at zero. The resulting polynomial is $P$ as before. The program verifies $P=0$ in the first case and (5) together with the leading term in the second.
