# Lifting the count moments to a law on sets

This argument adapts Reperta Laboratory and Jehu Lara, [*How fast limited independence approaches the correlation gap $e/(e-1)$*, §7, Lemmas 13 and 14, pp. 9–11](https://hexagonmath.org/pdf/2612.07678v1#page=9). We use the signed multilinear formula from that paper. Conditioning on omitted coordinates will allow us to compare it directly with an additional Poisson sample.

## Construction and claim

On a ground set of $n$ elements with prescribed marginals $p\in[0,1]^n$, fix an integer $s\ge1$, $\Lambda=n^{1/(s+1)}$ and $\varepsilon=\Lambda^{-s}$. Partition the light coordinates $C$ into a fixed finite family of bins $C_b$ with
$$
0\le \varepsilon l_b\le p_i\le A\varepsilon\quad(i\in C_b),\qquad
\lambda_b=r_b\Lambda\ge\sum_{i\in C_b}p_i.
$$
The endpoints $0\le l_b\le A$ are fixed even for empty bins, and the $r_b$ are bounded above and away from zero. All other coordinates are heavy. Under the base law take independent $L_b\sim\operatorname{Pois}(\lambda_b)$. Each of the $L_b$ independent draws in bin $b$ returns $i\in C_b$ with probability $p_i/\lambda_b$ and otherwise returns nothing. Write $N_i$ for the counts, $Z=\{i:N_i>0\}$ for their OR, and $Y$ for an independent product set on the heavy coordinates with probabilities $p_i$. All unmarked expectations refer to this base experiment, with fresh draws independent when specified.

For fixed constants $0<m\le M$ and $K\ge0$, assume that the weight in [the moment lemma](MOMENT.md) is $K$-Lipschitz in standardized coordinates, with $m\le\phi(L)\le M$ and, for each bin unit vector $e_b$,
$$
|\phi(L+2e_b)-\phi(L)|\le 2K/\sqrt{\lambda_b}.
$$
The shift bound follows from a $K$-Lipschitz weight in standardized coordinates. Suppose for every multi-index $|j|\le 2s$ that
$$
\mathbb E\!\left[\phi(L)\prod_b C_{j_b}(L_b;\lambda_b)\right]
=\mathbf 1_{j=0}-\omega\prod_b(Tw_b)^{j_b},
\qquad
C_k(x;\lambda)=\sum_{a=0}^k(-1)^{k-a}\binom ka\frac{(x)_a}{\lambda^a},
$$
where $(x)_a$ denotes a falling factorial and zeroth powers are one. Take $0\le\omega<1$ and fixed bounded $Tw_b\ge0$. In particular $\mathbb E\phi=1-\omega$.

For any set function $f$, put $F(U)=\mathbb E_Y f(U\cup Y)$ for $U\subseteq C$ and write
$$
\widetilde F(x)=\sum_{U\subseteq C}F(U)\prod_{i\in U}x_i\prod_{i\in C\setminus U}(1-x_i).
$$
Let $R$ be the product law with light probabilities $(1+Tw_b)p_i$ on $C_b$ and unchanged heavy probabilities. These are valid for large $n$. Define the central functional $Q_0$ and the full functional $Q$ by
$$
Q_0f=\mathbb E[\phi(L)\widetilde F(N)],\qquad
Qf=Q_0f+\omega\,\mathbb E_R f.
$$

**Claim.** For all sufficiently large $n$, $Q_0$ is a positive measure of mass $1-\omega$ and $Q$ is a $2s$-wise independent probability law with marginals $p$. There is a common $\eta_n=O(\Lambda^{-1/2})=o(1)$ such that, with
$$
d_b=(1-\eta_n)\lambda_b\varepsilon l_b/2,
$$
every nonnegative monotone submodular $f$ satisfies
$$
Qf\ \ge\ Q_0 f\ \ge\ \mathbb E[\phi(L) f(Z^+\cup Y)].
\tag{1}
$$
Here $Z^+$ augments $Z$ by independent $\operatorname{Pois}(d_b)$ numbers of fresh draws in the respective bins. All estimates are uniform in $p$, the bin populations and $f$ for fixed parameters and weight bounds.

## Exact moments

For a light subset $I$, put $k_b=|I\cap C_b|$. Assigning the distinct coordinates in each bin to distinct draws gives
$$
\mathbb E\!\left[\prod_{i\in I}N_i\mid L\right]
=\prod_{i\in I}p_i\prod_b\frac{(L_b)_{k_b}}{\lambda_b^{k_b}}.
$$
Binomial inversion gives $(x)_k/\lambda^k=\sum_{j=0}^k\binom kj C_j(x;\lambda)$. Thus for $|I|\le 2s$ the central value of the all-present indicator on $I$, whose extension is $\prod_{i\in I}x_i$, is
$$
\prod_{i\in I}p_i\left[1-\omega\prod_b(1+Tw_b)^{k_b}\right].
$$
The second component restores exactly the subtracted term. Both components factor against the same heavy product law, so every all-present moment through order $2s$ is the product of the prescribed marginals, including the empty moment $1$. Inclusion-exclusion gives every joint bit pattern through that order.

## Why the signed formula is positive

Poisson splitting gives independent $N_i\sim\operatorname{Pois}(p_i)$
and independent empty-draw counts of means
$\lambda_b-\sum_{i\in C_b}p_i$, independent also of the $N_i$.
For any $D\subseteq C$ define
$$
 W_D=\prod_{j\in D}(1-N_j),\qquad P_D=\prod_{j\in D}(1-p_j),\qquad
 h_D(v)=\mathbb E_D\!\left[W_D\phi\left(v+\sum_{j\in D}N_j e_{b(j)}\right)\right].
$$
Here $v$ is any nonnegative integer vector of light counts, $b(j)$
denotes the bin of $j$, and only the counts in $D$ are averaged.

Write $X=\sum_{i\in C}p_i^2$. We have $X\le A^2 n\varepsilon^2
=A^2\Lambda^{1-s}\le A^2$ and, for large $n$, every light $p_i\le1/2$.
For a Poisson variable $N$ of mean $p$,
$\mathbb E|1-N|=2e^{-p}-1+p\le1-p+p^2$ and
$\mathbb E[N|1-N|]=p^2$. Independence therefore gives
$$
 \mathbb E_D|W_D|\le e^{2X}P_D,\qquad
 \mathbb E_D\left[|W_D|\sum_{j\in D}N_j\right]\le2Xe^{2X}P_D.
$$
Since $\mathbb E_D W_D=P_D$, the Lipschitz bound implies
$$
 |h_D(v)-P_D\phi(v)|\le
 \frac{2KXe^{2X}}{\sqrt{\lambda_{\min}}}P_D,\qquad
 \lambda_{\min}=\min_b\lambda_b.
$$
In particular $h_D(v)\ge m P_D/2$ uniformly. In the multilinear
formula for the mass of any light atom $U$, condition on the empty-draw
counts and the counts in $U$. The remaining factor from the omitted
coordinates is exactly $h_{C\setminus U}(v)$, multiplied by the
nonnegative product of the present counts. This proves positivity,
including at zero marginals. The shift by two draws also satisfies
$$
 |h_D(v+2e_b)-h_D(v)|\le
 \frac{2Ke^{2A^2}}{\sqrt{\lambda_{\min}}}P_D,\qquad
 h_D(v+2e_b)\ge(1-\eta_n)h_D(v),\quad
 \eta_n=\frac{4Ke^{2A^2}}{m\sqrt{\lambda_{\min}}}.
 \tag{2}
$$
Only the boundedness of $X$ is needed. This is important at $s=1$.

## Keeping the gain from repeated draws

Add independent $\operatorname{Pois}(d_b)$ extra draws to each bin,
independently of the original sample. The probability that the extra
draws include $i\in C_b$ is
$$
 \alpha_i=1-\exp(-d_b p_i/\lambda_b)
 \le(1-\eta_n)p_i^2/2.
$$
These inclusion events are independent, by Poisson splitting. Conditional
on the base counts, averaging over the extra draws gives multilinear
arguments
$$
 x_i=\mathbf1_{\{N_i>0\}}+\alpha_i\mathbf1_{\{N_i=0\}}.
$$
We show that replacing the arguments $N_i$ by $x_i$ one at a time can
only decrease $\mathbb E[\phi(L)\widetilde F]$. In one replacement
the old value minus the new one is the weighted expectation of
$$
 (N_i-x_i)\,\widetilde{\partial_i F}
 =\left((N_i-1)_+-\alpha_i\mathbf1_{\{N_i=0\}}\right)
    \widetilde{\partial_i F},
$$
where the extension of $\partial_i F(U)=F(U\cup\{i\})-F(U)\ge0$
uses the other current arguments. Expand it over all atoms on the
other coordinates. The already replaced coordinates give nonnegative
factors, as do unreplaced present ones. For each atom let $D$ be the
unreplaced absent coordinates. Condition on the empty-draw counts and
all counts outside $D\cup\{i\}$, with totals $v$ from these conditioned
counts. The remaining signed factor, including $\phi(L)$, averages to
$$
 \sum_{k\ge2}\Pr(N_i=k)(k-1)h_D(v+ke_b)
 -\alpha_i\Pr(N_i=0)h_D(v).
$$
Keep just $k=2$ in the sum. By (2) this is at least
$\Pr(N_i=0)h_D(v)((1-\eta_n)p_i^2/2-\alpha_i)\ge0$.
This proves (1). The argument uses only monotonicity for the comparison.
There is no requirement that the sum of the extra Poisson means be small.
