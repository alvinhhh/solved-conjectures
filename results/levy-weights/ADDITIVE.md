# The comparison with one copy

[Main theorem and notation](PROOF.md) · [General projections](PROJECTIONS.md)

[Liu and Mao, relation (1)](https://arxiv.org/pdf/2609.25452v2) compare one copy of the process with an arbitrary weighted average of independent copies. Call this property (SD$^*$). Their Proposition 1 supplies the necessary tail inequalities. The clipping argument determines exactly what else is needed, including when the process has infinite variation.

## Theorem

The following are equivalent.

1. $L(t)\le_{\rm st} S_w(t)$ for every $t>0$ and every probability vector $w$.
2. For each $q\in[0,1]$, $L(t)\le_{\rm st}S_{(q,1-q)}(t)$ along some positive times tending to zero.
3. There is no Gaussian part, $h_+$ is subadditive, $h_-$ is superadditive, and $h_+\ge h_-$, all on $[0,\infty)$.

Under these conditions the largest $d$ with $L(t)+dt\le_{\rm st} S_w(t)$ for every positive time is $(c_+-c_-)H(w)$. Both slopes are finite. The upper bound on $d$ follows already from comparison for one sequence of times tending to zero.

## Proof

Condition 1 gives 2. Use the generator test (2) of the [main proof](PROOF.md) with $a=(1,0)$ and $b=(q,1-q)$. Taking $q=1/2$ and rescaling the smooth test excludes the Gaussian part. For arbitrary $q$ the two one-sided ramps give
$$
 h_+(1/s)\le h_+(q/s)+h_+((1-q)/s),\qquad
 h_-(1/s)\ge h_-(q/s)+h_-((1-q)/s)
$$
for every $s>0$. These are the two additive inequalities upon choosing $1/s=x+y$, $q=x/(x+y)$ for $x+y>0$. The omitted case has both arguments zero.

For $v>0$ write $u=kv+r$ with $k$ a nonnegative integer and $0\le r<v$. Both tails in the inverted coordinate are nonnegative and nondecreasing. Thus
$$
 h_+(u)\le (k+1)h_+(v),\qquad h_-(u)\ge k h_-(v).
$$
Divide by $u$ and let $u$ tend to infinity. Taking the infimum over $v$ in the first bound and the supremum in the second, with the opposite inequalities immediate from their definitions, yields
$$
 c_+=\lim_{u\to\infty}\frac{h_+(u)}u=\inf_{v>0}\frac{h_+(v)}v,\qquad
 c_-=\lim_{u\to\infty}\frac{h_-(u)}u=\sup_{v>0}\frac{h_-(v)}v.
$$
The first is finite. If the second exceeded the first, including if it were infinite, $T_+(s)-T_-(s)$ would be strictly negative throughout some interval $(0,\eta)$. This contradicts the dyadic clipping test (3) for $2R<\eta$. It follows that $c_-\le c_+$ and $h_-(v)\le c_-v\le c_+v\le h_+(v)$. This proves 3.

Conversely, under 3 the two slope formulas again apply, and pointwise order implies $0\le c_-\le c_+<\infty$. Finite subadditivity and superadditivity give
$$
 h_+(1/s)\le\sum_i h_+(w_i/s),\qquad
 h_-(1/s)\ge\sum_i h_-(w_i/s).
$$
These compare the jump measures of the clipped approximations at $s=x+\varepsilon$ for every $x>0$. The quantile coupling from the main proof now applies. Formula (4) there uses only the existence of the finite slopes and gives $B_\varepsilon(w)\to(c_+-c_-)H(w)$, whereas the one-copy correction is zero. Taking the limit gives the claimed nonnegative rate and hence 1. The clipped generator test supplies the matching upper bound.

The comparison $h_+\ge h_-$ concerns tails. This proof requires no ordering of the measures on arbitrary Borel sets.
