# Hypergeometric tails at the mean and related extremal problems

## Source and conventions

[Jianhang Ai and Christos Pelekis](https://doi.org/10.1016/j.spl.2026.110798), *On lower bounds for hypergeometric tails*, Statistics & Probability Letters 236 (2026), 110798. The [public v2 introduction, pp. 1–3](https://arxiv.org/pdf/2601.09485v2#page=1) asks for a sharp lower bound and the optimal number of marked elements in the retention example. The quantity minimized here includes equality at the mean. In the example it is the complement of a strict success probability.

[Ai, Kuželka and Pelekis, p. 3, after Conjecture 2](https://arxiv.org/pdf/2606.30486#page=3) explicitly describe the optimization over the marked count. Their entropy minimization is a different problem. The equivalent lower-tail optimization also appears in [Math Stack Exchange 5054861](https://math.stackexchange.com/questions/5054861/).

## The sufficiently large sample theorem

[Shrish Premkrishna, *The Ahlswede–Khachatrian conjecture on fractional matchings for large k*](https://github.com/ShrishPremkrishna/ahlswede-khachatrian-large-k/commit/07e37b25e39eb4a72011a015e19e1dc749c1d6ef) appeared on 25 December 2026. [Table 1, Theorem 1.2 and (1.3)](https://github.com/ShrishPremkrishna/ahlswede-khachatrian-large-k/blob/07e37b25e39eb4a72011a015e19e1dc749c1d6ef/paper/ak.tex#L73-L114) report an exact result for all $r\ge K$ and $2r<n<4r$, where $r=\min(k,n-k)$. The [open cases](https://github.com/ShrishPremkrishna/ahlswede-khachatrian-large-k/blob/07e37b25e39eb4a72011a015e19e1dc749c1d6ef/paper/ak.tex#L646-L655) give no numerical $K$. This comparison concerns the statement of that preprint. The present proof does not depend on its validity.

Let $m(n,r)$ be the smallest number of nonnegative $r$-sums among real lists with nonnegative total, as in that paper. For any $i$-set $I$, use the list $z_j=\mathbf1_{\{j\in I\}}-i/n$. It has total zero. A sample from it has sum $X_i-ir/n$, so the proportion of nonnegative sums is $U_i$. Negation gives $L_i$. Consequently $m(n,r)/\binom nr\le M(n,r)$. In the reverse direction each winning event displayed in that theorem is realized by one of these lists or its negative, giving $M(n,r)\le m(n,r)/\binom nr$ wherever the theorem applies. In detail, all probabilities below use the reduced sample size $r$.

| Population | Earlier winning kinds | Their probabilities |
|---|---|---|
| $2r<n<5r/2$ | Z avoids two, P hits at least three of five | $\min(L_2,U_5)$ |
| $n=5r/2$ | T hits at least two of three | $U_3$ |
| $5r/2<n<3r$ | M hits at most one of five, T hits at least two of three | $\min(L_5,U_3)$ |
| $n=3r$ | S contains a specified element | $U_1$ |
| $3r<n<4r$ | A avoids three, S contains a specified element | $\min(L_3,U_1)$ |

At $5r=2n$ the mean for five marks is exactly two. Each inclusive tail includes two, whereas P and M both exclude two. This accounts for the separate row. Complementing the sample changes the count from $X_i$ to $i-X_i$ and exchanges the inclusive tails. Complementing the marks a second time gives $U_i(n,k)=U_{n-i}(n,n-k)$, including atoms.

The preceding [22 December manuscript](https://github.com/ShrishPremkrishna/nonnegative-k-sums/blob/a59105071f08cf9f03063311eed0c47c831df533/README.md#L7-L20) treats neighborhoods of $2r$ and $3r$. The [24 December manuscript](https://github.com/ShrishPremkrishna/nonnegative-k-sums-threshold/blob/50bd37e2b799c8ded62cc5cd8800277ccf2ba55b/README.md#L3-L15) gives the comparison throughout $3r<n<4r$ for sufficiently large $r$.

## Earlier formulations

[Endre Csóka, 2015, Conjectures 15 and 16](https://arxiv.org/pdf/1505.06984v1#page=4) proposed exceptional class sizes $1,2,3,5$. The [revised version, §3](https://arxiv.org/pdf/1505.06984v3#page=14) discusses switches in the limiting problem, including $2/5$. For a zero-sum list the strict positive event is the complement of the nonnegative event for the negated list. Our classification is of optimizing marked counts. It does not classify arbitrary extremal lists up to equivalence.

[Amir, MathOverflow 490781, (2)](https://mathoverflow.net/q/490781) proposes that the minimum over all zero-sum lists equals the smallest inclusive lower-tail count. The [answer](https://mathoverflow.net/a/511693) refers to Aydinian and Blinovsky. The [Math Stack Exchange question](https://math.stackexchange.com/q/5054861) asks directly for the lower-tail optimization. Its [self-answer](https://math.stackexchange.com/a/5055384) gives the partition proof for $k\mid n$. Care is needed with a proposed extension via binomial comparison. At $n=8,k=i=2$ the CDF at the mean $1/2$ is $\binom62/\binom82=15/28$, smaller than $(3/4)^2=9/16$ for the corresponding binomial. This invalidates that comparison as a general step and leaves the bound itself to be assessed independently.

[Blinovsky, v5, equations (3)–(5)](https://arxiv.org/pdf/1310.0989v5#page=1) discusses the unrestricted reduction with a qualification concerning finite exceptions. A reduction to a search over the class size by itself leaves that search to evaluate. [Alpern, Fokkink and Kikuta](https://doi.org/10.1137/080741926) cover the related accumulation-game case with $r+1$ confiscated positions at $n=2r+1$. See [Premkrishna's related-work discussion](https://github.com/ShrishPremkrishna/ahlswede-khachatrian-large-k/blob/07e37b25e39eb4a72011a015e19e1dc749c1d6ef/paper/ak.tex#L215-L248) for the connection.

## Analytic inputs

1. [Ai, Karagiannis, Kuželka and Pelekis, Theorem 2 and §3](https://arxiv.org/pdf/2610.24726#page=4) give the discrete increasing-failure-rate bound and the adjacent-mass argument used for small sampling fractions. The first inequality of Theorem 2 applies because the law is integrable, the mean exceeds $m$, and the mass at $m+1$ is at least half the positive mass at $m$.
2. [Lutz Mattner, Theorem 1.1 and Remarks 1.2(a,b), equation (4)](https://arxiv.org/pdf/2503.20852v2) gives a bound of $0.3440/\sigma$ on the Kolmogorov distance of the hypergeometric law from the matching normal distribution. This is the half-line version. The larger error bound for general intervals would not justify the same degree cutoff.

## Known ranges and examples

- Ai and Pelekis already prove the value $k/n$ for $n\ge8k$. Their suggested $n\ge4k$ range is also covered by [Evidence Press, Theorem 1.5](https://evidencepress.org/releases/subset-sum-support-entropy-tails/). The [SCOPE note on the one-to-two mean strip](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/12/sharp-quarter-tail-bound-in-the-one-to-two-hypergeometric-mean-s--ebc526e084b4/RESULT.md) gives a quarter bound when $n\ge4k$ and $1<ik/n\le2$.
- Unrestricted subset-sum results imply bounds for two-valued lists. See [Fan and Chen](https://arxiv.org/pdf/2611.41040), [Iarovikova, Kupavskii and Tian](https://arxiv.org/pdf/2612.08455#page=3) and [Wen and Lv](https://arxiv.org/pdf/2612.12625#page=2). [Shiao Liu, Theorem 1.1 and §1.5](https://arxiv.org/pdf/2612.40513#page=6) reports the unrestricted bound for $3n>10k$, which implies the exact value $k/n$ in that range by taking one marked point. The strict restriction in Liu's bound matters. At $(n,k)=(10,3)$, $L_3=35/120<3/10$. The proof here does not rely on those unrestricted results.
- [Χρήστος Πανώριας and Κωνσταντίνα Θεοδώρη](https://doi.org/10.5281/zenodo.25251668) report the exact unrestricted count $\binom{3k-2}{k}$ at $n=3k+1$ for $k\ge3$. Their bound and the three-negative witness give precisely the $L_3$ entry there.
- [Hartke and Stolee, Appendix A](https://arxiv.org/pdf/1302.3636#page=17) give the unrestricted counts for $(10,4),(12,5),(18,7)$, including examples of both five-element choices. Their [§5](https://arxiv.org/pdf/1302.3636#page=14) and tables also report computations through $k=7$ in the unrestricted problem and two-valued comparisons through $k=250$ for $3k<n<4k$.

## Limits of the conclusions

[Hartke and Stolee, Conjecture 2](https://arxiv.org/pdf/1302.3636#page=2) concerns the threshold for all real lists. [Ahlswede and Khachatrian, §4, Conjecture 1](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/167.pdf#page=33) and [Aydinian and Blinovsky](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=2095&wshow=paper) concern related unrestricted extremal problems. The calculation here determines the two-valued threshold and the maximum of the proposed family sizes. The unrestricted equalities do not follow from it.

## Comparison with Kim, Kim and Kim

The publisher's [article preview](https://www.sciencedirect.com/science/article/abs/pii/S0167715226004281) of [Bara Kim, Jeongsim Kim and Jerim Kim, *Improved lower bounds for hypergeometric tail probabilities*](https://doi.org/10.1016/j.spl.2026.111064), *Statistics & Probability Letters* **243**, 111064, gives the abstract, introduction, Theorem 1 and section excerpts. Theorem 1 proves $U_i\ge k/n$ for every $1\le i\le n$ when $n\ge4k$. Taking $i=1$ supplies equality, so their theorem gives the exact minimum in this range. Reflecting the sample and marked set gives the corresponding result for $k/n\ge3/4$.

The introduction splits the proof into an analytic argument for $k\ge152$ and a finite computation for smaller samples, using the earlier result for $n\ge8k$. Proposition 1 and the finite-case excerpt both restrict the additional argument to $4k\le n<8k$. These statements leave the intermediate optimization untouched. For example, the changes between $U_3$ and $L_5$ on $1/3<k/n<2/5$, and between $U_5$ and $L_2$ on $2/5<k/n<1/2$, occur outside Theorem 1's domain.

This comparison uses the public preview accessed 27 December 2026. No claim of priority is made.
