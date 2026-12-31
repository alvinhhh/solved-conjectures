# The limiting gap on the tree profiles

On the [tree profiles](BRANCH.md), the one-size obstruction gives the exact limiting gap even if we require a single ranking and measure its worst prefix. This statement concerns this family of profiles. It leaves open the optimal constant over all profiles.

Keep the parameters and notation of §§1–5 of the tree construction. For a nonempty prefix $W$ of any size $j$, let $G_j(W)$ be the largest simultaneous improvement in every voter's utility by a fractional committee with entries in $[0,1]$ summing to $j$. Define
$$
 A=\min_{W\ \mathrm{JR},\ |W|=k}G_k(W),\qquad
 B=\min_{\pi\ \mathrm{prefix\text{-}JR}}\ \max_{j\ge1}G_j(\pi[1:j]).
$$
Each maximum runs only to the total number of candidates. Write
$$
 C=\left(\frac Kq-1\right)\left(1-\frac{Kt}{v}\right).
$$
Assume (7) of the tree proof, $0\le s=U_t-qt$, $1\le t<d$, and that the discounts $d_0,d_1$ from §5 are defined and belong to $[0,1]$. Then
$$
 C-\frac{K\lambda s}{qv}-\frac Kq(2\lambda+2)\xi
 \ \le\ A\ \le\ B\ \le\ C . \tag{1}
$$
The first inequality is (8) of the tree proof. The second follows from the prefix of size $k$. We prove the third.

## An order that works at every size

First take one local candidate for each of the same $t$ distinct labels in every block. The order of these $mt$ candidates is arbitrary. Next take exactly the global candidates described in §5 of the tree proof, covering every remaining voter once. This requires $m(v-U_t)/q$ candidates. Thus the length so far is $k-ms/q\le k$. After these two stages, order all remaining candidates by nonincreasing weight of the support under the voter weights of §5, breaking ties arbitrarily.

For $j\le mt$ every support has size at most $K<N/j$ because $mtK/N=t/d<1$. JR is automatic. After the local stage an unchosen label in any block has exactly $\Delta$ unrepresented supporters there, as it would cover $U_{t+1}-U_t=\Delta$ new voters. Here $U_{t+1}=rV_{t+1}$ with the multiplicity $r$ from §4. Chosen labels have no unrepresented supporters. Global supports have only $q$ supporters, and $\Delta<q$. Thus JR holds whenever $mt<j<k$, since $q=N/k<N/j$. At and after size $k$ everyone is represented.

## No later prefix costs more

Give each candidate its support weight as a score. Every score is at most one and every local score equals one. Write $P=N/K$ for the sum of voter weights. Let $D_j$ be the sum of the $j$ largest scores minus the score of the first $j$ candidates in our order. For every fractional challenger the weighted improvement is at most $D_j$, since the fractional entries are capped at one and sum to $j$. Hence
$$
 G_j(\pi[1:j])\le D_j/P .
$$
This comparison uses the ordered scores directly, so it also applies when $j>k$ and each support has just $k$ copies.

In the first stage $D_j=0$. Through the second stage the $j$ largest scores are all one, since at least one local support has $k$ distinct copies. Thus $D_j$ increases weakly. At the end of that stage the prefix has total score $P+m(Kt-U_t)/q$ by the excess-occurrence count of §5. The deficit at that point is
$$
 k-ms/q-P-m(Kt-U_t)/q
 = k-P-m(K-q)t/q=PC.
$$
In the last stage the next score is always at least the corresponding order statistic of the full list, because at most $j-1$ elements have been removed before position $j$. Consequently $D_j$ never increases again. This proves (1).

For any fixed $x\in(0,1)$ and $\eta>0$, for all sufficiently large $d$, then for all sufficiently large $h$ depending on $d$, and then for every sufficiently large multiple $n$ of $q=2^h$ depending on $d,h$, both $A$ and $B$ are within $\eta$ of
$$
 \left(\frac{x}{1-e^{-x}}-1\right)(1-x).
$$
Indeed the hypotheses on the discounts follow from §5, the conditions on $\Delta$ and $\lambda$ from §4, and both errors in (1) vanish in the stated order of choices. No interchange of an extremum and a limit is needed.
