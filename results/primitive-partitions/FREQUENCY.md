# How often does the exact sum cost one part?

Use $c_j,w_k,f(k),K(N)$ and $h(N)$ from [the exact-sum theorem](PROOF.md). Write
$$
 \rho=\frac13\sum_{j\ge0}\frac1{c_j}.
$$
For some absolute $\gamma>0$ and an effectively approximable constant $\alpha$ with $1/6\le\alpha\le11\rho$, we have
$$
 \#\{7\le N\le x:h(N)=K(N)-1\}
 =\alpha\sqrt{2x/\rho}+O\!\left(\sqrt x\,e^{-\gamma\sqrt{\log x}}\right).
$$
Thus the exceptional totals have density zero but are of the same order in number as the distinct budget levels up to $x$.

The minimum-sum formula and its leading asymptotic are due to [Yifan Xie, Theorems 1 and 3](https://plouffe.fr/OEIS/OEISpdf/a383621_1.pdf). The solution of [Zhang Yiran and Jiang Cheng, 2022 training team problems, Problem 3.3, pp. 15–16](https://cjhb.site/Files.php/Books/Olympiad/nsmath/%E5%AD%A6%E7%94%9F%E4%B8%93%E6%A0%8F/2022%E5%B9%B4%E4%B8%AD%E5%9B%BD%E5%9B%BD%E5%AE%B6%E9%9B%86%E8%AE%AD%E9%98%9F%E8%AF%95%E9%A2%98%E8%A7%A3%E6%9E%90-%E5%BC%A0%E8%B4%BB%E7%84%B6%E6%B1%9F%E5%9F%8E%28%E4%B8%8A%E6%B5%B7%E4%B8%AD%E5%AD%A6%29.pdf#page=15) already treats the row costs and points out exactness of the relaxation. See also Christopher D. Long's [sharp oscillations](https://hexagonmath.org/pdf/2612.07663v3) and [limiting laws](https://hexagonmath.org/pdf/2612.07692v1) for errors in the minimum sum and a related weighted maximum. Here the event being counted is failure to realize the prescribed **exact** total at the budget-optimal cardinality.

## The local count

For an integer $b$ put
$$
 M(b)=\sum_{j\ge0}{\bf1}_{b\equiv c_j\ \mathrm{or}\ 5c_j\pmod{6c_j}} .
$$
For $b>0$ this counts the slots of weight $b$. Let $M_L$ be the sum for $0\le j<L$. The residue definition also applies at zero and negative arguments, and only finitely many indices contribute for each argument.

Define $W(b)$ as follows. Make a multiset of offsets $s=-11,\ldots,11$ with multiplicities $M(b+s)$. For each $t=1,\ldots,M(b)$ start with all negative offsets and $t$ zeros. Count how many of the gains $1,\ldots,11$ are impossible by reselecting the same number of elements of this multiset. Sum those counts over $t$. In particular
$$
                      0\le W(b)\le11M(b).
$$
A tie of weight $b$ gives one budget level $k$ per possible $t$, in increasing order. For $b>157$ the first five slots of row 1 all have weight strictly below $b-11$, since $c_4=146$. Hence the second test in the exact-sum theorem cannot apply. Every gain from 1 to 11 lies below $w_{k+1}$. The number of exceptional totals in all intervals $[f(k),f(k+1))$ with $w_k=b$ is exactly $W(b)$.

For example, when $b\equiv5\pmod6$ there is exactly one slot of weight $b$, as all columns other than the first have even weights. There is none of weight $b+1$, a multiple of 3. A positive gain has to add at least one positive offset, so a gain of one is impossible. In particular $W(b)\ge1$ on this progression.

## Periodic approximation

Define $W_L$ by the same rule using $M_L$. It has period
$$
 Q_L=6\,\operatorname{lcm}(c_0,\ldots,c_{L-1}),
 \qquad \alpha_L=\frac1{Q_L}\sum_{b=1}^{Q_L} W_L(b)
 \quad (L\ge1).
$$
To compare the two rules let $T_L=M-M_L$. If all 23 multiplicities agree the outputs agree. Otherwise $W+W_L\le11(2L+T_L(b))$, so in all cases
$$
 |W(b)-W_L(b)|\le11(2L+1)\sum_{s=-11}^{11}T_L(b+s).
$$
For $y\ge12$ and any such $s$, summing the two residue classes per column gives
$$
 \sum_{b=1}^{\lfloor y\rfloor}T_L(b+s)
 \le \frac{y}{3}\sum_{j\ge L}\frac1{c_j}+O(\log(2y)).
$$
The implied bound is uniform in $L$ since only columns with $c_j\le y+11$ contribute. Thus the upper and lower limits of the averages of $W$ are each within
$$
             B_L=\frac{253(2L+1)}{3}\sum_{j\ge L}\frac1{c_j}
$$
of $\alpha_L$. Since $c_j\ge3^j$, $B_L\to0$. The averages therefore have a limit $\alpha$ with $|\alpha-\alpha_L|\le B_L$. The two bounds on $\alpha$ follow from the progression above and the mean $\rho$ of $M$.

More quantitatively $W_L\le11L$ and $\log Q_L=O(L^2)$ by the product bound. Summing over complete periods and at most one partial period yields
$$
 \sum_{1\le b\le y}W(b)
 =\alpha y+O(yL3^{-L}+L\log(2y)+LQ_L).
$$
Take $L=\lfloor c\sqrt{\log y}\rfloor$ with a sufficiently small positive constant $c$ so that $Q_L\le\sqrt y$ for large $y$. This gives error $O(y\exp(-c'\sqrt{\log y}))$ for some $c'>0$.

## Changing the endpoint

The same residue sum gives $\sum_{1\le b\le y}M(b)=\rho y+O(\log(2y))$ because the omitted columns with $c_j>y$ have reciprocal sum $O(1/y)$. Also $M(b)=O(\log(2b))$. Inverting the count, with ties, gives
$$
 w_k=k/\rho+O(\log(2k)),\quad
 f(k)=k^2/(2\rho)+O(k\log(2k)),\quad
 K(\lfloor x\rfloor)=\sqrt{2\rho x}+O(\log(2x)).
$$
Thus for $k=K(\lfloor x\rfloor)$ the last weight $w_k$ differs from $\sqrt{2x/\rho}$ by $O(\log(2x))$. Replacing the final, possibly incomplete, group at this weight by the whole group costs at most $11M(w_k)$ exceptions. The finitely many starting groups affect the answer by a bounded amount. Applying the average estimate through $y=w_k$ proves the formula.
