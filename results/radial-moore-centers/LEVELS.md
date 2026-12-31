# Separating the two degree thresholds

The estimate of [CAPS](CAPS.md) can be improved to
$$
              b\ge (15/64-o(1))\,d\log_2 d
$$
in every degree as $d\to\infty$. The point is to discard whole blocks only at very high degrees, but to average neighborhoods and count large coordinates on a smaller degree range.

Set $c'=15/(64\log 2)$ and suppose $b\le c'd\log d$. Use CAPS with
$$
             t=\lceil d^{3/4}\log d\rceil,\qquad
             T=\lceil\sqrt d\,(\log d)^4\rceil .
$$
Thus $Y=\{i:k_i>t\}$ has size $h=O(\sqrt d)$ by $h t(t+1)\le b(b-d-1)$, and $g=d-t-h\sim d$. Use exactly the same $P,X,w,G,V,V_0,r,\Pi,p_i,N$ as in CAPS, defined with the cutoff $t$. Call $i\in X$ good if $k_i\le T$. The number of other indices is
$$
                     O(b^2/T^2)=O(d/(\log d)^6) .
$$

## Lower bound on the number of rows

Take the row classes of $P$ and count only their good members. By the neighborhood argument in ENTROPY, classes with more than $2T$ good members cannot have a positive entry between them. Indeed average only over their good members. Their degrees are at most $T$, and the inner products still count paths through the entire set of noncenters. If such a large class exists, a row from it has at least $g-o(d)$ positive positions at good indices, all in classes with at most $2T$ good members. Otherwise all $w-o(d)\ge 2g-o(d)$ good indices are in such classes. Consequently
$$
                 \log_2 M\ge\log_2((g-o(d))/(2T))
                           \ge (1/2-o(1))\log_2 d .                       \tag{1}
$$

## Large diagonal entries

For every good index $i$, at most $h$ blocks through it were lost to $Y$. Hence $N_{ii}\le 1+T+h$. For each unit vector $f\in V_0$ and fixed $\epsilon>0$ the set
$$
              S=\{i\in X:i\text{ good},\ f_i\ge(1+\epsilon)/\sqrt d\}
$$
has size $O_\epsilon(T+h)=O_\epsilon(\sqrt d(\log d)^4)$ by the same quadratic form bound as in CAPS.

For each fixed $\rho>16/15$ choose $L=(1+\epsilon)^2/(1-\eta)$ with $\epsilon,\eta>0$ so small that
$$
               L<\rho,\qquad
               (c'\rho/2)\log(1/(1-L/\rho))<1/2 .
$$
The equality at $L=1,\rho=16/15$ follows from $c'=3c/2$ with $c$ from CAPS. As there $r\ge3$ by (1), and $r=O(\log^2 d)$. For $y=rd/w$ and $a=\max\{\rho,y\}$ each good index with $p_i\ge(1-\eta)a/d$ belongs to $S$ with probability at least $d^{-1/2+2\delta}$ for some $\delta>0$, by (5) of CAPS and $r\le c'a\log d$. Thus the number of such good indices is at most $d^{1-\delta}$ for large $d$.

All indices satisfy $p_i\le w/g^2=O((\log d)/d)$. Therefore the total projection diagonal on these exceptional good indices and on all indices that are not good is
$$
            O\big(d^{-\delta}\log d+(\log d)^{-5}\big)=o(1).
$$
If $y\ge\rho$, summing the remaining diagonal entries gives $r\le(1-\eta)r+o(1)$, impossible. So $a=\rho$.

## Conclusion

The coordinate costs $c_j$ in CAPS are $O(\log\log d)$ uniformly, and $\sum c_j\le (1+d/g)w$. The exceptional diagonal mass just bounded contributes $o(1)$ to their weighted sum. Consequently the same basis selection gives
$$
                 \log_2 M\le \max c_j+\sum_j p_j c_j
                        \le o(\log d)+(2+o(1))\rho w/d .
$$
Comparison with (1) and then $\rho\downarrow16/15$ give the claim.
