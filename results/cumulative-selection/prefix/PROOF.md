# Changing the initial deadlines in cumulative incremental selection

**Theorem.** For weakly decreasing nonnegative rows there is a finite instance whose best deterministic competitive ratio is exactly
\[
 R=\frac{1664069019}{10^9}=1.664069019.
\]
This improves the [earlier bound](../long-chain/PROOF.md) $1663991889/10^9$ by $77130/10^9$. It does not reach $5/3$.

Julian Born, Yann Disser, Maximilian J. Stahlberg and Linda Thelen pose the decreasing case in §1.1 of [*Cumulative Incremental Maximization of Decreasing Sequences*](https://arxiv.org/pdf/2612.24552v1). The deadline blocks and sorting argument are from §7. The overlapping pair recurrence and the quadratic upper check below follow the [earlier construction](../long-chain/PROOF.md). The deadline and target changes are confined to the initial segment. The triples $(w_i,q_i,c_i)$ at positions $6$ through $13$ are now
\[
\begin{split}
 &(30,15,17),\quad(44,21,24),\quad(62,30,35),\quad(88,42,49),\\
 &(123,59,69),\quad(172,82,97),\quad(239,114,135),\quad(331,157,187).
\end{split}
\]
All other triples are unchanged from the earlier 60-type instance. Levels are recomputed throughout. Only the pairs starting at 5, 6 and 8 are cheaper than their two singletons. The first two compete for index 6, with a larger saving at start 6. Thus the minimum uses $(5,6)$ at deadline $j=7$, switches to $(6,7)$ at $j=8,9$, then uses $(6,7)$ and $(8,9)$ from $j=10$ onward.

The [uniform comparison obstruction](LIMIT.md) covers all admissible unit perturbations of two sixteen-pair centers. Center A is the earlier prefix with its sixteenth target raised from 434 to 435. Center B is the revised prefix. The unperturbed earlier prefix belongs to family A. For these families the stated comparisons cannot certify a lower bound of $10000/6001<5/3$ or higher, even with arbitrary decreasing row shapes subject to active dominance. This restriction leaves the unrestricted problem open.

## Instance and scores

[instance.tsv](instance.tsv) is the complete list of the integer parameters $w_i,q_i,c_i,v_i$ in order, indexed from 1 through $b=60$. Write $N=1664069019$, $D=10^9$. Take $w_i$ copies of each type $i$, for a total of $n=11,024,314,975$ items. For $t=1,\ldots,n$ their values are
\[
 S_i(t)=\mathbf1_{t\le w_i}\left(v_i+\sum_{h<i}d_h\mathbf1_{t\le c_h}\right),\qquad
 d_i=v_i-v_{i+1}\quad(i<b).
\]
The deadlines $w_i$, targets $q_i$ and cutoffs $c_i$ are strictly increasing, with $1\le q_i\le c_i+1\le w_i$ for $i<b$. The last target and cutoff are unused. The levels decrease strictly to a positive last level, so every row is nonnegative and weakly decreasing. Through column $w_i$, the difference $S_i-S_{i+1}$ equals $d_i\mathbf1_{t>c_i}$. The full sum of the next row exceeds that of row $i$ by
\[
 a_i=(w_{i+1}-c_i)v_{i+1}-(w_i-c_i)v_i\ge0.
\]

For a permutation of types $\pi(s)$ let $F_k=\sum_{s=1}^k\sum_{t=s}^k S_{\pi(s)}(t)$, $M_k=\max_\pi F_k$ and define the ratio as $\max_{1\le k\le n}M_k/F_k$, infinite if the denominator vanishes. Put $H(x)=x(x+1)/2$ for positive integers and zero otherwise. At $w_j$ the optimum is
\[
 B_j=M_{w_j}=v_j H(w_j)+\sum_{i<j}d_i H(c_i).
\]
Type $j$ dominates later types on this horizon. An earlier type that is active at slot $s$ has no greater full row sum, and omitting columns before $s$ deducts at least as much as for type $j$. An expired type earns zero. Thus type $j$ optimizes each slot separately, and enough copies exist.

## Excluding a smaller ratio

In the first $T=w_b$ slots replace any choice already expired at selection by an unused type $b$ from outside the first $T$. Enough copies exist and no score decreases. Sort the first $T$ slots by adjacent swaps of inversions. Both items stay active at selection, since the shorter was active at the later slot. Only the earlier column is affected and the shorter row dominates there. The changes therefore never decrease a score. For a sorted active word let $x_i$ count all choices of types through $i$ in those slots. Then $x_i\le w_i$.

Define
\[
 A_i(x)=a_i x+d_i H(x-c_i-1),\qquad
 E_i(k,x)=d_i[H(k-x)-H(\min(k,c_i)-x)].
\]
By telescoping adjacent type differences,
\[
 B_j-F_{w_j}=\sum_{i<j} A_i(x_i)+\sum_{j\le i<b}E_i(w_j,x_i).
\]
Indeed, for $i<j$ each of the first $x_i$ slots loses $a_i$ and the extra $d_i$ for each omitted column after $c_i$ before that slot. For $i\ge j$, each column $c_i<t\le w_j$ loses $d_i$ on $(t-x_i)_+$ slots. All terms are nonnegative.

An overlap is an index $i$ with $i+2\le b$ and $c_{i+1}<w_i$. The table satisfies
\[
 d_i(w_i-c_i)\ge2d_{i+1}(w_i-c_{i+1}),\qquad 2a_{i+1}\ge a_i
\]
at every overlap. Let $L_j$ be the minimum total cost of partitioning $1,\ldots,j-1$ into singletons of cost $q_i a_i$ and consecutive pairs starting at overlaps, of cost $(q_i-1)a_i+(q_{i+1}+1)a_{i+1}$. Use $L_1=0$. Write $X_j=E_{j+1}(w_j,q_{j+1})$ at overlaps and zero elsewhere. The following integer margins are nonnegative, with the own term omitted at $j=b$.
\[
 m_j=N[L_j+E_j(w_j,q_j-1)+X_j]-(N-D)B_j.
\]

Suppose a word has ratio strictly smaller than $R$. Its loss at each deadline is strictly below $(1-D/N)B_j$. Visit $j=1$ with past loss at least $L_j$. If $j=b$ this is already a contradiction. If $x_j\ge q_j$, the singleton pays for a step to $j+1$. Otherwise write $h=q_j-x_j\ge1$. Without an overlap the margin contradicts the loss bound. At an overlap the own loss exceeds its tested value by $(h-1)d_j(w_j-c_j)$, since $q_j-1\le c_j$. Each successor count above target saves at most $d_{j+1}(w_j-c_{j+1})$. Strict improvement thus requires $x_{j+1}\ge q_{j+1}+2h-1$ by integrality. The two past costs pay the pair cost plus at least $(h-1)(2a_{j+1}-a_j)\ge0$. Step to $j+2$. In either case the partition minimum preserves the induction, and a pair cannot skip $b$. This proves the lower bound.

One way to obtain the levels in the table is to use the indicated partitions to make the vector of margins linear in the levels. With $M$ denoting that linear map, solve $Mz=(0,w_2^2,\ldots,w_b^2)^\top$ and round $10^{22}z_i/z_2$ to the nearest integers. The proof checks the resulting integers against the actual minimum over partitions and does not require an optimality claim about the construction.

## Attainment and verification

Use the sorted word with cumulative counts $p_i=\lfloor(w_i+2)/4\rfloor$ for $i<b$ and $p_b=T$, then append all other items arbitrarily. It is active with enough copies. Its first choice is type 2 so the ratio at one is $v_1/v_2=N/D$.

Set $w_0=p_0=B_0=0$. For $a=w_{j-1}\le k\le w_j$, every column after $a$ has entries at most $v_j$, hence
\[
 M_k\le U_j(k)=B_{j-1}+v_j[H(k)-H(a)].
\]
For $a<t\le w_j$ this word earns
\[
 v_j(t-p_{j-1})-\sum_{i=j}^{b-1}d_i\mathbf1_{t>c_i}(t-p_i)_+
\]
in column $t$. Earlier types have expired, and $(t-p_i)_+$ choices have type above $i$. Therefore $NF_k-DU_j(k)$ is quadratic on the closed integer pieces split at $\max(c_i,p_i)$ for $j\le i<b$. The adjacent formulas agree at each cut. On $[l,r]$ check both endpoints. If $r-l\ge2$ let $d$ and $z$ be the first and second forward differences at $l$. When $z>0$ check also $l+\lceil-d/z\rceil$ clamped to the interval, since the successive first differences are $d+iz$. The endpoints suffice otherwise. All columns beyond $T$ vanish.

Run `python3 -B -O check.py` in this directory. The [checker](check.py) verifies the parameters, the hypotheses at 54 overlaps and all 60 margins. The first margin is zero. The least remaining margin is $694721407957313835201$. It also checks each margin by scoring the actual word for a minimizing partition with the current count reduced by one, if present, and later counts at target. Here $c_{i+2}\ge w_i$ and no past count in those words exceeds $c_i+1$. A constant segment of value $v$ on columns $(l,h]$ held in slots $(x,y]$ contributes, for $k>l$,
\[
 v[H(\min(k,h)-x)-H(l-x)-H(\min(k,h)-y)+H(l-y)].
\]
It contributes zero for $k\le l$. The same direct scoring verifies all 179 distinct interval-index and test-horizon pairs for the attaining word, including endpoints. Only the explicit integers in the table matter for the proof.
