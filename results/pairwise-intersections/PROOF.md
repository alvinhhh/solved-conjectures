# Choosing two maximin-share partitions after seeing the goods

## 1. Question and answer

Three agents have nonnegative additive utilities for indivisible goods. Agent $i$'s maximin share (MMS) is

$$
s_i=\max_{P=(P_1,P_2,P_3)}\min_{r=1,2,3} u_i(P_r),
$$

where the maximum ranges over partitions of all goods. An MMS partition attains this maximum. Allowing empty bundles makes no difference here since each share is positive. Choose **any two distinct agents**, choose an MMS partition for each, and allocate all the goods. For the chosen partitions $P,Q$, every cell $P_r\cap Q_t$ must go intact to a single recipient. The choices can depend on the entire instance.

[Li, Zhang and He, §7](https://arxiv.org/pdf/2612.32199v1#page=8) give an upper bound of $38/39$ and leave its attainability open at the end of [§8.3](https://arxiv.org/pdf/2612.32199v1#page=10). The constraint is different from requiring that some agent receive one of her own MMS bundles.

**Theorem.** For each real $\alpha>30/31$ there are three positive integer valuations on twelve goods such that, for *every* choice of two agents, *every* choice of their MMS partitions and *every* allocation respecting the cells, some agent gets strictly less than $\alpha$ times her MMS. In particular $38/39$ is unattainable.

The proof has two steps. First a small table defeats all three choices of pair for designated partitions. Then small changes to the values make the designated partitions compulsory.

## 2. A table with a one-unit loss

Number the goods from 1 to 12.

| Agent | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 0 | 20 | 11 | 18 | 1 | 9 | 3 | 9 | 5 | 1 | 15 | 1 |
| B | 1 | 21 | 11 | 18 | 1 | 8 | 3 | 8 | 4 | 1 | 17 | 0 |
| C | 1 | 21 | 11 | 18 | 1 | 8 | 3 | 8 | 6 | 0 | 15 | 1 |

Use these ordered bundles within each row.

| Agent | First | Second | Third |
|---|---|---|---|
| A | 1, 2, 3 | 4, 5, 6, 7 | 8, 9, 10, 11, 12 |
| B | 4, 5, 8, 9 | 1, 2, 6, 10 | 3, 7, 11, 12 |
| C | 6, 8, 11 | 1, 3, 4, 12 | 2, 5, 7, 9, 10 |

Every row sums to 93. Each of its three bundles has value 31 in that row, so the MMS is exactly 31.

**Finite lemma.** For each pair of the displayed partitions, every allocation of its cells leaves some recipient with value at most 30.

To check this, give every nonempty cell its triple of values obtained by adding the columns belonging to it. For a list $L$ of cells and a vector of nonnegative integer demands $d$, write $B(L,d)$ for the assertion that *no* allocation of those cells meets all demands. For the empty list this means $\sum_i d_i>0$. With first cell $v$ and remaining list $R$,

$$
B((v,R),d)=\bigwedge_{i=1}^3 B\bigl(R,(d-v_i e_i)_+\bigr).
$$

Here $e_i$ is the unit vector for recipient $i$ and negative coordinates are replaced by zero. This tests every possible owner of the first cell. A branch is already impossible if $\sum_i d_i>\sum_{v\in L}\max_i v_i$, or if any individual demand exceeds the sum of that person's values of the remaining cells.

| Pair | Goods sharing a cell of size two | Nonempty cells | Allocations | $B(L,(31,31,31))$ |
|---|---|---:|---:|---|
| AB | 1–2, 4–5, 8–9, 11–12 | 8 | 6,561 | true |
| AC | 1–3, 5–7, 8–11, 9–10 | 8 | 6,561 | true |
| BC | 2–10, 3–12, 5–9 | 9 | 19,683 | true |

Each dash links two item numbers. All remaining cells containing goods are singletons. [ShareCells](../../lean/ShareCells.lean) proves the pruning rules sound, identifies the cell sums with the original utilities under the constraint, and checks each of the three Boolean computations by kernel reduction. Independently, [verify.py](verify.py) visits all $3^{12}=531{,}441$ recipient assignments as well as all cell assignments. The largest minimum is 30 for each pair. Without the restriction, 344 assignments give everyone at least 31.

## 3. Forcing the choice of partitions

There are other MMS partitions in the table. We adapt the perturbation idea of [Li, Zhang and He, Appendix G.3](https://arxiv.org/pdf/2612.32199v1#page=21). Here it suffices to use three weights.

Assign marks separately in each row. In bundle $j=0,1,2$ in the displayed order, the first good is the leader. Give each of the $m_j$ other goods $8^j$ marks and the leader $512-m_j8^j$ marks. Since $m_j\le4$, all marks are positive. Each designated bundle has 512 marks and the total is 1536.

**Only the three designated bundles have 512 marks in a row.** Indeed, in a subset let $e_j$ be the indicator for its inclusion of the leader of bundle $j$, and let $a_j$ count the other goods it takes from that bundle. The mark total is

$$
512\sum_j e_j+\sum_{j=0}^2 8^j (a_j-m_je_j).
$$

The last sum has absolute value at most $4(1+8+64)=292<512$. If the total is 512, exactly one leader occurs and the last sum vanishes. Reducing modulo 8, the first coefficient must vanish since it is in $[-4,4]$. Dividing by 8 and repeating gives the same conclusion for the other two coefficients. Thus the subset contains exactly the bundle of its sole leader.

For any integer $K>1536$, replace each entry $v$ by $Kv$ plus its mark. The share of each agent is now

$$
T=31K+512.
$$

Indeed the three displayed bundles each have that value and the total is $3T$. Every bundle in any maximizing partition must have value exactly $T$. Since even the total number of marks is less than $K$, its mark total is 512. This proves uniqueness up to reordering. In particular, the allocator has precisely the same three choices of cell system as in the finite lemma.

## 4. Loss and limit

The person receiving at most 30 in base value receives at most $30K+1536$ after the change. For any $\alpha>30/31$ choose an integer

$$
K>\max\{1536,1536/(31\alpha-30)\}.
$$

Then $30K+1536<31K\alpha<\alpha T$. This proves the theorem for real guarantees. For a single explicit counterexample at $38/39$ use $K=8192$. The share is 254,464 and the upper estimate is 247,296. In integers, $39\cdot247296<38\cdot254464$.

This upper bound leaves the exact optimum for a freely chosen pair undetermined. The argument concerns goods only. It does not improve the unrestricted bound or the bound for a guarantee under the different whole-bundle condition.
