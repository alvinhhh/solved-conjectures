# A uniform obstruction for perturbed deadline and count prefixes

**Theorem.** Choose either of the following two centers for the first sixteen deadline-target pairs.
\[
\begin{split}
 w^A&=(1,3,6,13,20,29,41,58,82,117,165,231,325,455,638,896),\\
 q^A&=(1,2,4,7,10,14,20,28,40,56,79,111,156,219,309,435),\\
 w^B&=(1,3,6,13,20,30,44,62,88,123,172,239,331,455,638,896),\\
 q^B&=(1,2,4,7,10,15,21,30,42,59,82,114,157,219,309,434).
\end{split}
\]
Change **each coordinate independently** by $-1,0$ or $1$, retaining exactly the positive strictly increasing integer sequences with $q_i\le w_i$. This gives $2\cdot9^{15}=411,782,264,189,298$ prefixes. The families are disjoint at $w_7$. The second center is the prefix of [the improved lower bound](PROOF.md).

Let $b=16$. Allow any nonzero array of weakly decreasing nonnegative rows $S_i$, supported through $w_i$, with $S_i(t)\ge S_{i+1}(t)$ for $t\le w_i$. Let $B_j=\sum_{t=1}^{w_j}tS_j(t)$ be the benchmark for repeating row $j$. At horizon $w_j$ take the sorted comparison with cumulative counts $x_i^j=q_i-\mathbf1_{i=j}$ for $1\le i\le b$ and $x_0^j=0$. Let $F_j^0$ be its score, with zero contribution after slot $x_b^j$. Explicitly,
\[
 F_j^0=\sum_{t=1}^{w_j}\sum_{i=1}^b S_i(t)
         (\min(t,x_i^j)-x_{i-1}^j)_+ .
\]
Then
\[
 \min_j\left(\frac{6001}{10000}B_j-F_j^0\right)<0. \tag{1}
\]
In particular, no nonnegative continuation after those slots can make all the comparisons hold at $R=10000/6001$ or at any larger ratio, including $5/3$.

This excludes the overlap certificate of [PROOF.md](PROOF.md) on this entire family. For its first sixteen tests the all-singleton partition is available. With the other counts at target and the current count one below target, the past loss pays at least the singleton cost, and the own and successor losses include all tested terms. Dropping the rewards after $x_b^j$ can only increase the loss. This argument also covers the several-successor version in the earlier work. For arbitrary row shapes (1) is a statement about these particular comparisons. They use different words at different horizons, so (1) does not give one competitive permutation.

The earlier fixed-prefix argument uses a single list of weights for thirteen pairs. Here the weights depend on two consecutive pairs. A column argument reduces arbitrary superlevel sets to a much smaller class, and a recurrence takes the minimum over histories separately for each future query. The underlying comparison and weight methods are described in the [fixed-prefix argument](../long-chain/LIMIT.md).

## Reduction to a common length after the full rows

Put $\rho=6001/10000$, $e=1-\rho$. We will construct weights $y_j>0$ such that $G=\sum_j y_j(\rho B_j-F_j^0)<0$ on every nonempty zero-one superlevel set. This suffices by linearity since the original array is a positive combination of its nonempty superlevel sets. On a layer let $h_j$ be the length of row $j$. Then $0\le h_j\le w_j$ and $h_j\ge\min(h_{j+1},w_j)$. In particular $h_1\ge1$. Write $Y_i=\sum_{j=i}^b y_j$, $Y_{b+1}=0$ and $t_i=y_i/Y_{i+1}$ for $i<b$.

There are two initial exceptions. If $(w_1,q_1)=(2,2)$, the first comparison alone proves (1). It uses type 1 in the first slot and hence earns at least $S_1(1)+S_1(2)\ge 2B_1/3>\rho B_1$, since $S_1(1)>0$. If $(w_1,q_1)=(2,1)$ and $h_1=1$, all lengths are at most one. For $h_2=0$ the layer has $G=\rho y_1-Y_2<0$ by the checked condition $\rho t_1<1$. For $h_2=1$ all comparisons earn the first column, so $G\le (\rho-1)Y_1<0$.

Otherwise at least the first row is full. We can enlarge the initial segment of full rows without decreasing $G$ until all rows are full or the first incomplete length is strictly smaller than the preceding deadline. Here is the additional inequality used for this step.

Suppose the first $i$ rows are full. Set $(w,q)=(w_i,q_i)$, $(u,r)=(w_{i+1},q_{i+1})$ and $\alpha_{i+1}=y_{i+1}/Y_{i+1}$. If $h=h_{i+1}$ satisfies $w\le h<u$, fill row $i+1$ through column $u$, leaving every other length unchanged. The preceding row is full and the enlarged row still dominates the following one on their common domain. The change in $G$ divided by $Y_{i+1}$ is
\[
 \sum_{s=h+1}^{u}
 \left[\alpha_{i+1}(\rho s+\mathbf1_{s\ge r})-(\min(s,r)-q)\right]\ge0 .
 \tag{R}
\]
Indeed, no comparison through $i$ sees a new column. In each later comparison column $s$ adds $\min(s,r)-q$ occupied slots of type $i+1$, except that comparison $i+1$ adds one fewer if $s\ge r$. Only benchmark $i+1$ increases, by $s$ per column. Inequality (R) is checked for every neighboring state and every $w\le h<u$ by the integer calculation below. It concerns the full sum. Individual summands can be negative.

Make this extension whenever possible and take $i$ to be the final length of the initial full segment. If $i<b$ then $h_{i+1}<w_i$. The layer conditions now force all lengths after row $i$ to be nonincreasing. Impose the following condition whenever $i<r\le b$ and $q_r\le w_i$.
\[
 \rho w_i(Y_{i+1}-Y_{r+1})\le(q_r-q_i)Y_i+y_i-y_r. \tag{2}
\]
Consider a column $s\le h_{i+1}$, and let $r$ be the last row containing it. If $q_r\le s$, then every comparison $j\ge i$ counts all $x_r^j-x_i^j$ slots of rows $i+1,\ldots,r$ in that column. The sum of their weighted costs is $(q_r-q_i)Y_i+y_i-y_r$. Earlier comparisons can only add cost. Their total benchmark benefit from the tail rows is at most $\rho w_i(Y_{i+1}-Y_{r+1})$, so the column's contribution **from the tail rows** is nonpositive.

If $q_r>s$, every comparison observing the column already has $x_r^j\ge s$. Adding the column to all remaining rows can only increase $G$, since no additional slot is counted. These columns form an initial interval $1,\ldots,c$, possibly empty, because $r$ is nonincreasing in $s$. Thus $G$ is bounded above by its value for the full initial segment followed by the common length $c<w_i$. For $c>0$ we also have $q_b>c$. If $i=b$ use $c=0$.

For $r=i+1$, (2) after division by $Y_{i+1}$ is
\[
 (\rho w_i+1)\alpha_{i+1}
 \le(q_{i+1}-q_i)(1+t_i)+t_i,
 \qquad \alpha_j=y_j/Y_j.
\]
Here $\alpha_b=1$ and otherwise $\alpha_j=t_j/(1+t_j)$. For $r\ge i+2$ it suffices to check
\[
 \rho w_i\le (q_{i+2}^{\min}-q_i)(1+t_i)+t_i-1
\]
when the least possible target $q_{i+2}^{\min}\le w_i$, since $y_r\le Y_{i+1}$. These local checks cover every instance of (2).

## The weighted inequality for common lengths

Let $H(x)=x(x+1)/2$ for positive integers and zero otherwise. Set
\[
 U_j=\sum_{h<j}q_h(w_{h+1}-w_h),\qquad
 J(w;r,c)=H(w-r)-H(\min(w,c)-r),
\]
\[
 V_i(r,c)=eH(w_i)-U_i+
 \frac{1}{Y_i}\sum_{j<i}y_j\big[eH(w_j)-U_j-J(w_j;r,c)\big].
\]
For a full initial segment through $i$ and common length $c$ afterward, the score at $j<i$ is $H(w_j)-U_j-J(w_j;q_i,c)$. Indeed, for each boundary $h<j$, the first $q_h$ slots lose the columns from $w_h+1$ through $w_{h+1}$. The slots after $q_i$ also lose the columns beyond $c$. At $j=i$ replace $q_i$ by $q_i-1$ in the $J$ term. At $j>i$ the score is $H(w_i)-U_i-J(w_i;q_i,c)$, since no row earns anything beyond $w_i$. These formulas use $x_b^j\ge c$ whenever $c>0$. The benchmarks are $H(w_j)$ for $j\le i$ and $H(c)$ afterward.

Consequently for $i<b$ the desired strict negativity is equivalent to
\[
 (1+t_i)V_i(q_i,c)>
 t_i J(w_i;q_i-1,c)+J(w_i;q_i,c)-\rho[H(w_i)-H(c)]. \tag{3}
\]
For $c<q_i-1$ the $J$ terms are equal to their values at $q_i-1$, and the right side is no larger. It suffices to check $q_i-1\le c<w_i$. For $i=b$ the requirement is simply
\[
 V_b(q_b,q_b-1)>H(w_b-q_b+1). \tag{4}
\]
For every query $(r,c)$, $V_1=eH(w_1)$ and
\[
 V_{i+1}(r,c)=(1+t_i)V_i(r,c)+e[H(w_{i+1})-H(w_i)]
   -q_i(w_{i+1}-w_i)-t_i J(w_i;r,c). \tag{5}
\]
This follows by substitution, using $Y_i=(1+t_i)Y_{i+1}$.

## Checking the whole family

Run `python3 -B -O barrier.py`. The [integer certificate](barrier.py) chooses each $t_i$ as a positive multiple of $1/M$, $M=10^{12}$, using only the previous and current pairs and their index. Once a path is fixed, take $y_b=1$ and successively $y_i=t_iY_{i+1}$ backward. The ratios used in (2)–(5) are therefore consistent. For (R) the code accumulates the sum from $u$ down to $w+1$, multiplying through by the positive $10000$ times the denominator of $\alpha_{i+1}$. Each center requires 72,218 such suffix checks. At the last row $\alpha_b=1$.

Each state stores lower bounds on $V_i(r,c)$ for all needed current and future queries. Values are in units $1/M$. The single entry called `FLAT` omits the past $J$ terms. A query can use it whenever $J$ at the largest possible earlier deadline is zero, since $J$ is nonnegative and nondecreasing in that deadline. The initial values are exact. At each step apply (5), rounding downward, and take a separate minimum for each argument over the earlier pair being forgotten. The coefficient $1+t_i$ is positive, so induction gives a lower bound for every path to the state. The minima for distinct arguments need not come from the same history.

For reproducibility, begin with $t_i\le64$ in the first four stages and $t_i\le4$ later. Using the stored lower value $v$ for $V_i(q_i,c)$, write (3) as $a>t_i d$ with
\[
 a=v-e[H(w_i)-H(c)]+q_i(w_i-c),\qquad
 d=J(w_i;q_i-1,c)-v .
\]
This uses $J(w_i;q_i,c)=H(w_i)-H(c)-q_i(w_i-c)$ for $c\ge q_i-1$. The code checks $a>0$, takes the tightest strict grid bound when $d>0$, then caps $t_i$ if needed for the preceding one-row condition (2) using the smallest preceding multiplier. It rechecks (3) in its displayed form and (2) separately for all applicable neighboring states. There is no optimality assumption.

There are 81 valid choices for the first three pairs, including those handled immediately by $(2,2)$. The remaining thirteen positions have nine independent choices each. For each center the calculation uses 1,103 states. There are 9,755 local partial-column checks at center A and 9,701 at center B, each count including the perturbations. The smallest certified lower bounds on the terminal slack in (4) multiplied by $M$, with downward rounding at each step, are $11322667016756732$ and $103481235231335960$, respectively. Both are positive. This proves (1) over both families.

As a separate check, the script computes the unrestricted layer maximum directly for each center and the coordinatewise smallest and largest choices in its family with $q_1=1$. It counts occupied slots in each column and maximizes in reverse row order. Given $h_i<w_i$ one may follow it only with $h_{i+1}\le h_i$, whereas $h_i=w_i$ allows every following length. All six maxima are strictly negative. This last calculation is a cross-check on six paths. The proof over all paths uses (R) and (2)–(5).
