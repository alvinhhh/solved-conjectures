# When does a blend of raw voting scores respect dominance?

[Question and verification](README.md) · [Lean theorem](../../lean/CostAnswer.lean) · [Exact checks](verify.py)

A voter's raw Banzhaf score counts swings. Their raw Public Good score counts minimal winning coalitions containing them. How much weight on swings ensures that the resulting ranking respects dominance?

The answer for weighted games with at most $n$ players is
$$
\max\left\{0,\frac{n-3}{n-1}\right\},\qquad n\ge2.
$$
It stays the same if every losing coalition must have a winning complement. These are [Conjecture 1](https://arxiv.org/pdf/1411.0944v1#page=17) and the [strong-game conjecture](https://arxiv.org/pdf/1411.0944v1#page=20) of Freixas and Kurz. The proof counts the places where replacing a player can change a loss to a win. Each such place contributes exactly two to the difference of the swing scores. It can explain at most $n-3$ excess minimal coalitions after a correction for the empty set.

Lean proves the exact thresholds for weighted and strong weighted games in Theorem A. Theorems B and C below are additional written results on proper and constant-sum games. They establish sharpness of the respective lower bounds in [Lemmas 11 and 13](https://arxiv.org/pdf/1411.0944v1#page=19).

## Setup

A simple game on $N$ declares each coalition winning or losing. Supersets of winning coalitions win, the empty set loses, and $N$ wins. A weighted game has nonnegative real player weights and a positive quota. A coalition wins exactly when its total weight reaches the quota. A game is *proper* if no two winning coalitions are disjoint, *strong* if every losing coalition has winning complement, and *constant-sum* if both hold.

Write $B_i$ for the number of winning coalitions made losing by removing $i$, and $P_i$ for the number of inclusion-minimal winning coalitions containing $i$. We use the raw scores throughout. Voter $i$ dominates $j$ if replacing $j$ by $i$ in a winning coalition missing $i$ always leaves a winning coalition. For $0\le\alpha\le1$ the score is
$$
s_i(\alpha)=\alpha B_i+(1-\alpha)P_i.
$$
By Definitions [8](https://arxiv.org/pdf/1411.0944v1#page=5), [13](https://arxiv.org/pdf/1411.0944v1#page=9) and [14](https://arxiv.org/pdf/1411.0944v1#page=11), the cost of a class at $n$ is the infimum of $\beta\in[0,1]$ such that $s_i(\alpha)\ge s_j(\alpha)$ for **every** $\alpha\in[\beta,1]$, every game in the class with at most $n$ voters and every dominant pair $i,j$. Each bound below is attained. We first use $n$ for the actual size of the game. The final thresholds are nondecreasing with size, and games with at most one voter have no distinct pairs to check.

## Two counts

Take distinct voters $i,j$ with $i$ dominating $j$. Write $N'=N\setminus\{i,j\}$, $m=n-2$ and $T+x=T\cup\{x\}$. For $T\subseteq N'$ put
$$
\begin{aligned}
\mathcal D&=\{T:T+i\text{ wins and }T+j\text{ loses}\},\qquad d=|\mathcal D|,\\
A&=\{T:T+j\text{ is minimal winning and }T+i\text{ is not}\},\\
B&=\{T:T+i\text{ is minimal winning and }T+j\text{ is not}\}.
\end{aligned}
$$
In the difference $D_P=P_j-P_i=|A|-|B|$, coalitions containing both players cancel. So do pairs in which both replacements are minimal winning.

**Lemma 1.** $B_i-B_j=2d$.

Split the swings for $i$ into those without $j$ and those with $j$. The former require $T$ losing and $T+i$ winning. The latter require $T+j$ losing and $T+i+j$ winning. Subtract the corresponding counts for $j$. In each case domination leaves exactly the members of $\mathcal D$, since for these $T$ loses and $T+i+j$ wins.

**Lemma 2.** For each $T\in A$ the set $R(T)=\{k\in T:T-k\in\mathcal D\}$ is nonempty. In particular,
$$
|A|\le\sum_{T'\in\mathcal D}a(T'),\qquad
a(T')=|\{k\in N'\setminus T':T'+k\in A\}|\le m-|T'|.
$$

Indeed, $T+j$ is minimal winning. Thus $T$ loses and $T+i$ wins by domination. The latter coalition is not minimal, so it stays winning after removal of some $k\in T$. But $T-k+j$ loses by minimality. Counting these deletions in reverse proves the inequality.

The score difference is $2\alpha d-(1-\alpha)D_P$. If $D_P\le0$, the pair costs zero. Otherwise the pair requires exactly $\alpha\ge D_P/(D_P+2d)$. Lemma 2 ensures $d>0$ in this case.

## Theorem A. Weighted and strong weighted games

For every simple game,
$$
D_P\le\sum_{T'\in\mathcal D}(m-|T'|)-[\varnothing\in\mathcal D]\le(n-3)d.
$$

If $\varnothing\in\mathcal D$, the singleton $\{i\}$ wins and $\{j\}$ loses. Thus $\varnothing\in B$, which gives the subtraction in Lemma 2's count. Each nonempty $T'$ contributes at most $m-1$, and the subtraction gives the same bound for the empty set. This proves the estimate.

When $n\le3$ the estimate gives $D_P\le0$. Otherwise the threshold is at most $(n-3)/(n-1)$. For sharpness use [Freixas and Kurz, Lemma 8](https://arxiv.org/pdf/1411.0944v1#page=17), the weighted game $[2;2,1,\ldots,1]$. Every losing coalition omits the heavy player, so the game is strong. Comparing the heavy player with any light player, only $T=\varnothing$ lies in $\mathcal D$. The minimal winners are the heavy singleton and the pairs of lights. Thus $d=1$ and $D_P=n-3$, proving both assertions.

## Theorem B. Proper games

For $n\ge4$ and a proper game we have $D_P\le(n-4)d$. If $\{i\}$ wins, every winning coalition meets it, so $A$ is empty. Suppose $\{i\}$ loses. Now $\varnothing\notin\mathcal D$. Every singleton $\{a\}\in\mathcal D$ gives a different member of $B$. Indeed, $\{a,i\}$ wins, $\{a,j\}$ loses, and both $\{a\}$ and $\{i\}$ lose. Subtracting one for each such singleton from Lemma 2's bound leaves at most $m-2$ per member of $\mathcal D$.

When $D_P>0$, this bounds $D_P/(D_P+2d)$ by $(n-4)/(n-2)$. For $n\le3$ Theorem A suffices. For $n\ge5$ the sharp example of [Lemma 11](https://arxiv.org/pdf/1411.0944v1#page=19) is
$$
[2n-3\,;\ n-1,n-2,n-2,1,\ldots,1].
$$
The weights sum to less than twice the quota. Calling the first three players $i,j,k$, the minimal winners are $\{i,j\},\{i,k\}$ and each $\{j,k,x\}$ with $x$ light. The only member of $\mathcal D$ is $\{k\}$. Thus $D_P=n-4$ and $d=1$, giving cost $\max\{0,(n-4)/(n-2)\}$ for proper weighted games at $n\ge3$. The two-player cost is zero.

## Theorem C. Constant-sum games

We claim that $2D_P\le(n-5)d$ when $n\ge5$. If $\{i\}$ wins, the proof of Theorem B already gives $D_P\le0$. Suppose it loses.

**Pair the sets.** Put $U'=N'\setminus T'$. A coalition wins exactly when its complement loses. Applying this to $T'+i$ and $T'+j$ gives $T'\in\mathcal D$ exactly when $U'\in\mathcal D$. Since $\varnothing\notin\mathcal D$, each of the $d/2$ complementary pairs has $1\le s=|T'|\le m-1$.

**Count the possible deletions.** Set
$$
X(T')=\{x\in T':T'-x+i\text{ loses}\}.
$$
Within a pair write $a=a(T')$, $b=a(U')$, $X=X(T')$ and $K=X(U')$.

1. We have $a\le |K|$ and $b\le |X|$. If $k\in U'$ and $T'+k\in A$, the complement of the winning coalition $T'+k+j$ is $U'-k+i$, which loses. Thus $k\in K$. Interchange the two sets for the second inequality.
2. If $X=T'$, then $T'\in B$. Indeed $T'$ loses, all the $T'-x+i$ lose, and $T'+i$ wins. When $s=1$, the loss of $\{i\}$ ensures $X=T'$. When $s=m-1$, it ensures $K=U'$.
3. Each $k\in U'$ with $T'+k\in A$ gives $|R(T'+k)|\ge1+b$. Removing $k$ recovers $T'$. For each of the $b$ choices of $x\in T'$ with $U'+x\in A$, minimality of $U'+x+j$ makes $U'+x-k+j$ lose. Its complement $T'-x+k+i$ wins. Meanwhile $T'-x+k+j$ loses by minimality of $T'+k+j$. Hence deleting $x$ gives another member of $\mathcal D$.

**Split the count.** Give each deletion of $T\in A$ leading to $\mathcal D$ weight $1/|R(T)|$. Lemma 2 ensures the total for $T$ is one. By step 3,
$$
|A|=\sum_{T'\in\mathcal D}\sum_{\substack{k\in U'\\T'+k\in A}}\frac{1}{|R(T'+k)|}
\le\sum_{T'\in\mathcal D}\frac{a(T')}{1+a(U')}.
$$
Using step 2 to subtract distinct members of $B$, each complementary pair contributes at most
$$
c=\frac{a}{1+b}+\frac{b}{1+a}-\sigma,
\qquad \sigma=[X=T']+[K=U'].
$$
Step 1 gives $a\le m-s-1+[K=U']$ and $b\le s-1+[X=T']$.

If $b=0$, then $c\le m-s-1-[X=T']\le m-3$, using step 2 for $s=1$. Interchanging $T'$ and $U'$ handles $a=0$. If both are positive, then
$$
c\le(a+b)/2-\sigma\le(m-2-\sigma)/2.
$$
For $m\ge4$ this is at most $m-3$. For $m=3$ at least one of the two sets is a singleton, giving $\sigma\ge1$ and the same bound. Summing gives $D_P\le(m-3)d/2$.

For $D_P>0$ the resulting threshold is at most $(n-5)/(n-1)$. For $n\le4$ use properness and Theorem B. At $n\ge6$ the example of [Lemma 13](https://arxiv.org/pdf/1411.0944v1#page=20) is
$$
[2n-5\,;\ n-2,n-3,n-3,1,\ldots,1].
$$
The total weight is twice the quota minus one, so the game is constant-sum. With the previous names and $L$ the light voters, the minimal winners are $\{i,j\},\{i,k\},\{i\}\cup L$ and $\{j,k,x\}$ for $x\in L$. Now $\mathcal D=\{\{k\},L\}$. Hence $D_P=n-5$ and $d=2$, giving the sharp cost $\max\{0,(n-5)/(n-1)\}$ at every $n\ge2$.
