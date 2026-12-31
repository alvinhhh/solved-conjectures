# How many parts can a primitive partition have?

Write $h(N)$ for the maximum number of parts of a partition of $N$ into at least two distinct positive integers, no one dividing another. Set $h=0$ when none exists. This is the second [question of Bratotini and Lewinter, §VI, p. 25](https://ijeijournal.com/papers/Vol13-Issue1/13012325.pdf#page=3). Their requirement of at least two parts is on p. 24.

The [finite formulas](README.md#finite-formulas) give the count and cover every small total. The proof below gives an efficient test for the maximum length. The companion proofs determine [how often one part is lost](FREQUENCY.md), [the growth of the count](COUNT.md) and [the number of finite transformation classes](CLASSES.md).

## The threshold and the result

Let $f(k)$ be the minimum sum of a primitive set of size $k$, allowing the singleton and empty set. We use [Yifan Xie's Theorem 1](https://plouffe.fr/OEIS/OEISpdf/a383621_1.pdf), also [A383621](https://oeis.org/A383621) and [A383622](https://oeis.org/A383622). Form the following multiset of **slots** indexed by pairs $(m,j)$, with weights
$$
  w(m,j)=m c_j,\qquad (m,6)=1,\quad m\ge1,\quad
  c_j=2\cdot3^j-2^j,\quad j=0,1,\ldots.
$$
List their weights as $w_1\le w_2\le\cdots$ including multiplicity. Then $f(k)=\sum_{i=1}^k w_i$. Put
$$
   K=\max\{k:f(k)\le N\},\qquad b=w_K,\qquad d=N-f(K).
$$
Here $N\ge1$. Thus $0\le d<w_{K+1}$. The distinction between a sum **at most** $N$ and a sum **equal to** $N$ is essential.

**Exact-sum theorem.** For $N=5$ and every $N\ge7$,
$$
                     h(N)\in\{K-1,K\}.
$$
For $b\ge121$ the following local rule determines which value occurs.

* If $d\ge12$, then $h(N)=K$.
* For $0\le d\le11$, pick the first $K$ slots, breaking ties in any fixed order. Allow changes only within the weight window $[b-11,b+11]$, keeping the number of selected slots fixed. Test whether their sum can increase by **exactly** $d$. Also, if $d\ge8$, test an increase of $d-8$ subject to exactly four slots of row $m=1$ being selected after the change. Include the unchanged slots when counting that row. A positive test gives $K$, and two failed or inapplicable tests give $K-1$.

For $b<121$ the [finite polynomial](README.md) determines the value exactly. This range ends at $N=3348$. The small verification below uses only direct constructions to establish the two-value bound. The excluded $N=1,2,3,4,6$ all give zero by inspection.

Both outcomes occur infinitely often. At $N=f(K)$ the optimum is attained. If $b\equiv5\pmod6$ is large and $N=f(K)+1$, no slot has weight $b+1$ since no slot has weight divisible by 3. There can be no increase of one, so $h(N)=K-1$.

## Xie's rows and a stability observation

Every integer has a unique expression $m2^u3^v$ with $(m,6)=1$. In a primitive set the $r$ entries of row $m$, sorted by increasing $v$, have strictly decreasing $u$. At index $i=0,\ldots,r-1$ they are therefore multiples of
$$
                      m2^{r-1-i}3^i .
$$
Call these $r$ displayed integers the canonical row. They sum to $m(3^r-2^r)$, the total weight of the first $r$ slots in that row. Consequently any primitive $k$-set costs at least $f(k)$ as given by the slot formula. A noncanonical row adds at least $m2^{r-1}$ to its slot cost.

For any nonempty finite selection of slots let $L$ be its largest selected weight and $U$ the least omitted weight. If $L<5U/4$, the selection uses initial segments in every row, since $3c_j\le c_{j+1}\le4c_j$. Its canonical rows form a primitive set. Indeed if $m$ properly divides $m'$ and row $m'$ has size $r'>0$, then $m'\ge5m$. The slot $(m,r')$ has weight at most $4/5$ of the selected weight $m'c_{r'-1}$ and is therefore selected. The row at $m$ has size strictly greater than $r'$. This rules out divisibility between the two rows by comparing the sums of the exponents of 2 and 3. This argument includes the initial selection of the cheapest $k$ slots and proves attainment in Xie's formula.

More generally, change the cheapest $k$ slots to **any** $k$ slots with cost increase $E\ge0$, and write $B=w_k$. Each removed weight is at least $B-E$ and each added one at most $B+E$, since the increase is the sum of all deficits of removals from $B$ and all excesses of additions over $B$. Also $L-U\le E$ by swapping a largest selected and a least omitted slot and using minimality. Thus $U\ge B-E$, so $B>5E$ suffices for $L<5U/4$. This observation will be used with $E\le24$.

## The small excess test

Suppose $b\ge121$, $0\le d\le11$ and a primitive $K$-set of sum $N$ is given. Its row sizes specify $K$ initial slots of total weight $f(K)+E$, where $0\le E\le d$. All slots below $b-E\ge110$ are selected.

For $m\ge13$ any noncanonical row would add at least 13. For $m=5,7$, the slots of weights $m,4m,14m$ are selected, and for $m=11$ at least $m,4m$ are selected. Each possible extra cost again exceeds 11. Row 1 has at least four slots since $c_3=46$. With five or more, its least extra cost is 16. With four, its canonical entries are $8,12,18,27$, and the only possible nonzero extra cost at most 11 is replacing 8 by 16. Thus the two tests exhaust all possibilities.

Conversely each selection in either test has primitive canonical rows by the stability observation. In the second test 8 can always be replaced by 16. No different entry divides 16, since any divisor is a power of 2 and the canonical rows contain no other pure power of 2. No other entry is divisible by 16 since it was not divisible by 8. This proves the rule for attaining $K$ at small excess.

## Filling the next thirteen excesses

For $12\le d\le24$, it is enough to use the two kinds of slots of weights $m,4m$ for $(m,6)=1$. These occupy exactly the following residues modulo 24, once each:
$$
                    1,4,5,7,11,13,17,19,20,23.
$$
An odd slot has $j=0$, and a slot divisible by 4 has $j=1$ because $c_j$ has exactly one factor of 2 for $j\ge2$. Thus at a tie there is no ambiguity about the status of one of the listed slots. Keep all other slots unchanged.

Here is the complete small subset-sum calculation. For $q=b\bmod24$ let $V_q$ be the integers $v\in[-24,24]$ such that $v+q$ has a listed residue. The initially selected entries are those with $v\le0$. Among increases 1 through 24 the missing ones are

| $q$ | missing |
|---|---|
| 0, 23 | 1, 3, 4, 7 |
| 1, 2, 3, 20, 21, 22 | 1, 2, 7 |
| 4, 19 | 2, 5 |
| 5, 6, 17, 18 | 1, 4, 5 |
| 7, 8, 9, 10, 13, 14, 15, 16 | 1, 2, 3, 5, 11 |
| 11, 12 | 1, 3, 4, 5, 7, 11 |

To reproduce it, start with the set of pairs $\{(0,0)\}$. For every $v$ in $V_q$ take the union of the current set with its translate by $(1,v)$. Retain the pairs with first coordinate the number of initially selected entries and subtract their initial sum from the second coordinate. The table lists the absent positive differences up to 24. In particular all the required increases occur, and $121>5\cdot24$ makes the resulting rows primitive.

## Larger adjustments

Fix an initial selection of $k$ slots with $B=w_k\ge121$. We prove that every integer gain
$$
                         25\le D\le B+15
$$
is possible while keeping $k$ entries in a primitive set.

For $25\le D\le3B/4$ use one gain $s=D$. For $3B/4<D\le B+15$, let one gain be an even integer nearest to $D/2$ and the other the difference. Both then lie strictly between $B/4$ and $3B/4$. At most one gain is odd.

Each gain removes an odd first-column slot $x$ with $B/4<x<B$ and replaces it with a slot $y=x+s$ satisfying $B<y<5B/4$. Here $x$ and any odd $y$ must be coprime to 6. If $s$ is odd choose $y=4m$ with $(m,6)=1$. Perform the odd choice first and protect its $m$ from removal.

* For an odd gain choose $4m$ in $(B,\min(5B/4,B+s))$. This interval has length at least 25. The interval for $m$ has length greater than 6. One can pick a residue $1$ or $5$ modulo 6 so that $4m-s$ is not divisible by 3. Then $x=4m-s$ is odd and coprime to 6. It cannot equal $m$ because $3m>3B/4\ge s$.
* For an even gain choose $y$ in the same interval with both $y$ and $y-s$ coprime to 6. At least one residue modulo 6 works. For a second gain the interval has length $B/4>30$, so in that residue at least five choices are available. Avoid the previous $x$, the protected $m$ if present and the previous $y$ by forbidding the corresponding choices of $y$.

These changes preserve initial segments. The removed rows had size one. A new odd slot gives a singleton row. A new $4m$ enlarges an existing singleton to size two. To verify primitivity, the original strict inequalities between sizes along proper divisibility of nonempty rows only need rechecking where a smaller row has lost a member or a larger row has gained one. A removed row has no proper multiple at or below $5B/4$. Every proper divisor row of a newly added odd $y$ has index less than $B/4$, so retains at least two entries. For a new $4m$, every proper divisor row of $m$ has index less than $B/16$, so retains at least three entries since $c_2=14$. This proves the claimed range.

All positive integers coprime to 6 occur among the weights, so consecutive weights differ by at most 4. Applying the range with $k=K$ covers every remaining $d\ge25$. In any failed small test $d\le11$. Taking $k=K-1$ gives $D=b+d\le w_{K-1}+15$. This proves the two-value bound whenever $w_{K-1}\ge121$.

## Finite start

Here $w_{55}=121$, $f(54)=3228$, $f(55)=3349$ and $w_{56}=124$. To cover $2\le K\le55$, start with the canonical minimum set $A$ for that $K$. For each $1\le d<w_{K+1}$, remove one or two members of $A$ and insert their sum plus $d$. For all 3,414 tests at least one choice gives a primitive set of size $K$ or $K-1$. The one-element outcome for $N=6$ is excluded from $h$ by definition. For $K=2$ and $N=7,8,9$ the pairs $\{2,N-2\}$ for odd $N$ and $\{3,5\}$ for 8 suffice. The case $d=0$ is automatic. This is a bounded verification of the initial range only. Its full loops appear in [the checker](verify.py).

## Computing the answer

From $t$ one obtains the number and total weight of slots of weight at most $t$ by summing, for each $j$ with $c_j\le t$, the two arithmetic progressions $c_j(6a+1)$ and $c_j(6a+5)$ for $a\ge0$, truncated at $t$. There are $O(\log(2+t))$ columns. Binary search for the first threshold whose total weight exceeds $N$, then take as many copies of its boundary weight as the remaining budget allows. This gives $K$, the cost $f(K)$ and the cut through any tie. If the remaining budget buys no copies, take the preceding occupied weight for $b$. Doubling the search limit until the total exceeds $N$ costs only logarithmically many trials, since every positive integer coprime to 6 is a slot. For the local test each of the 23 weight values has $O(\log N)$ slots. A subset-sum table using offsets from $b$ and recording the selected count in row 1 has size polynomial in $\log N$. Thus the exact algorithm runs in polynomial time in the binary input length, with the bounded finite start handled separately.
