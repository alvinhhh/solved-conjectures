# All optimizing marked sizes

The [earlier large-sample result](REFERENCES.md#the-sufficiently-large-sample-theorem) classifies winning families in its range. Here the variable is the integer marked count, with no size restriction. This refinement uses the lower bound of $1/4$ in the interior case of the known range and the strict comparison certificate in [the main proof](PROOF.md). The finite checks below are independent of its code.

Write $k$ for the reduced sample size and $p=k/n$. In each row of the main table take **every** entry attaining its row minimum, interpreting $U_a$ as size $a$ and $L_b$ as size $n-b$, with repetitions removed. At $p=1/2$ take all odd sizes instead. At $(n,k)=(10,4)$ add size 8. This is the full set. If the original sample size exceeded $n/2$, apply $i\mapsto n-i$ to this set, since complementing both sample and marks preserves the event.

## Exhaustion

* If $p<1/4$ and $i\ge2$, then for $ip\le1$ the event includes hitting one designated mark and also hitting a second while missing the first. The latter disjoint event has positive probability. For $i=n-1$ the probability is $1-p>p$. In every remaining case the known bound gives $U_i\ge1/4>p$.
* If $n=rk$ with $r=3,4$, randomly partition into $r$ groups of size $k$. The number meeting at least $t=\lceil i/r\rceil$ marks has expectation $rU_i$ and is at least one. For $i\ge2$ it can be at least two with positive probability, since $2t\le i$ and $t\le k$. Put $t$ marks in each of two groups and distribute the rest in the remaining slots. Thus only size 1 minimizes. For $r=2$, symmetry gives $U_i=(1+\Pr(X_i=i/2))/2$, and the central mass is positive exactly for even $i$.
* For the remaining fractions and $n\ge60$, use both tails up to $n/2$. Every tested tail strictly exceeds the proposed minimum. At $2/5$ the two incident omission lists intersect only in $U_3$. In the last open band the extra omission $U_3$ strictly exceeds $U_5$, since their difference is
  $$
    3(k)_2(n-k)_2(n-2k)/(n)_5>0.
  $$
  This follows by subtracting the two exclusive events on nested three- and five-sets. All remaining omissions are table entries.
* For $2\le n<60$, [switch.py](switch.py) compares the predicted set with **all** minimizers of $\sum_{j=\lceil ik/n\rceil}^{\min(i,k)}\binom ij\binom{n-i}{k-j}$ over $1\le i<n$, for all 1,711 original pairs. Below half the only distinct ties in this range are $(7,2)$ at sizes 1 and 4 (count 6), and $(10,4)$ at 3 and 8 (count 70). The two labels coincide at $(8,3)$ and $(7,3)$, giving a single size 3 and 5 respectively.

## Switching at fixed reduced sample size

Write $H_{s,h}(n)$ for the probability of at least $h$ successes in a uniform $s$-subset of a population with $k$ successes. Add one failure. With probability $s/(n+1)$ replace a uniform member of the old subset by the new element, otherwise keep the subset. The result is uniform by symmetry conditional on inclusion of the new element. Hence
$$
 H_{s,h}(n)-H_{s,h}(n+1)
 =\frac{h}{n+1}\frac{\binom kh\binom{n-k}{s-h}}{\binom ns}.
$$
In the three open bands in order, the pairs $(s,h)$ for $U$ and $1-L$ are respectively
$$
 ((1,1),(3,1)),\quad ((3,2),(5,2)),\quad ((5,3),(2,1)).
$$
Each has $k\ge h$ and $n-k\ge s-h$ throughout its band. Thus as $n$ increases within the band, $U$ strictly decreases and $L$ strictly increases. The winners occur in order $L$, equality, $U$, allowing empty stages and at most one equality.

### Exact existence of both strict winners

For $k\ge4$, the following table describes the whole band as $n$ varies. “Both” means each candidate wins strictly for some integer $n$, with no assertion that the crossing occurs at an integer.

| Pair | Integer interval for $n$ | Both | Otherwise |
|---|---|---|---|
| $U_1,L_3$ | $[3k+1,4k-1]$ | always | — |
| $U_3,L_5$ | $[\lfloor5k/2\rfloor+1,3k-1]$ | odd $k\ge7$ or even $k\ge24$ | only $U_3$ |
| $U_5,L_2$ | $[2k+1,\lfloor(5k-1)/2\rfloor]$ | odd $k\ge5$ or even $k\ge12$ | only $L_2$ |

For $k=1$ all three intervals are empty. For $k=2$ only the first is nonempty, giving the tie at 7. For $k=3$ the first has both strict winners and the others are the two coincident choices above.

To verify the table it suffices to test the signs of $U-L$ at the two endpoints. Multiply by $(n)_d$ for $d=3,5,5$ respectively. After substituting the endpoint and splitting by parity wherever a floor occurs, this is a polynomial of degree at most $d$ in the progression index. Use unit steps from $k=3$ for both endpoints of the first row and from $k=4$ for the two endpoints without floors in the other rows. For endpoints with a floor use steps of two starting at the listed parity thresholds. On these progressions the desired signs are positive at the first endpoint and negative at the last. The checker verifies all 44 forward differences of orders 0 through $d$ at the respective starts after multiplying by the desired sign. They are strictly positive, so the Newton expansion proves the signs for every nonnegative index. The 15 earlier parity cases are checked directly at the exceptional endpoint.

Run `python3 -IB switch.py` or `python3 -IBO switch.py`. Neither run rechecks the large-population certificate, which is checked separately in [verify.py](verify.py).
