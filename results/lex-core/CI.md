# Candidate-interval approval ballots

[Question and verification](README.md) · [Voter intervals](VI.md)

[Question 2](https://arxiv.org/pdf/2108.01987#page=19) also asks about the restricted preference domains. For candidate-interval approval, verifying membership of a given committee in the core is coNP-complete. This holds with the candidate order supplied, an integral Hare quota, and every candidate approved. The same conclusion holds for linearly consistent approval by [Proposition 3](https://arxiv.org/pdf/2108.01987#page=11).

For approval voters a proposal of size at most the committee size wins a strict comparison precisely by increasing the number of approved names. Thus nonmembership is in NP. Given a nonempty proposal, count its strict supporters and test affordability.

## From cuts to intervals

Take an instance of [unweighted Max-Cut](https://www.sciencedirect.com/science/article/pii/0304397576900591) (Garey, Johnson and Stockmeyer, 1976) on a simple graph with vertices $1,\ldots,N$, $E\ge1$ edges and target $1\le t\le E$. Put $r=N+2$ and $k=r+1$. Use the following active interval of $2r$ candidates. A plus sign denotes a candidate outside the given committee $W$ and a minus sign denotes a member. Each sign represents a different candidate.

$$
 -\ \ +\ +\ \big|\ \underbrace{-\ +\ \big|\quad\cdots\quad -\ +\ \big|}_{N-1\ \text{pairs}}\ \ +\ +\ \ -
$$

Number the bars $1,\dots,N$. Append two more members of $W$ after the active interval. Thus $W$ has $r-1$ active names and size $k$. All prefixes and suffixes below are within the active interval. A bar separates candidates and has no width.

For a proposal $T$ write $D$ at each boundary for the number of proposed names in the prefix minus the number of members of $W$ there. A voter approving the interval between two boundaries supports $T$ exactly when $D$ is greater at the right boundary than at the left. Write $x_i$ for $D$ at bar $i$.

Put $M=4E+1$. Use the following voters.

* At each bar take $M$ copies of the prefix ending there with its first name removed, and $M$ copies of the suffix beginning there with its last name removed.
* For each edge $i<j$ take two voters approving the interval between bars $i,j$, one approving the full prefix ending at $i$, and one approving the full suffix starting at $j$.

There are $C=2NM+4E$ such voters. Set

$$
 L=2NM+E+t,\qquad q=C+1.
$$

Add $rq-L$ voters approving the entire active interval and $q+L-C$ approving just the two appended names. The total is $kq$, so the Hare quota is exactly $q$. These are positive multiplicities of polynomial size.

## Correctness

Every blocking proposal needs at least $q$ supporters. The voters for the appended pair cannot improve and the first $C$ voters alone are too few. Hence the proposal must have at least $r$ active names. Size $k=r+1$ would require unanimity, which is impossible. Consequently a block uses exactly $r$ active names and needs at least $L$ supporters among the first $C$ voters.

Losing any group of $M$ identical comparisons leaves at most $C-M< L$ such supporters. The first boundary after the initial minus sign has $D\ge-1$. The boundary immediately before the final active minus sign has $D\le2$ since the active interval ends with $D=1$. The two comparisons at every bar therefore force $0\le x_i\le1$.

Conversely, every bit vector is feasible. Omit the two end names of the active interval, take $1+x_1$ names from the first two plus signs, then $1+x_{i+1}-x_i$ names from the pair between bars $i$ and $i+1$, and finally $2-x_N$ of the last two plus signs. The counts are in range and telescope to $r$. Both groups of comparisons at each bar are then won since their outer boundary values are $-1$ and $2$.

For any proposal passing all these comparisons the number of strict supporters from each edge is

$$
 2(1-x_i)x_j+x_i+(1-x_j)=1+\mathbf{1}_{x_i\ne x_j}.
$$

Thus the target $L$ is reached exactly when the cut has at least $t$ edges. This proves the reduction. The [finite check](check_ci.py) compares the construction with direct blocking tests.
