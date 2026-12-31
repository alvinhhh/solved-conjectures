# Six rank-two symmetric matrices in characteristic two

For a finite family $\mathcal A$ of matrices over a field $K$, let $M_{\mathcal A,r}$ consist of the subfamilies whose entire $K$-linear span has rank at most $r$, meaning that every matrix in that span has rank at most $r$.

[Lew, *Studies in topological combinatorics*, §3.5.3, Conjecture 3.5.14](https://www.math.cmu.edu/~alanlew/files/theses/phd%20thesis.pdf#page=76) asks whether for rank-two symmetric generators the complex is always $r$-collapsible. The [field setup](https://www.math.cmu.edu/~alanlew/files/theses/phd%20thesis.pdf#page=73) does not exclude characteristic two. There is a counterexample over **every** field of characteristic two, including infinite fields such as $\mathbb F_2(t)$.

## The six matrices

Take $r=2$ and let the generators be the $4$-by-$4$ matrices
$$
                   A_{ij}=E_{ij}+E_{ji},\qquad 1\le i<j\le4 ,
$$
where $E_{ij}$ is a matrix unit. Each has rank two and is symmetric. The three pairs of disjoint edges of the complete graph are
$$
                 (12,34),\quad (13,24),\quad (14,23).
$$
A subfamily containing both members of one pair admits a sum of rank four, as is seen by reordering the coordinates into two invertible blocks of order two. Conversely a combination with coefficients $x_{ij}$ has determinant
$$
                 (x_{12}x_{34}+x_{13}x_{24}+x_{14}x_{23})^2 .
$$
Indeed in the permutation expansion the four-cycles cancel with their inverses, leaving only the three double transpositions. The determinant vanishes whenever the available support misses at least one edge of each pair. All the combinations are alternating, hence have even rank by the two-row and two-column pivot argument in [the alternating case](PROOF.md#4-alternating-matrices). Thus in that situation their ranks are at most two.

The faces are exactly the sets taking at most one element of each of the three pairs. Each maximal face takes one element of every pair. A face of size at most two omits an entire pair, and either choice in that pair extends it to a different maximal face. Hence no first elementary $2$-collapse is possible, with the [free-face size convention of the thesis](https://www.math.cmu.edu/~alanlew/files/theses/phd%20thesis.pdf#page=40). Deleting maximal faces one at a time costs at most three. The collapsibility number is exactly three.

## Larger thresholds

For $r\ge2$ put $k=\lfloor r/2\rfloor+1$. Take the same matrix units on the $2k$ coordinates of $K_{2k}$. Since minus equals plus in characteristic two, these are also alternating generators. By the [independent-pair criterion](PROOF.md#4-alternating-matrices), the resulting complex is exactly the family of graphs with no perfect matching. By [the graph theorem and its sharpness example](MATCHING.md#3-sharpness) its collapsibility number is
$$
                       3k-3=3\lfloor r/2\rfloor.
$$
This exceeds $r$ for every even $r\ge2$ and every odd $r\ge5$. The six-matrix disproof stands on its own and needs no matching-complex homology. These examples give no disproof in other characteristics.
