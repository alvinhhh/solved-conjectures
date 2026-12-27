# Two counterexamples at sample size two

These examples answer Conjectures 2 and 3 on [p. 206 of Huang, Dou, Kuriki and Lin](https://doi.org/10.1016/j.jmva.2012.07.009). The [general arguments](../PROOF.md) give a classification for all ranks and a single pair of smooth copulas giving strict reversal at every $n\ge2$. These two size-two examples are the ones covered by the [Lean proofs](../FORMAL.md).

## A TP₂ density whose opposite extremes have no TP₂ density

Use the intervals $(0,1],(1,2],(2,3]$ on each axis. With the first coordinate indexing rows in increasing order, put
$$
 f=\frac1{79}\begin{pmatrix}
 20&5&25\\1&1&5\\1&1&20
 \end{pmatrix}
$$
on the nine products, with density zero elsewhere. The entries of the integer matrix sum to 79. Its ordered minors of order two, in lexicographic order by row pair and then column pair, are
$15,75,0,15,375,75,0,15,15$. Hence $f$ is a TP₂ probability density on the plane.

Let $T(x,y)=\Pr(X\le x,Y>y)$. The three rows $x=1,2,3$ and three columns $y=0,1,2$ give
$$
 79T=\begin{pmatrix}50&30&25\\57&36&30\\79&57&50\end{pmatrix}.
$$
For two independent pairs the mixed tail of $(\max(X_1,X_2),\min(Y_1,Y_2))$ is $T^2$, since the two observations must both pass the same test. The probability of $(a,b]\times(c,d]$ is
$$
 T(b,c)^2-T(a,c)^2-T(b,d)^2+T(a,d)^2 .
$$
Consequently the probabilities on rows $(1,2],(2,3]$ and columns $(0,1],(1,2]$ form the matrix
$$
 \frac1{79^2}\begin{pmatrix}353&121\\1039&353\end{pmatrix}.
$$
Its determinant is $-1110/79^4$. Integrating the defining TP₂ inequality over the product of the two ordered row intervals and the two ordered column intervals would give a nonnegative determinant for **any** TP₂ density representing this law. This contradiction is independent of choices of values on null sets.

## Four equiprobable atoms reverse the correlation order

Each column in the following arrays has probability $1/4$ under its respective law.
$$
 U=\begin{pmatrix}0&1&2&4\\2&3&4&0\end{pmatrix},
 \qquad V=\begin{pmatrix}0&1&2&4\\3&4&0&2\end{pmatrix}.
$$
In either case the marginal means are $7/4,9/4$, and both variances are $35/16$. The mixed moments are $11/4,12/4$, respectively. Hence $\rho(U)=-19/35<-15/35=\rho(V)$.

Draw two columns independently with replacement. Use a fair independent coin to choose the smaller value in both coordinates or the larger value in both coordinates. Write $U_+,V_+$ for the resulting laws. Each marginal is unchanged, since the two order statistics are a rearrangement of the two values. The sums of the coordinate products over the $4\cdot4\cdot2$ equally likely outcomes are $138,136$, respectively. Therefore
$$
 \rho(U_+)=\frac{138/32-63/16}{35/16}=\frac6{35}
 >\frac5{35}=\frac{136/32-63/16}{35/16}=\rho(V_+).
$$
This example allows atoms. The polynomial copulas in the general proof give a reversal with continuous uniform marginals and strictly TP₂ densities on the unit square.

## Reproduction

Run `python3 -IB check.py` or `python3 -IBO check.py` from this directory. The [checker](check.py) enumerates all 81 pairs of cells, compares each output probability with the mixed-tail calculation, then enumerates the two laws with their rank choices and checks both marginal frequency tables. The expected output is in [results.json](results.json).
