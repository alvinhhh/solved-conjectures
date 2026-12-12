# A counterexample with 21 components

This concerns [Wang and Cheng, pp. 2–3, equation (2)](https://www.columbia.edu/~bc2159/LR5.pdf#page=2). For every $n\ge21$ there are sorted vectors $\lambda,\mu$ of strictly positive rates such that $\mu-\lambda$ is a basic $l$-vector but the likelihood-ratio comparison of the independent maxima fails. Here some rates are unchanged. The common-increment theorem is a separate strengthening in a more restrictive direction.

Take $n=21$ and the following rates, where superscripts in parentheses denote repetition, and $t_0=\log(100/99)$.
$$
 \lambda=(1000,1001^{(7)},1280^{(13)}),\qquad
 \mu=(1001^{(8)},1281^{(13)}).
$$
The difference is $(1,0^{(7)},1^{(13)})$. In the definition take $p=n$. There are no negative entries and the first coordinate is one.

For rates $a_i$ write $F(t)=\prod_i(1-e^{-a_i t})$, $f=F'$ and $H=f'/f$. The density is positive at every positive time. Put $w_a=a/((100/99)^a-1)$ and $S=\sum_iw_{a_i}$. Logarithmic differentiation of $F$ gives
$$
 H(t_0)=S-\frac{\sum_i w_{a_i}(a_i+w_{a_i})}{S}.
$$
In particular both quantities in the following calculation are rational. Exact integer division gives
$$
 \lfloor 10^9 H_\lambda(t_0)\rfloor=-1031695136863,\qquad
 \lfloor 10^9 H_\mu(t_0)\rfloor=-1031694303118.
$$
It follows that $H_\lambda(t_0)-H_\mu(t_0)<-833744/10^9<-1/1200$. The derivative of $\log(f_\lambda/f_\mu)$ is strictly negative there. This contradicts the required monotonicity.

For a check independent of this formula write $\prod_i(1-y^{a_i})=\sum_j c_j y^j$, and let $D=\sum_i a_i$. The same $H(t_0)$ is the quotient of the integers
$$
 \sum_j j^2 c_j\,99^j100^{D-j}\quad\text{and}\quad
 -\sum_j j c_j\,99^j100^{D-j}.
$$
The denominator is positive. Compute the coefficients by multiplying one binomial expansion for each distinct rate, with its stated multiplicity. The file `witness.py` carries out both computations and checks equality by cross multiplication.

For each fixed $n>21$, append $n-21$ equal entries $M>1281$ to both rate vectors. The vectors stay sorted, and the difference just acquires trailing zeros. Since $w_M$ and $w_M(M+w_M)$ both tend to zero as $M\to\infty$, the two new scores tend to their old values. The strict gap therefore persists for all sufficiently large $M$. No limiting or zero rate is used in an instance.

The matching lower bound on the dimension follows from the [positive result through dimension 20](threshold.md).
