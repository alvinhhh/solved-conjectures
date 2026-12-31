# Size of the lower order term

In [LEVELS](LEVELS.md) the error can be made explicit in order of magnitude:
$$
                    b\ge \frac{15}{64}\,d\log_2 d-O(d\log\log d).
$$
Keep $c'=15/(64\log 2)$, $t,T,h,g$ and the good indices from LEVELS, assuming $b\le c'd\log d$. Write $x=\log d$ and now take
$$
          \rho=16/15+10(\log x)/x,\qquad
          \epsilon=\eta=1/x,\qquad L=(1+\epsilon)^2/(1-\eta).
$$
We track the estimates depending on these choices. The row count in LEVELS gives
$\log_2 M\ge\tfrac12\log_2 d-O(\log x)$. The indicator inequality in CAPS gives $|S|\le (T+h)/(2\epsilon+\epsilon^2)=O(\sqrt d\,x^5)$ on the good indices.

Define $\phi(u,l)=(c'u/2)\log(u/(u-l))$. It is smooth near $(16/15,1)$, with value $1/2$ and partial derivative in $u$ equal to
$$
                   \frac{c'}2(\log16-15)<-2 .
$$
Since $L=1+O(1/x)$, it follows that $\phi(\rho,L)\le 1/2-18(\log x)/x$ eventually. Put $a=\max(\rho,rd/w)$. The function $\phi(u,L)$ decreases for $u>L$, so by (5) of CAPS each good index with $p_i\ge(1-\eta)a/d$ belongs to $S$ with probability at least
$$
            \frac{\exp(-x\phi(\rho,L))}{16r}
                 \ \ge\ \frac{x^{18}}{16r\sqrt d}
$$
using $r\le c'a x$. Since $r=O(x^2)$, expectation bounds the number of exceptional good indices by $O(d/x^{11})$. Together with all other indices of degree above $T$ their total projection mass is $O(x^{-5})$ by LEVELS. This is $o(\eta r)$ since $r\ge3$. The same trace contradiction as in LEVELS gives $a=\rho$.

Finally $\max c_j=O(\log x)$, $d/g=1+O(d^{-1/4}x)$, and $w/d=O(x)$. The last estimate in LEVELS therefore gives
$$
       \tfrac12\log_2 d-O(\log x)\le\log_2 M
                 \le \frac{32}{15}\frac{w}{d}+O(\log x).
$$
This proves the result since $w\le b$.
