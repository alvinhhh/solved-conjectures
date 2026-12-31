# Convexity of intermediate dimensions

For the linear and affine models of the [interpolation theorem](INTERPOLATION.md), there is no extra cost even at finite rank. This includes spaces with a named subspace of constants in the linear model, and with prescribed translations in the affine model.

**Theorem.** In either model every pair $g,h$ of positive lag $m$ factors into $m$ primary steps on the original carrier with precisely those forward and reverse composites. More precisely, if the algebra has finite rank, the ranks of the minimal stages $Z_0,\ldots,Z_m$ form a convex sequence.

It suffices to prove the second assertion. Indeed, the endpoint ranks are both the ambient rank, so convexity bounds every intermediate rank by it. The exact test gives the desired ladder. Infinite rank was already covered by interpolation.

## Direction spaces

Write $W_i$ for $Z_i$ in the linear case and its direction space in the affine case. Put $D=\Delta V_0$ and $E_i=W_i/D$, so that the algebra rank of $Z_i$ is $\dim E_i$ in the linear case and $1+\dim E_i$ in the affine case. These quotient dimensions are finite even when $D$ is infinite-dimensional.

Write $u_i:W_{i-1}\to W_i$ and $v_i:W_i\to W_{i-1}$ for the linear parts of the two arrows between stages. They act as
$$
               u_i:(x,y)\mapsto(xa_*,y),\qquad
               v_i:(x,y)\mapsto(x,yb_*),
$$
where $a_*,b_*$ denote the linear parts of the original maps. In the affine model an endomorphism is affine because it preserves all affine combinations, and its linear part fixes $V_0$ pointwise by the translation operations. In both models the arrows fix $D$ pointwise. Denote the induced linear maps on $E_i$ by bars.

Define the loss and gain at step $i$ by
$$
 k_i=\dim\ker\bar u_i,\qquad
 q_i=\dim(E_i/\bar u_i(E_{i-1})).
$$
Then $\dim E_i-\dim E_{i-1}=q_i-k_i$. We show $k_{i+1}\le k_i$ and $q_i\le q_{i+1}$.

## Losses decrease

Every element of $\ker\bar u_i$ has a unique representative in $\ker u_i$. If $u_i(w)=d\in D$, subtract $d$ from $w$, and use that $u_i$ is injective on $D$. For $i<m$, an element of $\ker u_{i+1}$ has the form $(x,0)\in W_i$ with $xa_*=0$. Applying $v_i$ leaves this vector unchanged and puts it in $W_{i-1}$, where it belongs to $\ker u_i$. This gives the first inequality.

## Gains increase

The subspaces of directions of $L_i$ and $R_i$ span $W_i$, since the two sets meet by (2) of the interpolation proof. In the linear case these are just the subspaces themselves. The directions of $L_i$ come from $u_i(W_{i-1})$, and those of $R_i$ come from $v_{i+1}(W_{i+1})$, by the two surjections on images in the construction. Thus
$$
                       E_i=\bar u_i(E_{i-1})+\bar v_{i+1}(E_{i+1}).
$$
Moreover $v_{i+1}\circ u_{i+1}=u_i\circ v_i$ on $W_i$, as each sends $(x,y)$ to $(xa_*,yb_*)$. Consequently $\bar v_{i+1}$ induces a surjection
$$
             E_{i+1}/\bar u_{i+1}(E_i)
                    \longrightarrow E_i/\bar u_i(E_{i-1}).
$$
This gives the second inequality. The successive differences are nondecreasing, proving convexity. In particular the [minimum positive primary length](MATRIX.md) for ordinary finite matrices is always the minimum positive lag.
