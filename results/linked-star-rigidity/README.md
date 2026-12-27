# Critical colorings of even-linked double stars

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/LinkedStarEmbed.lean) · [Checks](verify.py)

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

The answer to [AFTD OP-2592](https://rainwangphy.github.io/aftd-platform/problems/#OP-2592) is **yes**. For $p\ge2$ and $2\le m\le n<2m+p$, let $T$ be a path on $2p$ vertices with $n$ leaves added at one end and $m$ at the other. Every red-blue coloring on $n+2m+3p-2$ vertices avoiding a monochromatic $T$ is, up to relabeling and color exchange, two red cliques of orders
$$
 n+m+2p-1,\qquad m+p-1
$$
with all cross edges blue.

This is the strict second branch of the Ramsey formula. At equality $n=2m+p$, two equal red cliques of order $n+p-1$ with blue cross edges give a different critical coloring. The strict inequality is necessary.

## Question and method

[OP-2592 in the December 25 export](https://github.com/rainwangphy/aftd-platform/blob/89023ecb98f9a1bd8cba20d26ba25ba690febcd7/web/data/kb.json.gz) is a proposed uniqueness question. [Karamchedu, Karamchedu, Klawe and Vindas-Meléndez, Conjecture 1](https://arxiv.org/html/2611.19632v1) ask for the numerical Ramsey value. That formula has an [AFTD proof](https://rainwangphy.github.io/aftd-platform/d/even_linked_double_star_ramsey_conjecture/). The argument here uses ideas from these sources and [Li's unpolarized-pair analysis](https://doi.org/10.5281/zenodo.24769843).

The proof works one vertex below the forcing threshold. A path rotation produces two centers with a common pool of leaves in opposite colors. After reserving some vertices, a monochromatic cycle supplies most of the spine. When the two ends run one leaf short, the obstruction forces whole neighborhoods to coincide. The resulting cliques determine the coloring. The proof also handles the case where the initial pool supplies too few possible attachments in one color.

## Formal scope

[LinkedStar.intermediate_copy](../../lean/LinkedStarEmbed.lean) proves the tree construction in the intermediate degree case $1\le t\le k=p-1$. Given the root, its prescribed sets $X,Y$, the displayed degree conditions and a high vertex of $X$, it constructs a simple spine of order $2p$ and both disjoint sets of new leaves. It includes the [rotation bound](../../lean/LinkedRotate.lean), a [prescribed-start path theorem](../../lean/LinkedRooted.lean) with a specified number of marked vertices, and the [extension through $X$](../../lean/LinkedExtend.lean).

The derivation of the degree hypotheses, other degree ranges, support and cycle arguments, and the final classification are written. The proof identifies the external Ramsey and extremal inputs.

Run the following from the repository root with Python 3.10 or later.

    python3 -IB results/linked-star-rigidity/verify.py
    python3 -IBO results/linked-star-rigidity/verify.py

The checks cover path templates, vertex counts, reserves, rotations and local marked-path graphs with up to four unmarked and five marked vertices. They do not enumerate all critical colorings.
