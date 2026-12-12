# A universally middle automorphic loop failing the antiautomorphic inverse property

R. Britten, M. Kinyon, K. Kunen and J. D. Phillips, [Loops with universal and semi-universal flexibility](https://doi.org/10.4064/bc129-2), Banach Center Publications 129 (2025), 35–49, ask in §7, Problem 7.3, for a loop in every loop isotope of which each middle inner mapping is an automorphism, although the original loop lacks the antiautomorphic inverse property. The answer is **yes**.

## The multiplication rule

All vector coordinates and scalar bits are over the field of two elements. Integers encode binary vectors with the low bit first. Use the carrier

    L = P × W × F₂,   P = F₂²,   W = F₂⁵.

This has 256 elements. For x=(p,w,t) and y=(q,v,s), define

    xy = (p+q, w+v+k, t+s+f+u·w+b·v).

The dot is the usual binary dot product. The four parameters (k,u,b,f) depend only on (p,q).

| p \ q | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 0 | (0,0,0,0) | (0,0,0,0) | (0,0,0,0) | (0,0,0,0) |
| 1 | (0,0,11,0) | (20,1,10,0) | (0,3,8,0) | (4,2,9,0) |
| 2 | (0,0,20,0) | (10,3,23,0) | (3,4,16,0) | (1,7,19,0) |
| 3 | (0,0,31,0) | (14,2,29,1) | (11,7,24,1) | (29,5,26,1) |

The neutral element is (0,0,0). To solve xz=y, the first coordinate of z must be p+q. Read (k,u,b,f) at (p,p+q). Then the same product formula on x,y using the modified parameters (k,u+b,b,f+b·k) gives z. For zx=y instead, read at (p+q,p) and use (k,b+u,u,f+u·k). Thus both equations have unique solutions. Write these operations as l(x,y) and r(x,y) respectively.

The left and right inverses agree. Indeed, to solve either inverse equation one reads the same diagonal cell, and there (u+b)·k is always zero. Denote this common inverse by J.

## The failed identity

Encode (p,w,t) by p+4w+128t using ordinary integer addition. For x=1 and y=2 the table gives xy=3, J(x)=81, J(y)=14 and

    J(xy) = 247,    J(y)J(x) = 119.

Hence AAIP fails.

## The universal identity

Fix arbitrary a,b and put

    I(y,z) = r(a,y) l(b,z)
    T(x,y) = b l(r(a,x), I(y,x)).

By the division laws, I(x,T(x,y)) = I(y,x). Thus y ↦ T(x,y) is the middle inner mapping in this principal isotope. This follows the paper's left-to-right convention for R(x)L(x)⁻¹. It is a bijection as the composite of a right translation and an inverse left translation. The required equality for all a,b,x,y,z is

    T(x,I(y,z)) = I(T(x,y),T(x,z)).                                  (1)

Here is a finite calculation proving (1) without enumerating 256⁵ tuples. Fix the five P coordinates. Every expression built from product and the two divisions has a constant P coordinate. Its W and last coordinates are of the form

    w₀ + Σ dᵢ wᵢ,      t₀ + Σ (dᵢ tᵢ + cᵢ·wᵢ),

where dᵢ is a bit and cᵢ belongs to W. A variable starts with zero offsets, one dᵢ equal to one, and all cᵢ zero. To combine two expressions, use the product or the appropriate modified division parameters. The new offsets are obtained by applying the operation to the old offsets. For each i, combine (d,c) and (d′,c′) into

    (d+d′, c+c′+d u+d′ b).

This rule follows by expanding the two dot products. It proves the displayed affine form by induction. The exact 4⁵-case comparison of the two sides of (1) gives identical offsets and all five coefficient pairs in every case. Fiber.lean performs this comparison by kernel reduction, and Sound.lean proves that evaluating a combined expression agrees with combining the evaluations.

There is also a short independent way to reproduce the calculation. The Python checker constructs both divisions by inverting the rows and columns of the multiplication table. For each of the 1,024 choices of P coordinates, compare (1) first with all remaining bits zero and then with just one of the 30 remaining bits set. These 31,744 comparisons determine both affine maps and pass.

## Arbitrary loop isotopes

Let n be another loop operation with identity e and bijections F,G,H satisfying H(n(x,y))=F(x)G(y). Put a=G(e), b=F(e). Evaluating at the identity shows F(x)=r(a,H(x)) and G(y)=l(b,H(y)). Consequently H carries n to I and transports its middle inner mapping to T. Applying (1) and using injectivity of H proves multiplicativity for each middle inner mapping of n. This proves universality for all loop isotopes, completing the answer to Problem 7.3.
