# An affirmative answer to Problem 7.5

R. Britten, M. Kinyon, K. Kunen and J. D. Phillips, [Loops with universal and semi-universal flexibility](https://doi.org/10.4064/bc129-2), Banach Center Publications 129 (2025), 35–49, [author manuscript](https://euclid.nmu.edu/~jophilli/uflex.pdf), [arXiv:2312.06061v1](https://arxiv.org/abs/2312.06061). In §7, Problem 7.5 asks whether some commutative universally flexible loop has the antiautomorphic inverse property but fails to be middle Bol. No order or minimality restriction appears. The construction below has order 1024.

## Identities

Write D(x,y) for the unique element t such that xt = y. Commutativity also makes it the solution of tx = y. For u,v fixed, put x ∘ y = D(u,x) D(v,y). Universal flexibility means that for all u,v,x,y we have x ∘ (y ∘ x) = (x ∘ y) ∘ x, as in the paper's §2, equation (1). This tests all loop isotopes. Indeed, if an isotope has product F(x) G(y) after transport to the original set, with bijections F,G and identity h, then F(x) G(h) = x and F(h) G(y) = y force these two divisions. The inverse law is J(xy) = J(y)J(x), with xJ(x) = J(x)x = 1. The middle Bol identity in the same section is

    x D(yz,x) = D(z,x) D(y,x).

## Coordinates

Let P be the vector space of binary pairs. All additions are modulo two. Write [a,b] for the determinant of two vectors, and put φ(r,s) = (1+r)s. For x = (p,w) and y = (q,v) in Q = P × P define

    k = p if p = q, otherwise 0
    m(x,y) = (p+q, w+v+k)
    c(x,y) = [k,w+v] + φ(k).

The element (0,0) is neutral. Multiplication is symmetric. One solves m(x,d(x,y)) = y with

    t = p if q = 0, otherwise 0
    d(x,y) = (p+q,w+v+t)
    b(x,y) = [t,v] + φ(t).

Indeed the first component forces p+q and hence the correction t, forcing the second component as well. Here b(x,y) = c(x,d(x,y)) by alternation. Adjoining a bit, the product of (x,i) and (y,j) is (m(x,y),i+j+c(x,y)). Its division is (d(x,y),i+j+b(x,y)). This is a relabeling of the paper's Table 3. The proof does not require that identification.

Take three coordinates x₁,x₂,x₃ in Q and one bit i. Restrict their first components to

    p₁=(a,b), p₂=(a,c), p₃=(a,b+c).

The second components w₁,w₂,w₃ range independently over P. Thus there are 2^(3+6+1) elements. Define the product by applying m componentwise and taking final bit

    i + j + Σ c(xᵣ,yᵣ).

Use the analogous division with d,b. The constraints are linear and preserved under both operations. Each coordinate equation determines a unique quotient and the last bit is then forced. We have a commutative loop with all-zero identity.

## Universal flexibility

For the single-coordinate calculation define

    T = m(d(u,y),d(v,x))
    H(u,v,x,y) = m(d(u,x),d(v,T))
    C(u,v,x,y) = b(u,x)+b(u,y)+b(v,x)+c(d(u,y),d(v,x))+b(v,T)+c(d(u,x),d(v,T)).

For each of the 16⁴ quadruples u,v,x,y in Q, direct substitution gives

    H(u,v,x,y)=H(v,u,x,y),   C(u,v,x,y)=C(v,u,x,y).

The Lean proof factors this calculation into just 4⁴ cases. For fixed first components u,v,x,y write U,V,X,Y for the four second components. Put K(p,q)=p if q=0 and 0 otherwise. Define

    t=u+y+v+x, l=u+x+v+t
    A=K(u,x), B=K(v,x), C₀=K(u,y), E=K(u+y,t), G=K(v,t), I=K(u+x,l)
    j=C₀+B, n=j+E, w=A+n+G.

Expanding the two operations and using bilinearity gives H=(l,Y+w+I) and

    C = [E+G,U+V] + [A+B+E+G,X] + [C₀+I+E+G,Y]
        + φ(A)+φ(C₀)+φ(B)+φ(E)+φ(G)+φ(I)+[E,j]+[G,n]+[I,w].

For example the final determinant uses the second-coordinate sum Y+w, since the two copies of each of U,V,X cancel. All coefficients and constant terms are unchanged by swapping u,v. The Lean lemma desc_symm checks all 256 cases by kernel reduction. Lemma eval_eq proves the expansion. The standalone C check tests the entire 32-element loop independently, including all values of each auxiliary bit, constructing its division by inverting table rows.

In the constructed loop the left side of flexibility has coordinates H and bit i_y + Σ C. The u,v,x input bits each occur twice. By commutativity of the original multiplication, the right side equals the same expression with u and v interchanged. Thus the two single-coordinate equalities imply universal flexibility.

## Inverse and obstruction

The inverse keeps all pᵣ and the final bit unchanged and replaces each wᵣ by wᵣ+pᵣ. In the product with the original element the three determinant terms vanish and the remaining correction is

    (1+a)b + (1+a)c + (1+a)(b+c) = 0.

This map preserves each m because the first component of a product is p+q. It preserves c as well, since [k,p+q] vanishes whether k=0 or p=q. Hence it satisfies the antiautomorphic inverse property by commutativity.

Take x,y,z with (a,b,c) equal respectively to (0,0,1), (1,0,0), (0,1,0), all wᵣ and all final bits initially zero. The left and right sides of the middle Bol identity have the same first nine bits and different final bits. With a,b,c in bits 0,1,2, the three wᵣ pairs in bits 3–8 in coordinate order, and the final bit in position 9, they are 27 and 539 respectively. This disproves the identity and proves the requested existence.

The smaller order-32 loop alone fails the inverse law. Its single-bit inverse changes by φ(p), whose polarization is the determinant. The three dependent projections force the sum of these changes to vanish while allowing the displayed three-input obstruction.
