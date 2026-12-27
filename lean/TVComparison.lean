import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dominating a corrected Farey separator

Write x,p,q for coordinates of profiles in the integral Farey basis.
The final comparison uses two extreme winners, not only the three
winners that determine the original margin-one optimum.
-/

namespace ThreeVote.Farey

/-- An extreme winner for the first correction, chosen to witness
the full difference of the two parent coefficients. -/
def extreme (m a x p q : ℤ) : Prop :=
  0 < x ∧ p ≤ (1-m)*x ∧ a*x ≤ q-p

/-- Value of a candidate on a lattice vector. -/
def value (t u v x p q : ℤ) : ℤ := t*x + u*p + v*q

private theorem nonpositive {t u v m a x p q X P Q : ℤ}
    (hs : 1 ≤ u+v) (hv : v ≤ 0) (hm : 1 ≤ m)
    (he : extreme m a x p q) (hw : 1 ≤ value t u v x p q)
    (hX : 0 < X) (hP : 0 ≤ P) (hQ : Q-P ≤ a*X) :
    m*X + P ≤ value t u v X P Q := by
  obtain ⟨hx,hp,hq⟩ := he
  have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ u+v by omega)
  have h₂ := mul_le_mul_of_nonpos_left hq hv
  unfold value at hw ⊢
  have h₃ : (u+v)*(m-1) - v*a < t := by
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [h₁,h₂,hw]
  have h₄ := mul_le_mul_of_nonneg_right (show (u+v)*(m-1) - v*a + 1 ≤ t by omega) hX.le
  have h₅ := mul_le_mul_of_nonpos_left hQ hv
  have h₆ := mul_nonneg (show 0 ≤ u+v-1 by omega)
    (add_nonneg (mul_nonneg (show 0 ≤ m-1 by omega) hX.le) hP)
  linarith only [h₄,h₅,h₆]

private theorem large_first {t u v m x p q X P Q : ℤ}
    (hv : 1 ≤ v) (hu : v < u) (hm : 1 ≤ m)
    (hx : 0 < x) (hp : p ≤ (1-m)*x) (hw : 1 ≤ value t u v x p q)
    (hX : 0 < X) (hP : X ≤ P) (hq : q*X < Q*x + X) :
    m*X + P ≤ value t u v X P Q := by
  have h₁ := mul_le_mul_of_nonneg_left hw hX.le
  have h₂ := mul_le_mul_of_nonneg_left hp (mul_nonneg (show 0 ≤ u by omega) hX.le)
  have h₃ := mul_lt_mul_of_pos_left hq (show 0 < v by omega)
  have h₄ := mul_nonneg (mul_nonneg (show 0 ≤ u-1 by omega) hx.le)
    (show 0 ≤ P-X+(m-1)*X from add_nonneg (sub_nonneg.mpr hP)
      (mul_nonneg (by omega) hX.le))
  have h₅ := mul_nonneg (show 0 ≤ u-1-v by omega) (mul_nonneg hX.le hx.le)
  have h₆ := mul_nonneg (show 0 ≤ v-1 by omega) (mul_nonneg hX.le (show 0 ≤ x-1 by omega))
  apply le_of_mul_le_mul_right _ hx
  unfold value at h₁ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

private theorem small_first {t u v m b₁ b₂ X P Q : ℤ}
    (hu : 1 ≤ u) (hv : u ≤ v) (hb : 1 ≤ b₂) (hb' : b₂ < b₁)
    (hw : 1 ≤ value t u v 1 (1+b₂) (1-b₁))
    (hX : 0 < X) (hP : b₂*X ≤ P) (hQ : m*X ≤ Q) (hQ₀ : 0 ≤ Q) :
    m*X + P ≤ value t u v X P Q := by
  have h₁ := mul_le_mul_of_nonneg_left hw hX.le
  have h₂ := mul_le_mul_of_nonneg_left hP (show 0 ≤ u-1 by omega)
  have h₃ := mul_nonneg (show 0 ≤ v-1 by omega)
    (add_nonneg hQ₀ (mul_nonneg (show 0 ≤ b₁-2 by omega) hX.le))
  have h₄ := mul_nonneg (show 0 ≤ v-u by omega) hX.le
  have h₅ := mul_nonneg (show 0 ≤ b₁-b₂-1 by omega) hX.le
  unfold value at h₁ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,hQ]

/-- The first maximizing winner has coordinates x,p,q. Axis coordinates
are X,P,Q. The strict bound qX < Qx + X keeps the integer margin. -/
def axis (a b b₂ x q X P Q : ℤ) : Prop :=
  0 < X ∧ b₂*X < P ∧ 0 ≤ Q ∧ Q-P ≤ a*X ∧ P-Q ≤ b*X ∧ q*X < Q*x+X

/-- A single choice of separator works simultaneously on all axes.
The comparison allows any quota for the competing representation:
its four winner bounds only use that the origin loses. -/
theorem dominates {ι : Type*} {X P Q : ι → ℤ} {a b b₁ b₂ m n : ℤ}
    {t u v x p q x' p' q' : ℤ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hb : 1 ≤ b₂) (hb' : b₂ < b₁)
    (em : extreme m a x p q) (en : extreme n b x' q' p')
    (major : m*x < q) (axes : ∀ i, axis a b b₂ x q (X i) (P i) (Q i))
    (first : 1 ≤ u+v) (second : 1 ≤ value t u v 1 (1+b₂) (1-b₁))
    (wm : 1 ≤ value t u v x p q) (wn : 1 ≤ value t u v x' p' q') :
    (∀ i, m*X i + P i ≤ value t u v (X i) (P i) (Q i)) ∨
    (∀ i, n*X i + Q i ≤ value t u v (X i) (P i) (Q i)) := by
  by_cases hu : u ≤ 0
  · right
    intro i
    obtain ⟨hX,_,hQ,_,hPQ,_⟩ := axes i
    have w' : 1 ≤ value t v u x' q' p' := by unfold value at wn ⊢; omega
    have h := nonpositive (by omega : 1 ≤ v+u) hu hn en w' hX hQ hPQ
    unfold value at h ⊢
    omega
  left
  intro i
  obtain ⟨hX,hP,hQ,hQP,_,hq⟩ := axes i
  have XP := (show X i ≤ b₂*X i by simpa using mul_le_mul_of_nonneg_right hb hX.le).trans hP.le
  by_cases hv : v ≤ 0
  · exact nonpositive first hv hm em wm hX (hX.le.trans XP) hQP
  obtain ⟨hx,hp,_⟩ := em
  by_cases h : v < u
  · exact large_first (by omega) h hm hx hp wm hX XP hq
  have mq : m*X i < Q i := by
    have bound := mul_le_mul_of_nonneg_right (show m*x+1 ≤ q by omega) hX.le
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [bound,hq]
  exact small_first (by omega) (by omega) hb hb' second hX hP.le mq.le hQ

end ThreeVote.Farey

#print axioms ThreeVote.Farey.dominates
