import TVFamily
import Mathlib.Basic.Real.Basic

/-!
# Slack certificates for the three tight winning profiles

The same identities compare both real and integral competitors. The first
column of slack coefficients dominates the second, as does the third.
-/

namespace ThreeVote.Family

def left (d : ℤ) := b d * ell d - a d
def middle (d : ℤ) := p d * ell d - a d
def right (d : ℤ) := p d * b d - b d - p d

theorem column_bounds {d : ℤ} (hd : 2 ≤ d) :
    a d ≤ left d ∧ 0 < middle d ∧ middle d ≤ a d ∧ p d ≤ right d ∧
    a d ≤ b d * f d ∧ middle d ≤ p d * f d := by
  obtain ⟨hp,hb,ha,_,_⟩ := parameters hd
  have hpb : 0 < p d := by omega
  have hb0 : 0 < b d := by omega
  have ha0 : 0 < a d := by omega
  have hr : p d ≤ right d := by
    unfold right
    nlinarith [mul_nonneg (show 0 ≤ p d - 3 by omega) (show 0 ≤ b d - p d by omega)]
  have id₁ : p d * left d = b d * a d - d := by
    unfold left a ell b p
    ring
  have id₂ : b d * middle d = p d * a d - d := by
    unfold middle a ell b p
    ring
  have lm : 0 < middle d := by
    by_contra! neg
    nlinarith only [id₂, mul_nonpos_of_nonneg_of_nonpos hb0.le neg,
      mul_le_mul_of_nonneg_right (show 1 ≤ p d by omega) ha0.le, show d < a d by omega]
  have am : middle d ≤ a d := by
    apply le_of_mul_le_mul_left _ hb0
    rw [id₂]
    nlinarith
  refine ⟨?_,lm,am,hr,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hpb
    rw [id₁]
    nlinarith [mul_le_mul_of_nonneg_right (show p d + 1 ≤ b d by omega) ha0.le]
  · have eq : p d * (b d * f d - a d) = (right d - p d) * a d + d := by
      unfold right f a ell b p
      ring
    have nn := mul_nonneg (sub_nonneg.mpr hr) ha0.le
    have pos : 0 ≤ p d * (b d * f d - a d) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right pos hpb)
  · have eq : p d * f d - middle d = (p d - 1) * a d - 2 * middle d := by
      unfold f middle
      ring
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ p d - 1 by omega) ha0.le]

variable {K : Type*} [CommRing K]

/-- Unit-margin separation, with quota in translated coordinates. -/
def fits [PartialOrder K] (d : ℤ) (u v w q : K) : Prop :=
  ∀ x y z : ℤ, box d x y z →
    (d ≤ score d x y z → q ≤ u*x + v*y + w*z) ∧
    (score d x y z < d → u*x + v*y + w*z ≤ q - 1)

theorem slack_expansion (d : ℤ) (u v w r s t : K)
    (r₀ : r = (1 - (p d : K))*u + v + f d*w - 1)
    (s₀ : s = u + (1 - (b d : K))*v + f d*w - 1)
    (t₀ : t = u + v - ell d*w - 1) :
    d*u = (b d : K)*a d + left d*r + a d*s + (b d : K)*f d*t ∧
    d*v = (p d : K)*a d + a d*r + middle d*s + (p d : K)*f d*t ∧
    d*w = (p d : K)*b d + b d*r + p d*s + right d*t := by
  subst r s t
  unfold left middle right f ell a b p
  push_cast
  constructor
  · ring
  constructor <;> ring

theorem tests [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℤ} (hd : 2 ≤ d) {u v w q : K} (h : fits d u v w q) :
    1 ≤ q ∧ q ≤ (1-(p d : K))*u + v + f d*w ∧
    q ≤ u + (1-(b d : K))*v + f d*w ∧ q ≤ u + v - ell d*w := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := tight_box hd
  obtain ⟨e₁,e₂,e₃,_⟩ := score_tight d
  have hzero := (h _ _ _ h₀).2 (by simp only [score, mul_zero, add_zero]; omega)
  have hfirst := (h _ _ _ h₁).1 e₁.ge
  have hsecond := (h _ _ _ h₂).1 e₂.ge
  have hthird := (h _ _ _ h₃).1 e₃.ge
  push_cast at hzero hfirst hsecond hthird
  exact ⟨by linarith only [hzero], by linarith only [hfirst],
    by linarith only [hsecond], by linarith only [hthird]⟩

end ThreeVote.Family

#print axioms ThreeVote.Family.column_bounds
#print axioms ThreeVote.Family.slack_expansion
#print axioms ThreeVote.Family.tests
