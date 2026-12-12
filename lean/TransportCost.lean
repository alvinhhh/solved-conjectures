import TransportModel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A cost with no zero alternating rectangle for any rectangle-free support. -/
noncomputable section
namespace Transport
variable {A B : Type} [Fintype A] [Fintype B]

private def index (i : A) (j : B) : ℕ := (Fintype.equivFin (A × B) (i,j)).val

/-- Distinct powers of four off the support, zero on it. -/
def exposingCost (p : A → B → ℝ) (i : A) (j : B) : ℝ :=
  if 0 < p i j then 0 else (4 : ℝ) ^ index i j

theorem exposingCost_nonneg (p : A → B → ℝ) (i : A) (j : B) :
    0 ≤ exposingCost p i j := by
  unfold exposingCost
  split
  · exact le_rfl
  · exact pow_nonneg (by norm_num) _

private theorem zero_iff (p : A → B → ℝ) (i : A) (j : B) :
    exposingCost p i j = 0 ↔ 0 < p i j := by
  unfold exposingCost
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (pow_ne_zero _ (by norm_num)) (by assumption)

private theorem sep (p : A → B → ℝ) {i u : A} {j v : B} (h : (i,j) ≠ (u,v)) :
    4 * exposingCost p i j ≤ exposingCost p u v ∨
      4 * exposingCost p u v ≤ exposingCost p i j := by
  by_cases h1 : 0 < p i j
  · left
    rw [(zero_iff p i j).mpr h1, mul_zero]
    exact exposingCost_nonneg _ _ _
  by_cases h2 : 0 < p u v
  · right
    rw [(zero_iff p u v).mpr h2, mul_zero]
    exact exposingCost_nonneg _ _ _
  have hn : index i j ≠ index u v := fun he =>
    h ((Fintype.equivFin (A × B)).injective (Fin.ext he))
  simp only [exposingCost, ite_eq_right h1, ite_eq_right h2]
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · left
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hlt
  · right
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hgt

private theorem no_tie {a b c d : ℝ} (hp : 0 < a+b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hac : 4*a ≤ c ∨ 4*c ≤ a) (had : 4*a ≤ d ∨ 4*d ≤ a)
    (hbc : 4*b ≤ c ∨ 4*c ≤ b) (hbd : 4*b ≤ d ∨ 4*d ≤ b) :
    a+b ≠ c+d := by
  intro he
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rcases hbd with h|h <;> linarith only [hp,he,hab,hcd,h,ha,hb,hc,hd]
  · rcases hbc with h|h <;> linarith only [hp,he,hab,hcd,h,ha,hb,hc,hd]
  · rcases had with h|h <;> linarith only [hp,he,hab,hcd,h,ha,hb,hc,hd]
  · rcases hac with h|h <;> linarith only [hp,he,hab,hcd,h,ha,hb,hc,hd]

theorem exposingCost_rectangles {p : A → B → ℝ} (hf : Free p) :
    Rectangles (exposingCost p) := by
  intro i u j v hi hj he
  have ha := exposingCost_nonneg p i j
  have hb := exposingCost_nonneg p u v
  have hc := exposingCost_nonneg p i v
  have hd := exposingCost_nonneg p u j
  have hp : 0 < exposingCost p i j + exposingCost p u v := by
    by_contra hn
    apply hf i u j v hi hj
    · apply (zero_iff _ _ _).mp; linarith only [hn,ha,hb]
    · apply (zero_iff _ _ _).mp; linarith only [hn,ha,hb]
    · apply (zero_iff _ _ _).mp; linarith only [hn,hc,hd,he]
    · apply (zero_iff _ _ _).mp; linarith only [hn,hc,hd,he]
  exact no_tie hp ha hb hc hd (sep p (by simp [hj])) (sep p (by simp [hi]))
    (sep p (by simp [Ne.symm hi])) (sep p (by simp [Ne.symm hj])) he

theorem exposingCost_optimal {p : A → B → ℝ} (h : Margins p) :
    Optimal (exposingCost p) p := by
  refine ⟨h, ?_⟩
  intro q hq
  have hz : value (exposingCost p) p = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rcases (h.1 i j).eq_or_lt with he|hlt
    · rw [← he, mul_zero]
    · rw [(zero_iff p i j).mpr hlt, zero_mul]
  rw [hz]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (exposingCost_nonneg p i j) (hq.1 i j)

#print axioms exposingCost_rectangles
#print axioms exposingCost_optimal
end Transport
