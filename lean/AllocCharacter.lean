import AllocLaw
import AllocEscape
import AllocInteger

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SeriesAllocation
open Set Filter Topology CriticalDirection

/-- No extra condition on the larger new size beyond ordering and total count. -/
def ForAllLarger (a b c : ℕ) : Prop :=
  ∀ d : ℕ, c ≤ d → a+b ≤ c+d → Ordered a b c d

theorem cap_same_fails {a b : ℝ} (ha : 0 < a) (h : a < b) : ¬ Cap a b a := by
  intro hcap
  have hp := sub_pos.mpr h
  let t := 3/(b-a)
  have ht : 0 < t := by unfold t; positivity
  have he : b*t-a*t = 3 := by
    rw [← sub_mul]
    exact mul_div_cancel₀ _ hp.ne'
  have hut := mul_pos ha ht
  have hvt := mul_pos (ha.trans h) ht
  have hf : 1 ≤ F (a*t) := by
    unfold F
    rw [le_div_iff₀ hut]
    linarith [Real.add_one_le_exp (a*t)]
  have hi := hcap t ht
  rw [phi, div_le_iff₀ (add_pos (F_pos hut) (F_pos hvt))] at hi
  linarith only [hi, hf, congrArg (fun z => z * F (a*t)) he]

theorem integer_iff {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c) :
    Cap a b c ↔ Test a b c := by
  by_cases h : c < b → a < c
  · exact cap_test ha hab hac h
  push Not at h
  have e : c = a := Nat.le_antisymm h.2 hac
  subst c
  have hp := Nat.sub_pos_of_lt h.1
  have hf := cap_same_fails (by exact_mod_cast ha : (0:ℝ) < a)
    (by exact_mod_cast h.1 : (a:ℝ) < b)
  apply iff_of_false hf
  unfold Test
  rw [or_iff_right (not_le.mpr h.1), Nat.sub_self, zero_pow ha.ne', mul_zero]
  exact not_le.mpr (by positivity)

theorem holds {a b c d : ℕ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c)
    (hcd : c ≤ d) (hs : a+b ≤ c+d) (h : Test a b c) : Ordered a b c d := by
  have hc := ha.trans_le hac
  apply (score_ordered ha (ha.trans_le hab) hc (hc.trans_le hcd)).mpr
  intro t ht
  have ht' := (integer_iff ha hab hac).mpr h t ht
  refine envelope (mul_pos (by exact_mod_cast ha) ht)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) ht.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hac) ht.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcd) ht.le) ?_ ht'
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ht.le

theorem eventually_fails {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c)
    (h : ¬ Test a b c) :
    ∀ᶠ d : ℕ in atTop, c ≤ d ∧ a+b ≤ c+d ∧ ¬ Ordered a b c d := by
  have hc := ha.trans_le hac
  have hi := mt (integer_iff ha hab hac).mp h
  unfold Cap at hi
  push Not at hi
  obtain ⟨t, ht, hj⟩ := hi
  have he := escape_nat (mul_pos (by exact_mod_cast hc : (0:ℝ) < c) ht) hj ht
  filter_upwards [he, eventually_ge_atTop c, eventually_ge_atTop (a+b)] with d hd hcd hs
  refine ⟨hcd, hs.trans (Nat.le_add_left _ _), ?_⟩
  intro ho
  exact (not_le.mpr hd) ((score_ordered ha (ha.trans_le hab) hc (hc.trans_le hcd)).mp ho t ht)

theorem criterion {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c) :
    ForAllLarger a b c ↔ Test a b c := by
  refine ⟨?_, fun h _ hcd hs => holds ha hab hac hcd hs h⟩
  intro h
  by_contra hn
  obtain ⟨d, hd, hs, hf⟩ := (eventually_fails ha hab hac hn).exists
  exact hf (h d hd hs)

#print axioms ForAllLarger
#print axioms cap_same_fails
#print axioms integer_iff
#print axioms holds
#print axioms eventually_fails
#print axioms criterion
end SeriesAllocation
