import Mathlib.Order.Bounds.Basic
import PackelCharge
import PackelLabels
import PackelSum
import PackelSharp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Packel
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

/-- The total proportion of the marked voters. -/
def proportion (w : α → ℕ) (m : ℕ) : ℚ :=
  ((∑ i, w i : ℕ) : ℚ) / (((∑ i, w i : ℕ) : ℚ) + m)

omit [DecidableEq α] in
private theorem card_bound (w : α → ℕ) (hw : ∀ i, 0 < w i) :
    Fintype.card α ≤ ∑ i, w i := by
  simpa using (sum_le_sum (s := univ) (f := fun _ => (1:ℕ)) (g := w) (fun i _ => hw i))

private theorem aggregate (w : α → ℕ) (m T : ℕ) (hw : ∀ i, 0 < w i) (ht : 0 < T) :
    markedTotal w m T * (((∑ i, w i : ℕ) : ℚ) + m) ≤
      2 * ((∑ i, w i : ℕ) : ℚ) * groupsTotal w m T := by
  let W := ∑ i, w i
  have hu : 0 ≤ unitTotal w m T := sum_nonneg (fun S _ => units_nonneg w m T S)
  have hx : 0 ≤ markedTotal w m T :=
    sum_nonneg (fun S _ => mul_nonneg (Nat.cast_nonneg _) (mass_nonneg w m T S))
  rw [total_split w m T ht]
  change _ * ((W:ℚ) + m) ≤ 2 * (W:ℚ) * _
  by_cases h : m ≤ W
  · have hm : (m:ℚ) ≤ W := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left hm hx, mul_nonneg (Nat.cast_nonneg (α := ℚ) W) hu]
  · have hle : ∀ i, w i + (m-W) ≤ m := by
      intro i
      have hi : w i ≤ W := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have hc := charge_sum w m T (m-W) (charge_pair w m T (m-W) hw (Nat.sub_le _ _) hle)
    have hr : (Fintype.card α : ℚ) ≤ W := by exact_mod_cast card_bound w hw
    rw [Nat.cast_sub (by omega : W ≤ m)] at hc
    linarith [mul_le_mul_of_nonneg_right hr hu]

/-- The aggregate Deegan–Packel index is at most twice the marked share
of the total voting weight, for every legal quota and every marked list. -/
theorem power_le_twice (w : α → ℕ) (m T : ℕ) (hw : ∀ i, 0 < w i)
    (ht : 0 < T) (hu : T ≤ m + ∑ i, w i) : power w m T ≤ 2 * proportion w m := by
  have hp : (0:ℚ) < ((∑ i, w i : ℕ):ℚ)+m := by
    exact_mod_cast (show 0 < (∑ i, w i)+m by omega)
  rw [power_grouped, proportion, ← mul_div_assoc, div_le_div_iff₀ (groups_positive w m T ht hu) hp]
  exact aggregate w m T hw ht

theorem ratio_le_two (w : α → ℕ) (m T : ℕ) (hw : ∀ i, 0 < w i)
    (ht : 0 < T) (hu : T ≤ m + ∑ i, w i) (hW : 0 < ∑ i, w i) :
    power w m T / proportion w m ≤ 2 := by
  have hp : 0 < proportion w m := by unfold proportion; positivity
  exact (div_le_iff₀ hp).mpr (power_le_twice w m T hw ht hu)

/-- The family in Example 5.1 excludes every smaller rational constant. -/
theorem ratio_sharp (c : ℚ) (hc : c < 2) :
    ∃ k : ℕ, 2 ≤ k ∧ c < power (fun _ : Fin 1 => k) (k-1) k /
      proportion (fun _ : Fin 1 => k) (k-1) := by
  obtain ⟨k,hk,h⟩ := sharp_family c hc
  refine ⟨k,hk,?_⟩
  rw [power_grouped, singleton_power _ (by omega)]
  simpa [proportion] using h

/-- Definition 5.2, with a nonempty marked electorate and valid quotas. -/
def ratios : Set ℚ :=
  {r | ∃ (n : ℕ) (w : Fin n → ℕ) (m T : ℕ), (∀ i, 2 ≤ w i) ∧
    0 < T ∧ T ≤ m + ∑ i, w i ∧ 0 < ∑ i, w i ∧
    r = power w m T / proportion w m}

/-- The least possible uniform upper bound for the ratio is exactly two. -/
theorem sharp_bound : IsLUB ratios 2 := by
  constructor
  · rintro r ⟨n,w,m,T,hw,ht,hu,hW,rfl⟩
    exact ratio_le_two w m T (fun i => by have := hw i; omega) ht hu hW
  · intro c hc
    by_contra! h
    obtain ⟨k,hk,hc'⟩ := ratio_sharp c h
    have hmem : power (fun _ : Fin 1 => k) (k-1) k /
        proportion (fun _ : Fin 1 => k) (k-1) ∈ ratios := by
      refine ⟨1, fun _ => k, k-1, k, fun _ => hk, by omega, ?_, ?_, rfl⟩
      · simp
      · simp; omega
    exact (not_le_of_gt hc') (hc hmem)

#print axioms Packel.sharp_bound
#print axioms Packel.power_le_twice
#print axioms Packel.ratio_le_two
#print axioms Packel.ratio_sharp
end Packel
