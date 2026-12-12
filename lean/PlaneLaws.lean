import PlaneTaylor
import PlaneTrunc
import Mathlib.Data.Nat.Choose.Bounds

/-! Common bounds for the savings statistic and its slice averages. -/

namespace SteinerTime
open Finset
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

structure TiltData (Y U : Finset α → ℝ) (r : ℝ) : Prop where
  low : Low 10 U
  saving_le : ∀ E, |Y E| ≤ (1+(E.card:ℝ))^2
  trunc_le : ∀ E, |U E| ≤ 10 * (1+(E.card:ℝ))^10
  error : ∀ k : ℕ, k ≤ Fintype.card α →
    avg k (fun E => |Y E - U E|) ≤ (1+(k:ℝ))^11 / r^9

private theorem choose_estimate (n h : ℕ) : (n.choose h : ℝ) ≤ (1+(n:ℝ))^h := by
  exact_mod_cast (Nat.choose_le_pow n h).trans (Nat.pow_le_pow_left (by omega : n ≤ 1+n) h)

/-- Averaging both statistics over each slice cannot increase their mean
absolute difference. -/
private theorem symm_data {Y U : Finset α → ℝ} {r : ℝ} (h : TiltData Y U r) :
    TiltData (symmSlice Y) (symmSlice U) r := by
  refine ⟨low_symm 10 U h.low, ?_, ?_, ?_⟩
  · intro E
    apply avg_abs_bound E.card (card_le_univ E) Y
    intro T ht
    simpa only [(mem_powersetCard.mp ht).2] using h.saving_le T
  · intro E
    apply avg_abs_bound E.card (card_le_univ E) U
    intro T ht
    simpa only [(mem_powersetCard.mp ht).2] using h.trunc_le T
  · intro k hk
    calc
      _ = avg k (fun _ : Finset α => |avg k (Y-U)|) := by
        have he (E : Finset α) (hE : E ∈ full α k) :
            |symmSlice Y E - symmSlice U E| = |avg k (Y-U)| := by
          rw [symmSlice, symmSlice, (mem_powersetCard.mp hE).2, slice_avg_sub]
        rw [avg, avg, sum_congr rfl he]
      _ = |avg k (Y-U)| := avg_constant k hk _
      _ ≤ avg k (fun E => |Y E - U E|) := avg_abs_mono fun _ _ => le_rfl
      _ ≤ _ := h.error k hk

theorem tilt_data (D : Family α) (s : ℕ) (hd : Steiner D s) (hn : 11 ≤ Fintype.card α) :
    TiltData (saving D s) (truncSaving D 10) (rep α s) ∧
    TiltData (symmSlice (saving D s)) (symmSlice (truncSaving D 10)) (rep α s) := by
  suffices h : TiltData (saving D s) (truncSaving D 10) (rep α s) from ⟨h, symm_data h⟩
  refine ⟨low_trunc D 10, ?_, ?_, ?_⟩
  · intro E
    obtain ⟨h0, h1⟩ := saving_bounds D s hd E
    rw [abs_of_nonneg h0]
    exact h1.trans (choose_estimate E.card 2)
  · intro E
    simpa only [Nat.cast_ofNat] using trunc_bound D s hd 10 E
  · intro k hk
    have hr := rep_pos D s hd
    exact (trunc_L1 D s hd k 10 hk (by decide) hn).trans
      (div_le_div_of_nonneg_right (choose_estimate k 11) (pow_nonneg hr.le 9))

end SteinerTime

#print axioms SteinerTime.tilt_data
