import RecordExtraction
import RecordSmall
import Mathlib.Data.Finset.Max

/-! Strict log-concavity of every row of the extracted formula and
a sharp restriction on the possible set of maximizing indices. -/
noncomputable section
open Finset
namespace ForestPeak

theorem strict_reduced {p : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hp : 0 < p) (h : ((k : ℝ)+1)*p ≤ 1) : StrictAt p k := by
  rcases lt_or_ge k 9 with he | he
  · have hh : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact strict_2 hp
    · exact strict_3 hp
    · exact strict_4 hp
    · exact strict_5 hp
    · exact strict_6 hp
    · exact strict_7 hp
    · exact strict_8 hp
  exact strict_large he hp h

theorem strict_log_concavity {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    forestRow n (k-1) * forestRow n (k+1) < (forestRow n k)^2 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  apply row_strict_of_reduced hk hkn
  apply strict_reduced hk (inv_pos.mpr hn)
  rw [← div_eq_mul_inv, div_le_iff₀ hn, one_mul]
  exact_mod_cast (by omega : k+1 ≤ n)

def IsMode (n j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ n ∧ ∀ i, 1 ≤ i → i ≤ n → forestRow n i ≤ forestRow n j

theorem exists_mode {n : ℕ} (hn : 1 ≤ n) : ∃ j, IsMode n j := by
  obtain ⟨j, hj, hm⟩ := exists_max_image (Icc 1 n) (forestRow n)
    ⟨n, mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  exact ⟨j, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2,
    fun i hi hin => hm i (mem_Icc.mpr ⟨hi, hin⟩)⟩

theorem after_drop {n i : ℕ} (hi : 2 ≤ i) (hin : i < n)
    (h : forestRow n i ≤ forestRow n (i-1)) :
    forestRow n (i+1) < forestRow n i := by
  have hs := strict_log_concavity hi hin
  rw [sq] at hs
  exact lt_of_mul_lt_mul_left
    ((mul_le_mul_of_nonneg_right h (row_pos (by omega : 1 ≤ i+1) hin).le).trans_lt hs)
    (row_pos (by omega : 1 ≤ i) hin.le).le

theorem no_rebound {n i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ n)
    (h : forestRow n i ≤ forestRow n (i-1)) :
    forestRow n j ≤ forestRow n (j-1) ∧ forestRow n j ≤ forestRow n i := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨h, le_rfl⟩
  | succ j hij ih =>
    have hp := ih (by omega)
    have e := after_drop (by omega : 2 ≤ j) (by omega : j < n) hp.1
    rw [Nat.add_sub_cancel]
    exact ⟨e.le, e.le.trans hp.2⟩

theorem mode_span {n i j : ℕ} (hi : IsMode n i) (hj : IsMode n j) : j ≤ i+1 := by
  by_contra! ht
  have h₀ := hi.1
  have h₁ := hj.2.1
  have h : forestRow n (i+1) ≤ forestRow n (i+1-1) := by
    rw [Nat.add_sub_cancel]
    exact hi.2.2 _ (by omega) (by omega)
  have hz := no_rebound (by omega : 2 ≤ i+1) (by omega : i+1 ≤ j-1)
    (by omega : j-1 ≤ n) h
  have hs := after_drop (by omega : 2 ≤ j-1) (by omega : j-1 < n) hz.1
  rw [Nat.sub_add_cancel hj.1] at hs
  exact (hj.2.2 _ (by omega : 1 ≤ j-1) (by omega)).not_gt hs

end ForestPeak
