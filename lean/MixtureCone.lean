import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace DisjointMixture

theorem two_strict {ι : Type*} [Fintype ι] (u v w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hu : ∑ i, w i * u i < 0)
    (hv : ∑ i, w i * v i < 0) :
    ∃ (i j : ι) (a : ℝ),
      0 < a ∧ a < 1 ∧
        a * u i + (1 - a) * u j < 0 ∧
        a * v i + (1 - a) * v j < 0 := by
  classical
  by_cases hboth : ∃ i, u i < 0 ∧ v i < 0
  · obtain ⟨i, hui, hvi⟩ := hboth
    refine ⟨i, i, 1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · nlinarith only [hui]
    · nlinarith only [hvi]
  · have hv_nonneg : ∀ k, u k < 0 → 0 ≤ v k := by
      intro k hk
      exact le_of_not_gt (fun hvk => hboth ⟨k, hk, hvk⟩)
    have hex : ∃ k, u k < 0 := by
      by_contra hn
      have hsum : 0 ≤ ∑ k, w k * u k := by
        apply Finset.sum_nonneg
        intro k _
        exact mul_nonneg (hw k) (le_of_not_gt (fun hk => hn ⟨k, hk⟩))
      exact (not_le_of_gt hu) hsum
    let s : Finset ι := Finset.univ.filter (fun k => u k < 0)
    have hs : s.Nonempty := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    obtain ⟨i, his, hmin⟩ :=
      Finset.exists_min_image s (fun k => v k / (-u k)) hs
    have hui : u i < 0 := (Finset.mem_filter.mp his).2
    have hvi : 0 ≤ v i := hv_nonneg i hui
    let r : ℝ := v i / (-u i)
    have hr : 0 ≤ r := div_nonneg hvi (neg_nonneg.mpr hui.le)
    have hri : r * (-u i) = v i :=
      div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hui))
    have hlow : ∀ k, u k < 0 → 0 ≤ v k + r * u k := by
      intro k hk
      have hmem : k ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hratio : r ≤ v k / (-u k) := hmin k hmem
      have hmul : r * (-u k) ≤ v k :=
        (le_div_iff₀ (neg_pos.mpr hk)).mp hratio
      nlinarith only [hmul]
    have hexj : ∃ j, v j + r * u j < 0 := by
      by_contra hn
      have hsumnonneg : 0 ≤ ∑ k, w k * (v k + r * u k) := by
        apply Finset.sum_nonneg
        intro k _
        exact mul_nonneg (hw k) (le_of_not_gt (fun hk => hn ⟨k, hk⟩))
      have hsum_eq :
          (∑ k, w k * (v k + r * u k)) =
            (∑ k, w k * v k) + r * (∑ k, w k * u k) := by
        calc
          (∑ k, w k * (v k + r * u k)) =
              ∑ k, (w k * v k + r * (w k * u k)) := by
                apply Finset.sum_congr rfl
                intro k _
                ring
          _ = (∑ k, w k * v k) + r * (∑ k, w k * u k) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsum_eq] at hsumnonneg
      have hru : r * (∑ k, w k * u k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hr hu.le
      linarith only [hsumnonneg, hru, hv]
    obtain ⟨j, hj⟩ := hexj
    have huj : 0 ≤ u j := by
      by_contra hn
      exact (not_lt_of_ge (hlow j (lt_of_not_ge hn))) hj
    have hvj : v j < 0 := by
      have hprod : 0 ≤ r * u j := mul_nonneg hr huj
      linarith only [hj, hprod]
    have hdet : v i * u j - u i * v j < 0 := by
      have hprod := mul_neg_of_pos_of_neg (neg_pos.mpr hui) hj
      have heq :
          (-u i) * (v j + r * u j) = v i * u j - u i * v j := by
        calc
          (-u i) * (v j + r * u j) =
              (r * (-u i)) * u j - u i * v j := by ring
          _ = v i * u j - u i * v j := by rw [hri]
      rwa [heq] at hprod
    let A : ℝ := u j - v j
    let B : ℝ := v i - u i
    have hA : 0 < A := by
      dsimp [A]
      linarith only [huj, hvj]
    have hB : 0 < B := by
      dsimp [B]
      linarith only [hvi, hui]
    have hD : 0 < A + B := add_pos hA hB
    have hU : A * u i + B * u j < 0 := by
      dsimp [A, B]
      nlinarith only [hdet]
    have hV : A * v i + B * v j < 0 := by
      dsimp [A, B]
      nlinarith only [hdet]
    have h_one : 1 - A / (A + B) = B / (A + B) := by
      apply (eq_div_iff (ne_of_gt hD)).mpr
      have hcancel : A / (A + B) * (A + B) = A :=
        div_mul_cancel₀ _ (ne_of_gt hD)
      nlinarith only [hcancel]
    have hnormalize (x y : ℝ) :
        A / (A + B) * x + B / (A + B) * y =
          (A * x + B * y) / (A + B) := by ring
    refine ⟨i, j, A / (A + B), div_pos hA hD, ?_, ?_, ?_⟩
    · exact (div_lt_one hD).mpr (by linarith only [hB])
    · rw [h_one, hnormalize]
      exact div_neg_of_neg_of_pos hU hD
    · rw [h_one, hnormalize]
      exact div_neg_of_neg_of_pos hV hD

#print axioms two_strict

end DisjointMixture
