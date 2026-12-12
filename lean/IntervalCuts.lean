import IntervalBasic

namespace InfinityGap
open Finset

private theorem prefix_a_dvd (a b z : ℕ → ℕ) (m j : ℕ) :
    (∏ ℓ ∈ Ico j m, a ℓ) ∣ prefixMass (node a b m) z j := by
  have term (i : ℕ) (hi : i ≤ j) :
      (∏ ℓ ∈ Ico j m, a ℓ) ∣ node a b m i * z i := by
    unfold node
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    apply prod_dvd_prod_of_subset
    intro ℓ hℓ
    obtain ⟨hl, hu⟩ := mem_Ico.mp hℓ
    exact mem_Ico.mpr ⟨hi.trans hl, hu⟩
  suffices ∀ i ≤ j, (∏ ℓ ∈ Ico j m, a ℓ) ∣ prefixMass (node a b m) z i from
    this j le_rfl
  intro i hi
  induction i with
  | zero => rw [prefix_zero]; exact term 0 hi
  | succ i ih =>
    rw [prefix_succ]
    exact dvd_add (ih (by omega)) (term (i+1) hi)

private theorem prefix_b_mod (a b z : ℕ → ℕ) (m : ℕ) {j k : ℕ} (h : j ≤ k) :
    Nat.ModEq (∏ ℓ ∈ range (j+1), b ℓ)
      (prefixMass (node a b m) z j) (prefixMass (node a b m) z k) := by
  induction k, h using Nat.le_induction with
  | base => exact Nat.ModEq.rfl
  | succ k hk ih =>
    rw [prefix_succ]
    apply ih.trans
    apply Nat.left_modEq_add_iff.mpr
    unfold node
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact prod_dvd_prod_of_subset _ _ b (range_mono (Nat.succ_le_succ hk))

theorem compound_cuts {a b : ℕ → ℕ} {m : ℕ} (h : Compound a b m) :
    Cuts (node a b m) b m := by
  intro k _ j hj u v he
  have hc : Nat.Coprime (∏ ℓ ∈ Ico j m, a ℓ) (∏ ℓ ∈ range (j+1), b ℓ) := by
    apply Nat.Coprime.prod_left
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    apply Nat.Coprime.prod_right
    intro ℓ hℓ
    exact h.2 i hu ℓ ((Nat.le_of_lt_succ (mem_range.mp hℓ)).trans hl)
  have factor : node a b m j * b j =
      (∏ ℓ ∈ Ico j m, a ℓ) * (∏ ℓ ∈ range (j+1), b ℓ) := by
    rw [node, prod_range_succ, Nat.mul_comm (∏ ℓ ∈ range j, b ℓ), Nat.mul_assoc]
  rw [factor]
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  constructor
  · exact (prefix_a_dvd a b u m j).modEq_zero_nat.trans (prefix_a_dvd a b v m j).zero_modEq_nat
  · have hu := prefix_b_mod a b u m hj.le
    rw [he] at hu
    exact hu.trans (prefix_b_mod a b v m hj.le).symm

end InfinityGap
