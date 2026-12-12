import PackelDefs

namespace Packel
open Finset

/-- A single marked voter of weight k is the only minimal winning coalition. -/
theorem singleton_power (k : ℕ) (hk : 1 ≤ k) :
    markedTotal (fun _ : Fin 1 => k) (k-1) k /
      groupsTotal (fun _ : Fin 1 => k) (k-1) k = 1 := by
  have hs : (univ : Finset (Fin 1)).powerset = {∅, {0}} := by decide
  have h0 : ¬ valid (fun _ : Fin 1 => k) (k-1) k ∅ := by
    intro h
    have h' := h.1
    simp [need] at h'
    omega
  have h1 : valid (fun _ : Fin 1 => k) (k-1) k {0} := by
    simp [valid, need, minimal, show 0 < k by omega]
  simp only [markedTotal, groupsTotal, hs, mass, count]
  simp [h0, h1, need]

/-- Ratios from the single-voter family exceed any rational bound below two. -/
theorem sharp_family (c : ℚ) (hc : c < 2) :
    ∃ k : ℕ, 2 ≤ k ∧ c < 1 / ((k:ℚ) / ((k:ℚ) + ((k-1:ℕ):ℚ))) := by
  let q : ℚ := 1 / (2-c)
  let k := q.num.toNat + 2
  have hk : 2 ≤ k := by unfold k; omega
  have hp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hq : q < k := by
    rw [← Rat.num_div_den q, div_lt_iff₀ (by linarith : (0:ℚ) < q.den)]
    have hn : (q.num:ℚ) < k := by
      exact_mod_cast (show q.num < (k:ℤ) by unfold k; omega)
    exact hn.trans_le (le_mul_of_one_le_right hp.le hd)
  refine ⟨k, hk, ?_⟩
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp hq
  rw [one_div, inv_div, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, lt_div_iff₀ hp]
  linarith

end Packel

#print axioms Packel.singleton_power
#print axioms Packel.sharp_family
