import SSIDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace SSI
open Finset

/-- The largest natural number strictly below a positive real number. -/
private theorem strictFloor {x : ℝ} (hx : 0 < x) :
    ∃ n : ℕ, (n : ℝ) < x ∧ x ≤ (n : ℝ) + 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx).ne'
  refine ⟨n, Nat.lt_ceil.mp ?_, ?_⟩
  · rw [hn]
    exact Nat.lt_succ_self n
  · simpa only [hn, Nat.cast_succ] using Nat.le_ceil x

private theorem chooseScale {μ δ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1/2) (hd : 0 < δ) :
    ∃ (k : ℕ) (c : ℝ), 4 ≤ k ∧ (k : ℝ) * min δ μ ≤ 5*μ ∧
      0 < c ∧ μ = (2 * (k : ℝ)+1)*c ∧ 2*c ≤ min δ (1/4) := by
  obtain ⟨n, hn, hn'⟩ := strictFloor (div_pos hμ hd)
  let k := n + 4
  have hk : 4 ≤ k := Nat.le_add_left 4 n
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (k : ℝ) = n + (4 : ℝ) := by simp [k]
  have hr : 0 < 2 * (k : ℝ) + 1 := by linarith only [hk']
  let c := μ / (2 * (k : ℝ) + 1)
  have hc : 0 < c := div_pos hμ hr
  have he : μ = (2 * (k : ℝ) + 1) * c := (mul_div_cancel₀ μ hr.ne').symm
  refine ⟨k, c, hk, ?_, hc, he, le_min ?_ ?_⟩
  · rw [hkn]
    linarith only [(lt_div_iff₀ hd).mp hn, min_le_right δ μ,
      mul_le_mul_of_nonneg_left (min_le_left δ μ) (Nat.cast_nonneg n)]
  · apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by linarith only [hk'])
    rw [hkn] at he ⊢
    linarith only [he, hc, (div_le_iff₀ hd).mp hn', hd]
  · linarith only [he, hμ1, hc, mul_le_mul_of_nonneg_right hk' hc.le]

private theorem choosePairs {k : ℕ} {c γ : ℝ} (hc : 0 < c) (hγ : γ ≤ 1/4)
    (hquota : (2 * (k : ℝ)+1)*c ≤ 1/2) :
    ∃ m : ℕ, 3*k ≤ 2*m ∧ 0 < 1-γ-2*(m : ℝ)*c ∧ 1-γ-2*(m : ℝ)*c ≤ 2*c := by
  have h2 : 0 < 2*c := by linarith only [hc]
  obtain ⟨m, hm, hm'⟩ := strictFloor (div_pos (show 0 < 1-γ by linarith only [hγ]) h2)
  have hlt := (lt_div_iff₀ h2).mp hm
  have hle := (div_le_iff₀ h2).mp hm'
  refine ⟨m, ?_, by linarith only [hlt], by linarith only [hle]⟩
  by_contra! h
  have hn : 2 * (m : ℝ) + 1 ≤ 3 * (k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt h
  linarith only [mul_le_mul_of_nonneg_right hn hc.le, hc, hquota, hγ, hle]

theorem electorate (μ δ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1/2) (hd : 0 < δ) :
    ∃ (k m : ℕ) (c : ℝ) (w : Voters m → ℝ),
      4 ≤ k ∧ 3*k ≤ 2*m ∧ (k : ℝ) * min δ μ ≤ 5*μ ∧ 0 < c ∧
      (2 * (m : ℝ)) * c ≤ 1 ∧ μ = (2 * (k : ℝ)+1)*c ∧
      (∀ i, 0 < w i) ∧ W w univ = 1 ∧ (∀ i, w i ≤ min δ (1/4)) ∧
      (∃ i, w i = min δ (1/4)) ∧
      (∀ a : Fin m, w (.inr (true,a)) = c*(1+1/(1024*(k : ℝ)))) ∧
      (∀ a : Fin m, w (.inr (false,a)) = c*(1-1/(1024*(k : ℝ)))) := by
  let γ := min δ (1/4)
  have hγ : 0 < γ := lt_min hd (by norm_num)
  obtain ⟨k, c, hk, hsize, hc, he, hcap⟩ := chooseScale hμ hμ1 hd
  obtain ⟨m, hm, hf, hf'⟩ := choosePairs (k := k) hc (show γ ≤ 1/4 from min_le_right _ _)
    (he ▸ hμ1)
  let ε := 1 / (1024 * (k : ℝ))
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 < 1024 * (k : ℝ) := by linarith only [hk']
  have hε : 0 < ε := div_pos one_pos hden
  have hε' : ε < 1 := (div_lt_one hden).mpr (by linarith only [hk'])
  let w : Voters m → ℝ := Sum.elim
    (fun i => if i = 0 then γ else 1-γ-2*(m : ℝ)*c)
    (fun p => if p.1 then c*(1+ε) else c*(1-ε))
  have bounds (i : Voters m) : 0 < w i ∧ w i ≤ γ := by
    rcases i with i | ⟨b, a⟩
    · simp only [w, Sum.elim_inl]
      split
      · exact ⟨hγ, le_rfl⟩
      · exact ⟨hf, hf'.trans hcap⟩
    · have hce := mul_lt_mul_of_pos_left hε' hc
      have hce0 := mul_pos hc hε
      cases b <;> simp only [w, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true] <;>
        constructor <;> linarith only [hc, hce, hce0, hcap]
  refine ⟨k, m, c, w, hk, hm, hsize, hc, by linarith only [hf, hγ], he,
    fun i => (bounds i).1, ?_, fun i => (bounds i).2, ⟨.inl 0, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [W, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [w]
  ring


end SSI

#print axioms SSI.electorate
