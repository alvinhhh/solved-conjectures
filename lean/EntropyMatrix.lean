import EntropyKernel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

noncomputable section

namespace EntropyVector

open Set

variable {ι : Type*} [Fintype ι]

theorem averaging (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (f : ℝ → ℝ)
    (hf : ConcaveOn ℝ (Set.Icc 0 1) f)
    (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1)
    (hc : 0 < ∑ i, f (p i)) :
    ∃ D : ι → ι → ℝ,
      (∀ i j, 0 ≤ D i j) ∧
      (∀ i j, D i j = D j i) ∧
      (∀ i, ∑ j, D i j = 1) ∧
      (∀ i, ∑ j, D i j * p j = f (p i) / ∑ j, f (p j)) := by
  classical
  let C : ℝ := ∑ j, f (p j)
  let W : ι → ι → ℝ := fun i j => kernel f (p i) (p j)
  let S : ι → ℝ := fun i => ∑ j, W i j
  have hC : 0 < C := hc
  have hCn : C ≠ 0 := ne_of_gt hC
  have hpI (i : ι) : p i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨hp i, ?_⟩
    calc
      p i ≤ ∑ j, p j :=
        Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
      _ = 1 := hs
  have hWnonneg (i j : ι) : 0 ≤ W i j :=
    kernel_nonneg hf h0 (hpI i) (hpI j)
  have hWsymm (i j : ι) : W i j = W j i := kernel_comm f (p i) (p j)
  have hWdiag (i : ι) : W i i = 0 := kernel_diag f (p i)
  have hSP (i : ι) : ∑ j ∈ Finset.univ.erase i, p j = 1 - p i := by
    have h := Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
    rw [hs] at h
    linarith only [h]
  have hSF (i : ι) : ∑ j ∈ Finset.univ.erase i, f (p j) = C - f (p i) := by
    have h := Finset.sum_erase_add Finset.univ (fun j => f (p j))
      (Finset.mem_univ i)
    change (∑ j ∈ Finset.univ.erase i, f (p j)) + f (p i) = C at h
    linarith only [h]
  have hSW (i : ι) : ∑ j ∈ Finset.univ.erase i, W i j = S i := by
    have h := Finset.sum_erase_add Finset.univ (W i) (Finset.mem_univ i)
    simpa only [hWdiag, add_zero] using h
  have hSbound (i : ι) : S i ≤ C := by
    by_cases hi : p i = 1
    · have hzero (j : ι) (hji : j ≠ i) : p j = 0 := by
        have hjmem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hjle : p j ≤ ∑ k ∈ Finset.univ.erase i, p k :=
          Finset.single_le_sum (fun k _ => hp k) hjmem
        rw [hSP i, hi, sub_self] at hjle
        exact le_antisymm hjle (hp j)
      change (∑ j, W i j) ≤ ∑ j, f (p j)
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simpa only [hWdiag, hi] using h1
      · have hjzero := hzero j (Ne.symm hij)
        simp [W, kernel, hi, hjzero]
    · have hlt : p i < 1 := lt_of_le_of_ne (hpI i).2 hi
      let r : ℝ := (f 1 - f (p i)) / (1 - p i)
      have hr : (1 - p i) * r = f 1 - f (p i) := by
        dsimp only [r]
        rw [mul_comm]
        exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hlt))
      have hsum : (∑ j ∈ Finset.univ.erase i, W i j) ≤
          (∑ j ∈ Finset.univ.erase i, f (p j)) -
            (∑ j ∈ Finset.univ.erase i, p j) * r := by
        calc
          (∑ j ∈ Finset.univ.erase i, W i j) ≤
              ∑ j ∈ Finset.univ.erase i, (f (p j) - p j * r) := by
            apply Finset.sum_le_sum
            intro j _
            exact kernel_bound hf h0 (hpI i) (hpI j) hlt
          _ = (∑ j ∈ Finset.univ.erase i, f (p j)) -
                (∑ j ∈ Finset.univ.erase i, p j) * r := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hSW i, hSF i, hSP i, hr] at hsum
      linarith only [hsum, h1]
  have hkernelSum (i : ι) :
      (∑ j, W i j * p j) - S i * p i = f (p i) - p i * C := by
    calc
      (∑ j, W i j * p j) - S i * p i =
          ∑ j, W i j * (p j - p i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S]
      _ = ∑ j, (p j * f (p i) - p i * f (p j)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact kernel_mul f (p i) (p j)
      _ = f (p i) - p i * C := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs]
        simp only [one_mul, C]
  let D : ι → ι → ℝ := fun i j =>
    W i j / C + if i = j then 1 - S i / C else 0
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hd : 0 ≤ 1 - S i / C :=
      sub_nonneg.mpr ((div_le_one hC).2 (hSbound i))
    exact add_nonneg (div_nonneg (hWnonneg i j) hC.le)
      (by split_ifs; exact hd; exact le_rfl)
  · intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [D, ite_eq_right hij, ite_eq_right (Ne.symm hij), hWsymm]
  · intro i
    change (∑ j, (W i j / C + if i = j then 1 - S i / C else 0)) = 1
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change S i / C + (1 - S i / C) = 1
    ring
  · intro i
    have hscale : (∑ j, W i j / C * p j) = (∑ j, W i j * p j) / C := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsplit : (∑ j, D i j * p j) =
        (∑ j, W i j * p j) / C + (1 - S i / C) * p i := by
      simp only [D, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hscale]
    change (∑ j, D i j * p j) = f (p i) / C
    rw [hsplit]
    calc
      (∑ j, W i j * p j) / C + (1 - S i / C) * p i =
          ((∑ j, W i j * p j) - S i * p i + p i * C) / C := by
        field_simp [hCn]
        ring
      _ = f (p i) / C := by
        rw [hkernelSum i]
        ring

#print axioms averaging

end EntropyVector

end
