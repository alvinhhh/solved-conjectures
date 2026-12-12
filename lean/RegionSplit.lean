import RegionDefs
import RegionKernel
import RegionFork
import RegionDelete

open SketchLimit
namespace SketchRegion

private theorem eq_of_bit_sum_zero {V : Type} [AddCommGroup V] [Module Bit V]
    {x c : V} (h : x + c = 0) : x = c := by
  have hc : c + c = 0 := by
    have h2 : (1 : Bit) + 1 = 0 := by decide
    simpa [add_smul] using congrArg (fun a : Bit => a • c) h2
  exact add_right_cancel (h.trans hc.symm)

variable {V : Type} [Fintype V] [AddCommGroup V] [Module Bit V] {n k : ℕ}

theorem one_split (A : Cube (k+1) →ₗ[Bit] V) (hv : Fintype.card V ≤ 2^k) :
    ∃ (B : Cube k →ₗ[Bit] V) (h : Cube k), ∀ p : ℝ, out p A = step p (B h) (out p B) := by
  obtain ⟨u, hu, hu0⟩ := one_dep A hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
  have hui : u i = 1 := (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ hi
  obtain ⟨B, c, cut, hstep, hcut, _⟩ := delete_col A i
  rw [hcut, hui, one_smul] at hu
  refine ⟨B, cut u, ?_⟩
  rw [eq_of_bit_sum_zero hu]
  exact hstep

theorem good_split (A : Cube (n+1) →ₗ[Bit] V) (hv : Fintype.card V ≤ 2^k) (hn : k < n) :
    ∃ (B : Cube n →ₗ[Bit] V) (c : V), Good k B c ∧ ∀ p : ℝ, out p A = step p c (out p B) := by
  obtain ⟨u, v, hu, hv', hu0, hv0, hd, hs⟩ := two_deps A hv hn
  obtain ⟨i, x, w, hx, hw, hxi, hwi, hb⟩ := choose_fork hu hv' hu0 hv0 hd hs
  obtain ⟨B, c, cut, hstep, hcut, hwt1, hwt0, hoff⟩ := delete_col A i
  rw [hcut, hxi, one_smul] at hx
  have he : B (cut x) = c := eq_of_bit_sum_zero hx
  refine ⟨B, c, ?_, hstep⟩
  rcases hb with h | h
  · rw [hwt1 x hxi] at h
    exact .inl ⟨cut x, he, by omega⟩
  · rw [hcut, hwi, zero_smul, add_zero] at hw
    rw [hoff x w hxi hwi, hwt0 w hwi] at h
    exact .inr ⟨cut x, cut w, he, hw, by unfold Fork; omega⟩

end SketchRegion
