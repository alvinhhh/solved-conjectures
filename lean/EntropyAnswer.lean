import EntropyMatrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Symmetric averaging gives the convex-function form of majorization,
including the normalized entropy vector as a special case. -/
set_option autoImplicit false
noncomputable section
namespace EntropyVector
open Set
variable {ι : Type*} [Fintype ι]

theorem majorization (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (f : ℝ → ℝ)
    (hf : ConcaveOn ℝ (Icc 0 1) f)
    (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1)
    (hc : 0 < ∑ i, f (p i))
    (g : ℝ → ℝ) (hg : ConvexOn ℝ (Icc 0 1) g) :
    ∑ i, g (f (p i) / ∑ j, f (p j)) ≤ ∑ i, g (p i) := by
  obtain ⟨D, hn, hsym, hrow, hm⟩ := averaging p hp hs f hf h0 h1 hc
  have hcol (j : ι) : ∑ i, D i j = 1 := by
    rw [← hrow j]
    exact Finset.sum_congr rfl (fun i _ => hsym i j)
  have hi (j : ι) : p j ∈ Icc (0:ℝ) 1 := by
    refine ⟨hp j, ?_⟩
    exact (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)).trans_eq hs
  calc
    _ ≤ ∑ i, ∑ j, D i j * g (p j) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [← hm i]
      simpa only [smul_eq_mul] using
        hg.map_sum_le (t:=Finset.univ) (w:=D i) (p:=p)
          (fun j _ => hn i j) (hrow i) (fun j _ => hi j)
    _ = ∑ i, g (p i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hcol j, one_mul]

theorem normalized_entropy (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hh : 0 < ∑ i, -(p i * Real.log (p i)))
    (g : ℝ → ℝ) (hg : ConvexOn ℝ (Icc 0 1) g) :
    ∑ i, g (-(p i * Real.log (p i)) / ∑ j, -(p j * Real.log (p j))) ≤
      ∑ i, g (p i) := by
  have hf : ConcaveOn ℝ (Icc (0:ℝ) 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc _ _)
  rw [Real.negMulLog_eq_neg] at hf
  exact majorization p hp hs _ hf (by simp) (by simp) hh g hg

#print axioms majorization
#print axioms normalized_entropy
end EntropyVector
