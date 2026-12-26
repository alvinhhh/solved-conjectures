import CovarianceGapAnswer
import CovarianceGapSharp
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The actual suprema over arbitrary finite ground sets, and an attaining
two-coordinate example with a monotone submodular objective. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
namespace PositiveGap
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Feasible (p : ι → ℝ) (w : Finset ι → ℝ) : Prop :=
  Valid w ∧ ∀ i, mass w {i} = p i

def NonnegativePairs (p : ι → ℝ) (w : Finset ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → p i * p j ≤ mass w {i,j}

def scores (p : ι → ℝ) (f : Finset ι → ℝ) (C : (Finset ι → ℝ) → Prop) : Set ℝ :=
  {r | ∃ w, Feasible p w ∧ C w ∧ value w f = r}

def optimum (p : ι → ℝ) (f : Finset ι → ℝ) (C : (Finset ι → ℝ) → Prop) : ℝ :=
  sSup (scores p f C)

theorem has_input (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ w, Feasible p w := by
  obtain ⟨w,hw,ht,hm,_⟩ := nested p hp ∅ 0 ⟨le_rfl, zero_le_one⟩
    (fun i _ => (hp i).1)
  refine ⟨w,⟨hw, ht⟩,fun i => ?_⟩
  rw [mass_single, hm]

omit [DecidableEq ι] in
theorem value_at_most {w : Finset ι → ℝ} (hw : Valid w)
    {f : Finset ι → ℝ} (hf : Monotone f) : value w f ≤ f univ := by
  calc
    _ ≤ ∑ S, w S * f univ := sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (hf (subset_univ S)) (hw.1 S)
    _ = _ := by rw [← sum_mul, hw.2, one_mul]

theorem scores_bdd (p : ι → ℝ) {f : Finset ι → ℝ} (hf : Monotone f)
    (C : (Finset ι → ℝ) → Prop) : BddAbove (scores p f C) := by
  refine ⟨f univ, ?_⟩
  rintro _ ⟨w,hw,_,rfl⟩
  exact value_at_most hw.1 hf

theorem optimum_gap (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (f : Finset ι → ℝ) (hf : Monotone f) (hn : ∀ S, 0 ≤ f S) :
    3 * optimum p f (fun _ => True) ≤ 4 * optimum p f Positive ∧
    optimum p f Positive ≤ optimum p f (NonnegativePairs p) := by
  obtain ⟨w,hw⟩ := has_input p hp
  have he : (scores p f (fun _ => True)).Nonempty := ⟨_,w,hw,trivial,rfl⟩
  constructor
  · have hh : optimum p f (fun _ => True) ≤ (4 * optimum p f Positive) / 3 := by
      refine csSup_le he ?_
      rintro _ ⟨s,hs,_,rfl⟩
      obtain ⟨u,hu,hm,_,_,hc,hv⟩ := four_thirds s hs.1 p hs.2
      have hx : value u f ≤ optimum p f Positive :=
        le_csSup (scores_bdd p hf Positive) ⟨u, ⟨hu,hm⟩, hc, rfl⟩
      linarith only [hx, hv f hf hn]
    linarith only [hh]
  · obtain ⟨u,hu,hm,_,_,hc,_⟩ := four_thirds w hw.1 p hw.2
    refine csSup_le (show (scores p f Positive).Nonempty from
      ⟨_,u,⟨hu,hm⟩,hc,rfl⟩) ?_
    rintro _ ⟨s,hs,hpos,rfl⟩
    refine le_csSup (scores_bdd p hf (NonnegativePairs p)) ⟨s,hs,?_,rfl⟩
    intro i j _
    simpa only [hs.2, ← Finset.insert_eq] using hpos {i} {j}

theorem optimum_four_thirds (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (f : Finset ι → ℝ) (hf : Monotone f) (hn : ∀ S, 0 ≤ f S) :
    3 * optimum p f (fun _ => True) ≤ 4 * optimum p f (NonnegativePairs p) := by
  obtain ⟨h₁,h₂⟩ := optimum_gap p hp f hf hn
  linarith only [h₁,h₂]

open Sharp

private theorem bool_single (w : Finset Bool → ℝ) (i : Bool) :
    mass w {i} = marginal w i := by
  rw [mass_single, marginal, expectation]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : i ∈ S <;> simp [h]

private theorem bool_pair (w : Finset Bool → ℝ) :
    mass w {false,true} = pairProb w := by
  unfold mass
  rw [sum_eq_single ({false,true} : Finset Bool)]
  · simp [pairProb]
  · intro S _ hne
    refine ite_eq_right fun h => hne (le_antisymm ?_ h)
    intro i _
    cases i <;> simp
  · simp

/-- Equality for the indicator of a nonempty set on two fair coordinates.
The best values are identical for the two correlation restrictions. -/
theorem sharp_optima :
    let p : Bool → ℝ := fun _ => 1 / 2
    optimum p indicator (fun _ => True) = 1 ∧
    optimum p indicator (NonnegativePairs p) = 3 / 4 ∧
    optimum p indicator Positive = 3 / 4 := by
  let p : Bool → ℝ := fun _ => 1 / 2
  have hp (i : Bool) : 0 ≤ p i ∧ p i ≤ 1 := by norm_num [p]
  have hs : Feasible p singletonLaw := by
    refine ⟨singleton_isLaw, fun i => ?_⟩
    rw [bool_single, singleton_marginal]
  have hv : value singletonLaw indicator = 1 := singleton_expectation
  have he : (scores p indicator (fun _ => True)).Nonempty :=
    ⟨_,singletonLaw,hs,trivial,rfl⟩
  have h1 : optimum p indicator (fun _ => True) = 1 := by
    apply le_antisymm
    · refine csSup_le he ?_
      rintro _ ⟨w,hw,_,rfl⟩
      refine (value_at_most hw.1 indicator_increasing).trans ?_
      simp [indicator]
    · exact le_csSup (scores_bdd p indicator_increasing (fun _ => True))
        ⟨singletonLaw,hs,trivial,hv⟩
  obtain ⟨hlo,hmid⟩ := optimum_gap p hp indicator indicator_increasing indicator_nonneg
  have hhi : optimum p indicator (NonnegativePairs p) ≤ 3 / 4 := by
    obtain ⟨u,hu,hm,hpair,_⟩ := four_thirds singletonLaw hs.1 p hs.2
    refine csSup_le (show (scores p indicator (NonnegativePairs p)).Nonempty from
      ⟨_,u,⟨hu,hm⟩,fun i j _ => hpair i j,rfl⟩) ?_
    rintro _ ⟨w,hw,hc,rfl⟩
    refine expectation_le w (fun i => ?_) ?_
    · rw [← bool_single, hw.2]
    · have h := hc false true (by decide)
      rw [bool_pair] at h
      norm_num [p] at h
      exact h
  change optimum p indicator (fun _ => True) = 1 ∧
    optimum p indicator (NonnegativePairs p) = 3 / 4 ∧
    optimum p indicator Positive = 3 / 4
  exact ⟨h1, by linarith only [h1,hlo,hmid,hhi], by linarith only [h1,hlo,hmid,hhi]⟩

#print axioms Feasible
#print axioms NonnegativePairs
#print axioms scores
#print axioms optimum
#print axioms has_input
#print axioms value_at_most
#print axioms scores_bdd
#print axioms optimum_gap
#print axioms optimum_four_thirds
#print axioms sharp_optima

end PositiveGap
