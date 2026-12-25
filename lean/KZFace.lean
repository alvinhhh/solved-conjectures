import KZBlocks
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CyclicGrowth
open Set

/-- Finite cyclic minimal functions with distinguished element 1. -/
def poly (q : ℕ) : Set (ZMod q → ℝ) :=
  {f | (∀ i, f i ∈ Icc (0 : ℝ) 1) ∧ f 0 = 0 ∧
    (∀ i, f i + f (1-i) = 1) ∧
    ∀ i j k, i+j+k = 1 → 1 ≤ f i + f j + f k}

variable {q : ℕ} {f g : ZMod q → ℝ}

theorem subadditive_iff (hs : ∀ i, f i + f (1-i) = 1) :
    (∀ i j k, i+j+k = 1 → 1 ≤ f i + f j + f k) ↔
    (∀ i j, f (i+j) ≤ f i + f j) := by
  constructor
  · intro h i j
    linarith only [h i j (1-(i+j)) (by abel), hs (i+j)]
  · intro h i j k hsum
    have hk : k = 1 - (i+j) := by rw [← hsum]; abel
    rw [hk]
    linarith only [h i j, hs (i+j)]

def Retains (f g : ZMod q → ℝ) : Prop :=
  ∀ i j k, i+j+k = 1 → f i + f j + f k = 1 → g i + g j + g k = 1

private def face (f : ZMod q → ℝ) : Set (ZMod q → ℝ) :=
  {g ∈ poly q | Retains f g}

private theorem face_compact (f : ZMod q → ℝ) : IsCompact (face f) := by
  have hb : IsCompact {g : ZMod q → ℝ | ∀ i, g i ∈ Icc 0 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hp : IsCompact (poly q) := by
    unfold poly
    rw [ofPred_and]
    apply hb.inter_right
    simp only [ofPred_and, ofPred_forall]
    refine (isClosed_eq (continuous_apply _) continuous_const).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  unfold face Retains
  rw [ofPred_and]
  apply hp.inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

private theorem extreme_face (f : ZMod q → ℝ) : IsExtreme ℝ (poly q) (face f) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨hx, ?_⟩
  intro i j k hs he
  have h1 := hz.2 i j k hs he
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (hy.2.2.2 i j k hs) hb.le
  refine le_antisymm (le_of_mul_le_mul_left ?_ ha) (hx.2.2.2 i j k hs)
  linarith only [h1,h2,hab]

/-- Maximize the first change in step on the face through a given trial point. -/
theorem vertex_gap (hf : f ∈ poly q) (p : ℕ → ℕ → ZMod q)
    (h : 0 < gap (fun i j => f (p i j)) 0) :
    ∃ g ∈ (poly q).extremePoints ℝ, Retains f g ∧ 0 < gap (fun i j => g (p i j)) 0 := by
  let v : ZMod q → StrongDual ℝ (ZMod q → ℝ) := fun x => ContinuousLinearMap.proj x
  let l := v (p 1 1) - v (p 1 0) - (v (p 0 1) - v (p 0 0))
  have mem : f ∈ face f := ⟨hf,fun _ _ _ _ h0 => h0⟩
  have hc := face_compact f
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨f,mem⟩ l.continuous.continuousOn
  have hE : IsExposed ℝ (face f) {x ∈ face f | ∀ y ∈ face f, l y ≤ l x} :=
    fun _ => ⟨l,rfl⟩
  obtain ⟨g,hg⟩ := (hE.isCompact hc).extremePoints_nonempty ⟨x,hx,fun _ hy => hm hy⟩
  refine ⟨g,((extreme_face f).trans hE.isExtreme).extremePoints_subset_extremePoints hg,
    hg.1.1.2, ?_⟩
  exact lt_of_lt_of_le (show 0 < l f from h) (hg.1.2 f mem)

end CyclicGrowth

#print axioms CyclicGrowth.poly
#print axioms CyclicGrowth.subadditive_iff
#print axioms CyclicGrowth.Retains
#print axioms CyclicGrowth.vertex_gap
