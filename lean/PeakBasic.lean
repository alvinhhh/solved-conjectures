import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! Weak infinity distance and the connectivity threshold of a factorization fiber. -/
namespace PeakChain
open Finset
variable {ι : Type*} [Fintype ι]

def mass (a z : ι → ℕ) := ∑ i, a i * z i

def total (a : ι → ℕ) := ∑ i, a i

def peak (v : ι → ℕ) := univ.sup v

def weak (u v : ι → ℕ) : ℕ :=
  let b := peak (fun i => min (u i) (v i))
  max (peak u - b) (peak v - b)

def Link (h : ℕ) (u v : ι → ℕ) : Prop :=
  ∃ i, ∀ j, u j ≤ u i + h ∧ u j ≤ v i + h ∧ v j ≤ u i + h ∧ v j ≤ v i + h

theorem coord (v : ι → ℕ) (i : ι) : v i ≤ peak v :=
  le_sup (f := v) (mem_univ i)

theorem at_peak [Nonempty ι] (v : ι → ℕ) : ∃ i, ∀ j, v j ≤ v i := by
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup (s := univ) univ_nonempty v
  exact ⟨i,fun j => (coord v j).trans (le_of_eq e)⟩

theorem link_iff [Nonempty ι] {h : ℕ} {u v : ι → ℕ} :
    Link h u v ↔ weak u v ≤ h := by
  let f := fun i => min (u i) (v i)
  change Link h u v ↔ max (peak u - peak f) (peak v - peak f) ≤ h
  constructor
  · rintro ⟨i,hi⟩
    have h₀ := coord f i
    have he : f i = min (u i) (v i) := rfl
    have a : peak u ≤ peak f + h := Finset.sup_le_iff.mpr fun j _ => by have := hi j; omega
    have b : peak v ≤ peak f + h := Finset.sup_le_iff.mpr fun j _ => by have := hi j; omega
    omega
  · intro t
    obtain ⟨i,hi⟩ := at_peak f
    have c : peak f ≤ min (u i) (v i) := Finset.sup_le_iff.mpr fun j _ => hi j
    refine ⟨i,fun j => ?_⟩
    have := coord u j
    have := coord v j
    omega

/-- The coloring is constant across every edge of the fiber at threshold h. -/
def ConstantEdges (a : ι → ℕ) (n h : ℕ) (C : (ι → ℕ) → Prop) : Prop :=
  ∀ u v, mass a u = n → mass a v = n → weak u v ≤ h → (C u ↔ C v)

/-- Graph connectivity as constancy of every coloring constant on edges. -/
def Connected (a : ι → ℕ) (n h : ℕ) : Prop :=
  ∀ C, ConstantEdges a n h C → ∀ u v, mass a u = n → mass a v = n → (C u ↔ C v)

theorem term (a v : ι → ℕ) (i : ι) : a i * v i ≤ mass a v :=
  single_le_sum (f := fun j => a j * v j) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem bounded {a : ι → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    ∃ h, Connected a n h := by
  have small : ∀ v, mass a v = n → peak v ≤ n := by
    intro v hv
    refine Finset.sup_le_iff.mpr fun i _ => ?_
    exact (Nat.le_mul_of_pos_left _ (ha i)).trans ((term a v i).trans_eq hv)
  exact ⟨n,fun _ he u v hu hv => he _ _ hu hv (by
    have := small u hu
    have := small v hv
    dsimp only [weak]
    omega)⟩

noncomputable def degree (a : ι → ℕ) (ha : ∀ i, 0 < a i) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (bounded ha n)

theorem threshold {a : ι → ℕ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    Connected a n (degree a ha n) ∧ ∀ h, Connected a n h → degree a ha n ≤ h := by
  classical
  exact ⟨Nat.find_spec (bounded ha n),fun _ => Nat.find_min' (bounded ha n)⟩

end PeakChain
