import DisjointBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-! Preimages and sections of a homomorphism with constant finite fiber size. -/
namespace DisjointFactors
open Finset
universe u
variable {G Q : Type u} [Group G] [Group Q]

theorem lift_set {f : G →* Q} {p : ℕ} (hf : Fibers f p) (s : Finset Q) :
    ∃ t : Finset G, t.card = p * s.card ∧ ∀ x, x ∈ t ↔ f x ∈ s := by
  classical
  let F (y : Q) := Classical.choose (hf y)
  have hc (y : Q) : (F y).card = p := (Classical.choose_spec (hf y)).1
  have hm (y : Q) (x : G) : x ∈ F y ↔ f x = y := (Classical.choose_spec (hf y)).2 x
  have hd : (s : Set Q).PairwiseDisjoint F := by
    intro y _ z _ hne
    refine disjoint_left.mpr fun x hxy hxz => hne ?_
    exact ((hm y x).mp hxy).symm.trans ((hm z x).mp hxz)
  refine ⟨s.biUnion F, ?_, ?_⟩
  · rw [card_biUnion hd]
    simp only [hc, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  · intro x
    simp [mem_biUnion, hm]

theorem card_fibers [Fintype G] [Fintype Q] {f : G →* Q} {p : ℕ} (hf : Fibers f p) :
    Fintype.card G = p * Fintype.card Q := by
  obtain ⟨t, hc, hm⟩ := lift_set hf univ
  have ht : t = univ := by
    ext x
    rw [hm]
    simp
  rw [ht, card_univ, card_univ] at hc
  exact hc

theorem section_exists {f : G →* Q} {p : ℕ} (hp : 0 < p) (hf : Fibers f p) :
    ∃ s : Q → G, Function.RightInverse s f := by
  have onto : ∀ y : Q, ∃ x : G, f x = y := by
    intro y
    obtain ⟨t, ht, hm⟩ := hf y
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < t.card by rw [ht]; exact hp)
    exact ⟨x, (hm x).mp hx⟩
  exact ⟨fun y => Classical.choose (onto y), fun y => Classical.choose_spec (onto y)⟩

end DisjointFactors
