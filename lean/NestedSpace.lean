import Mathlib.Data.Finset.Lattice.Fold

import NestedStage
import Mathlib.Data.Fintype.Fin

/-! Repeated improvement halves the family in each block, giving a finite target at arbitrary depth. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


theorem shrink_blocks {S : ℕ → Type} (size : ∀ {t}, S t → ℕ) (a : S 0)
    (p m : ℕ) (pp : 0 < p) (init : size a < 2^m)
    (step : ∀ t, t < 2*p*m → ∀ s : S t, ∃ z : S (t+1), size s + p*size z ≤ p*size s) :
    ∃ z : S (2*p*m), size z = 0 := by
  have block (t : ℕ) (s : S t) (n : ℕ) (le : t+n ≤ 2*p*m) :
      ∃ z : S (t+n), size z ≤ size s ∧ n*size z + p*size z ≤ p*size s := by
    induction n with
    | zero => exact ⟨s,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨y,_,hy⟩ := ih (by omega)
      obtain ⟨z,hz⟩ := step (t+n) (by omega) y
      have yz := Nat.le_of_mul_le_mul_left (show p*size z ≤ p*size y by omega) pp
      have start : p*size z ≤ p*size s := by omega
      exact ⟨z,Nat.le_of_mul_le_mul_left start pp,by
        have := Nat.mul_le_mul_left n yz
        rw [Nat.succ_mul]
        omega⟩
  have run (i : ℕ) (bound : i ≤ m) : ∃ z : S (2*p*i), 2^i*size z ≤ size a := by
    induction i with
    | zero => rw [Nat.mul_zero]; exact ⟨a,by simp⟩
    | succ i ih =>
      obtain ⟨y,hy⟩ := ih (by omega)
      have le := Nat.mul_le_mul_left (2*p) bound
      rw [Nat.mul_succ] at le ⊢
      obtain ⟨z,_,hz⟩ := block _ y (2*p) le
      have h : 2 * size z ≤ size y := by
        apply Nat.le_of_mul_le_mul_left _ pp
        rw [← mul_assoc,mul_comm p 2]
        omega
      refine ⟨z,?_⟩
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ h).trans hy
  obtain ⟨z,hz⟩ := run m le_rfl
  exact ⟨z,by
    by_contra pos
    have := Nat.mul_le_mul_left (2^m) (by omega : 1 ≤ size z)
    rw [mul_one] at this
    omega⟩

theorem Tree.basic {d : Metric X} {A : Finset X} (t : Tree d R j A) :
    A.Nonempty ∧ A.card % 2 = 0 := by
  cases j <;> rw [Tree,CopyTree] at t <;> exact ⟨t.1,t.2.1⟩

theorem start_space [Fintype X] (R : ℕ) (hc : Fintype.card X = 2) :
    ∃ d : Metric X, Tree d R 0 univ := by
  let d := discrete X 1 (by decide)
  have h : (univ : Finset X).card = 2 := card_univ.trans hc
  obtain ⟨x,y,n,eq⟩ := card_eq_two.mp h
  refine ⟨d,?_⟩
  rw [Tree,CopyTree]
  exact ⟨card_pos.mp (by omega),by omega,d.unique R,x,y,eq,n,by simp [d,discrete,n]⟩

theorem expand_space [Fintype I] [Fintype X] (e : Metric I) (hc : Fintype.card I = q)
    (pos : 0 < q) (eb : ∀ i j, e.d i j ≤ D) (tree : Tree e R j univ) (mx : Fintype.card X = amount q D R) :
    ∃ d : Metric X, Tree d R (j+1) univ := by
  have room : q < Fintype.card X := by
    have dd : 0 < degree q := by unfold degree; omega
    have h := Nat.mul_le_mul_left (8*q) (show 0 < degree q ^ span D R by positivity)
    rw [mx,amount]
    omega
  obtain ⟨s,init⟩ := Stage.start R j q D (pos.trans room)
  obtain ⟨z,empty⟩ := shrink_blocks (S := Stage X R j q D) (fun a => a.left.card)
    s (4^q) (Fintype.card X) (by positivity) init
    (fun _ h a => Stage.advance e hc pos eb tree mx a h)
  refine ⟨z.metric,?_⟩
  rw [Tree,CopyTree]
  have even : (univ : Finset X).card % 2 = 0 := by
    rw [card_univ,mx,amount,show 8*q*degree q^span D R = 2*(4*q*degree q^span D R) by ring]
    simp
  refine ⟨card_pos.mp (by rw [card_univ]; exact pos.trans room),even,z.metric.unique R,?_⟩
  intro U sub half
  rw [card_univ] at half
  obtain ⟨B,inside,k,_,cnt⟩ := z.done U half (by rw [card_eq_zero.mp empty]; simp)
  refine ⟨B,⟨trivial,⟨inside.trans sub,?_⟩,card_pos.mp (by omega),?_⟩,inside,k⟩
  · intro full
    have h := card_le_card full
    rw [card_univ] at h
    omega
  · cases j <;> rw [Tree,CopyTree] at k <;> exact k.2.1

theorem targets (R j : ℕ) : ∃ n : ℕ, ∃ d : Metric (Fin n), Tree d R j univ := by
  induction j with
  | zero => exact ⟨2,start_space R (Fintype.card_fin _)⟩
  | succ j ih =>
    obtain ⟨q,e,tree⟩ := ih
    have ne := tree.basic.1
    have pos : 0 < q := by simpa using card_pos.mpr ne
    let D := univ.sup (fun i => univ.sup (e.d i))
    have b (i j) : e.d i j ≤ D :=
      (le_sup (f := e.d i) (mem_univ j)).trans
        (le_sup (f := fun i => univ.sup (e.d i)) (mem_univ i))
    exact ⟨_,expand_space e (Fintype.card_fin _) pos b tree (Fintype.card_fin _)⟩

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.shrink_blocks
#print axioms ReplacementPF.Nested.Tree.basic
#print axioms ReplacementPF.Nested.start_space
#print axioms ReplacementPF.Nested.expand_space
#print axioms ReplacementPF.Nested.targets
