import BoardCount
import BoardWitness
import BoardRec
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Function.Basic

namespace Blackboard

/-- A finite-state machine could replace a short left branch by an
arbitrarily long branch with the same set of possible states. -/
theorem not_recognizable (m : Mode) (k : ℕ) (hk : 0 < k) :
    ¬ Recognizable (Accept m k exampleSystem) := by
  classical
  rintro ⟨Q, fin, M, h⟩
  let profile (i : ℕ) := possible M (chain true ((i+1+1)*k-2))
  let rep := Function.invFun profile
  let B := Finset.univ.sup rep
  let y := (B+1)*k+1
  let x := rep (profile y)
  have xb : x ≤ B := Finset.le_sup (f := rep) (Finset.mem_univ (profile y))
  have xy : profile x = profile y := Function.invFun_eq (f := profile) ⟨y,rfl⟩
  have ha := (h _).mp (diagonal m k (x+1) hk (Nat.succ_pos _))
  rw [input,possible] at ha
  obtain ⟨q,⟨a,ha,b,hb,hf⟩,hq⟩ := ha
  have hnew : Accept m k exampleSystem
      (.fork (chain true ((y+1+1)*k-2)) (chain false ((x+1)*k-1))) := by
    apply (h _).mpr
    rw [possible]
    exact ⟨q,⟨a,(show a ∈ profile y from xy ▸ (show a ∈ profile x from ha)),b,hb,hf⟩,hq⟩
  have bound := necessary hnew
  have hp : 0 < (x+1)*k := Nat.mul_pos (Nat.succ_pos x) hk
  have hy : 2 ≤ (y+1+1)*k := by
    have := Nat.mul_le_mul_left (y+1+1) hk
    omega
  have hlt : (x+1)*k+1 < y+1+1 := by
    have : (x+1)*k ≤ (B+1)*k := Nat.mul_le_mul_right k (Nat.succ_le_succ xb)
    dsimp [y]
    omega
  have big := Nat.mul_lt_mul_of_pos_right hlt hk
  rw [show (x+1)*k-1+2 = (x+1)*k+1 by omega, Nat.mul_comm k] at bound
  omega

def TwoComponents (m : Mode) (k : ℕ) (L : Tree → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (D : System Q), ∀ t, L t ↔ Accept m k D t

/-- Strict inclusion for every positive at-most bound and for exact one. -/
theorem strict_inclusion (m : Mode) (k : ℕ) (hs : allowed m k 1) :
    (∀ L, Recognizable L → TwoComponents m k L) ∧
    (∃ L, TwoComponents m k L ∧ ¬ Recognizable L) := by
  constructor
  · rintro L ⟨Q, fin, M, h⟩
    exact ⟨Q,fin,duplicate M,fun t => (h t).trans (regular_iff M m k hs t).symm⟩
  · exact ⟨_,⟨Unit,inferInstance,exampleSystem,fun _ => Iff.rfl⟩,
      not_recognizable m k hs.2.1⟩

/-- Counterexample to Conjecture 1 for every positive block size. -/
theorem conjecture_one (k : ℕ) (hk : 0 < k) :
    ∃ L, TwoComponents .exactK k L ∧ ¬ Recognizable L :=
  ⟨_,⟨Unit,inferInstance,exampleSystem,fun _ => Iff.rfl⟩,not_recognizable .exactK k hk⟩

end Blackboard

#print axioms Blackboard.not_recognizable
#print axioms Blackboard.TwoComponents
#print axioms Blackboard.strict_inclusion
#print axioms Blackboard.conjecture_one
