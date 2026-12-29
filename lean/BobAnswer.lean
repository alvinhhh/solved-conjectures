import Mathlib.Data.Fintype.Card
import BobWinner
import BobPaint
import BobProject
import BobRule
import BobAliceStep
import BobStep

set_option autoImplicit false
set_option warningAsError true
namespace BobGame
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]

/-- The numerical cut-off applies before either turn, for an arbitrary
proper partial colouring. On Bob's turn even the previous part can be
chosen arbitrarily. -/
theorem threshold (π : V → I) (sur : Function.Surjective π)
    (x : V → Option C) (hx : Proper π x) (policy bob : Bool) (prev : Option I) :
    Win π policy (blanks x).card bob prev x ↔ Short gameScores π x bob := by
  refine palette_test gameScores π ?_ policy _ bob prev x hx rfl
  intro y hy
  have pf := paint_facts π y hy
  have pr := project π y sur
  have rf := rule_facts π y sur pf
  exact ⟨pf, pr, rf, alice_step gameScores π y pf pr rf, bob_step gameScores π y pf pr rf⟩

/-- Open problem 1. Alice starts on the uncoloured complete
multipartite graph with part map π and k available colours.
Bob can force a blocked vertex if and only if every resolution
of the ties in his prescribed strategy does so. -/
theorem b1_optimal (π : V → I) (sur : Function.Surjective π) (k : ℕ) :
    Win π false (Fintype.card V) false none (fun _ => (none : Option (Fin k))) ↔
    Win π true (Fintype.card V) false none (fun _ => (none : Option (Fin k))) := by
  let x := fun _ : V => (none : Option (Fin k))
  have hx : Proper π x := by simp [Proper, x]
  have full : (blanks x).card = Fintype.card V := by simp [blanks, x]
  rw [← full]
  exact (threshold π sur x hx false false none).trans (threshold π sur x hx true false none).symm

/-- Explicit initial cut-off in terms of the multiset of fibre sizes. -/
theorem initial_value (π : V → I) (sur : Function.Surjective π) (k : ℕ) (policy : Bool) :
    Win π policy (Fintype.card V) false none (fun _ => (none : Option (Fin k))) ↔
      k < Fintype.card I +
        gameScores.A (Finset.univ.val.map (fun i => (fibre π i).card)) 0 := by
  let x := fun _ : V => (none : Option (Fin k))
  have hx : Proper π x := by simp [Proper, x]
  simpa [Short, need, sizes, closedParts, poolSites, Opened, unused, blanks, x] using
    threshold π sur x hx policy false none

end BobGame
