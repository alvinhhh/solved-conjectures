import IVDefs
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.BooleanAlgebra

noncomputable section
namespace AERound
open SSI Inverse Finset

variable {α : Type} [DecidableEq α] [Fintype α]

def slice (K : Finset α) (v : Game α) (A : Finset α) (t : ℝ) : ℝ :=
  curve Kᶜ (fun B => v (A ∪ B)) t

def majority (K : Finset α) (v : Game α) (A : Finset α) : ℝ :=
  if 1 / 2 < slice K v A (1 / 2) then 1 else 0

def rounded (K : Finset α) (v : Game α) : Game α :=
  fun S => majority K v (S ∩ K)

def tail (K : Finset α) (v : Game α) : ℝ := ∑ i ∈ Kᶜ, phi v i

def factor (k : ℕ) : ℝ := 2 + 2 * (2:ℝ)^k

end AERound

#print axioms AERound.slice
#print axioms AERound.majority
#print axioms AERound.rounded
#print axioms AERound.tail
#print axioms AERound.factor
