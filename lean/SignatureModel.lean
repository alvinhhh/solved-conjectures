import SignatureCounts
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

namespace LifeSignature

abbrev Idx := Fin 6
abbrev Life := Idx → ℝ
abbrev Mask := Idx → Bool

def pack (m : Mask) : State := (m 0, m 1, m 2, m 3, m 4, m 5)

def size (m : Mask) : ℕ := (Finset.univ.filter (fun i => m i = true)).card

noncomputable section

/-- Number of earlier failures, zero for the first failure. -/
def rankOf (x : Life) (i : Idx) : ℕ := (Finset.univ.filter (fun j => x j < x i)).card

/-- A component is operational after the first k failures if its rank is at least k. -/
def remaining (x : Life) (k : ℕ) : Mask := fun i => decide (k ≤ rankOf x i)

def event (k : ℕ) (m : Mask) : Set Life := {x | remaining x k = m}

def live (w : System) (k : ℕ) : Set Life := {x | w (pack (remaining x k)) = true}

def fails (w : System) (i : ℕ) : Set Life := live w (i-1) \ live w i

end
end LifeSignature
