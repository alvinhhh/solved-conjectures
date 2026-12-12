import RankCore
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
open Classical
namespace RankKernel.Schon
variable {F J : Type} [Field F] [Fintype F] [Fintype J]

abbrev Free (F J : Type) [Field F] := J × Fˣ → F
abbrev Block (F J : Type) [Field F] := (Free F J × (J → F)) × F
abbrev Index (F J : Type) [Field F] := ((J × Fˣ) ⊕ J) ⊕ Unit

def total (x : Free F J) : J → F := fun j => ∑ a : Fˣ, x (j, a)

def parity (x : Free F J) : F := ∑ k : J × Fˣ, (k.2 : F) * x k

def word (x : Free F J) (b : J → F) (c : F) : Block F J :=
  ((x, b + total x), parity x + c)

def ensemble (B : Set (J → F)) (f : (J → F) → F) : Set (Block F J) :=
  {w | ∃ (x : Free F J) (b : J → F), b ∈ B ∧ w = word x b (f b)}

def change (u : J × Fˣ → Equiv.Perm F) (v : J → Equiv.Perm F) (g : Equiv.Perm F)
    (w : Block F J) : Block F J :=
  ((fun i => u i (w.1.1 i), fun j => v j (w.1.2 j)), g w.2)

def flat (w : Block F J) : Index F J → F :=
  Sum.elim (Sum.elim w.1.1 w.1.2) (fun _ => w.2)

def construction (B : Set (J → F)) (f : (J → F) → F) : Set (Index F J → F) :=
  flat '' ensemble B f

end RankKernel.Schon
