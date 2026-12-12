import LineGame
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Encodable.Basic

/-! Sort the participants and projects by their injective natural
codes. Only the actual finite sets are enumerated. -/
namespace ThresholdMarket.Wire
open KuhnLine
open SplcMarket.Binary (instanceTape amounts verify)

def index (A : Type) [Fintype A] [Encodable A] : A ≃ Fin (Fintype.card A) :=
  letI := LinearOrder.lift' (Encodable.encode (α := A)) Encodable.encode_injective
  let into : A ≃ ↥(Finset.univ : Finset A) :=
    ⟨fun x => ⟨x,Finset.mem_univ x⟩,fun x => x.val,fun _ => rfl,fun _ => rfl⟩
  into.trans (Finset.univ.orderIsoOfFin (Finset.card_univ (α:=A))).toEquiv.symm

structure Reduction where
  market : Tape
  recover : Tape → Tape

variable {n : ℕ} (g : Game (Fin n))

def solution (y : Tape) : Prop :=
  ∃ x : Fin n → ℚ, (Codec.fraction.vec n).put x = y ∧ g.Solves (fun i => x i)

def correct (r : Reduction) : Prop :=
  (SplcMarket.Binary.parse r.market).isSome = true ∧
  (∃ y, verify r.market y = true) ∧
  ∀ y, verify r.market y = true → solution g (r.recover y)

def sparse : Reduction :=
  let u := index (Person (Game.Node (Fin n)) g.Arc × Unit)
  let v := index (Good (Game.Node (Fin n)) g.Arc × Unit)
  ⟨instanceTape (g.network.schedule Unit) u v (sparseError (Game.Node (Fin n)) g.Arc),
    fun y => (Codec.fraction.vec n).put (Game.clipReport (fun j => amounts v y (X j,())))⟩

theorem sparse_correct : correct g (sparse g) := by
  obtain ⟨a,b,c⟩ := g.sparse_binary (index _) (index _)
  exact ⟨a,b,fun y h => ⟨_,rfl,c y h⟩⟩

def fixed (e : ℚ) : Reduction :=
  let C := Fin (repetitions (Game.Node (Fin n)) g.Arc e)
  let u := index (Person (Game.Node (Fin n)) g.Arc × C)
  let v := index (Good (Game.Node (Fin n)) g.Arc × C)
  ⟨instanceTape (g.network.schedule C) u v e,
    fun y => (Codec.fraction.vec n).put (g.meanReport e (fun j k => amounts v y (X j,k)))⟩

theorem fixed_correct {e : ℚ} (he : 0 < e) : correct g (fixed g e) := by
  obtain ⟨a,b,c⟩ := g.fixed_binary he (index _) (index _)
  exact ⟨a,b,fun y h => ⟨_,rfl,c y h⟩⟩

end ThresholdMarket.Wire

#print axioms ThresholdMarket.Wire.index
#print axioms ThresholdMarket.Wire.Reduction
#print axioms ThresholdMarket.Wire.solution
#print axioms ThresholdMarket.Wire.correct
#print axioms ThresholdMarket.Wire.sparse
#print axioms ThresholdMarket.Wire.sparse_correct
#print axioms ThresholdMarket.Wire.fixed
#print axioms ThresholdMarket.Wire.fixed_correct
