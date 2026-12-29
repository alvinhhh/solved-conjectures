import HallCardSeventyTwo
import HallTransfer

/-! Exact counts in the original cyclic Cayley graph, including the
transport through the Chinese remainder isomorphism. -/

namespace HallSeries

open HallShift

def connect : Set (ZMod 72) := {x | x ≠ 0 ∧ x.val ∈ ball}

def crt : ZMod 72 ≃+ ZMod 9 × ZMod 8 :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 9 8)).toAddEquiv

theorem residues (x : ZMod 72) : crt x = (↑x.val,↑x.val) := by
  let r := ZMod.chineseRemainder (by decide : Nat.Coprime 9 8)
  calc
    _ = r (↑x.val) := by rw [ZMod.natCast_zmod_val]; rfl
    _ = _ := by rw [map_natCast]; rfl

theorem neighborhood (x : ZMod 72) :
    x ∈ (insert 0 connect : Set (ZMod 72)) ↔ (crt x).2 = profile (crt x).1 := by
  rw [residues]
  have h : ∀ y : ZMod 72, y.val ∈ ball ↔
      (y.val : ZMod 8) = profile (y.val : ZMod 9) := by decide +kernel
  change x = 0 ∨ x ≠ 0 ∧ x.val ∈ ball ↔ (x.val : ZMod 8) = profile (x.val : ZMod 9)
  rw [← h x]
  by_cases e : x = 0
  · subst x
    decide
  · simp [e]

theorem code_iff (C : Set (ZMod 72)) :
    Perfect connect C ↔ Code (steps profile) (crt.toEquiv.setCongr C) :=
  (closed_iff _ _).trans (transport crt profile _ neighborhood C)

open scoped Classical

theorem exact_count :
    Fintype.card {C : Set (ZMod 72) // Perfect connect C} = 243 ∧
    Fintype.card {C : Set (ZMod 72) // Perfect connect C ∧ 0 ∈ C} = 27 := by
  constructor
  · refine Eq.trans ?_ graph_exact.1
    exact Fintype.card_congr (Equiv.subtypeEquiv crt.toEquiv.setCongr code_iff)
  · refine Eq.trans ?_ graph_exact.2
    exact Fintype.card_congr (Equiv.subtypeEquiv crt.toEquiv.setCongr
      (fun C => and_congr (code_iff C) (mapped_origin crt C).symm))

end HallSeries
