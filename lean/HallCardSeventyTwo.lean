import HallDualRadix
import HallShorter

/-! Evaluate the number of codes for the two competing series by viewing
the same neighborhood as a map to the cyclic group of order eight. -/

namespace HallSeries

open HallShift

def profile (x : ZMod 9) : ZMod 8 :=
  if x.val = 0 then 0 else if x.val % 3 = 0 then 4 else
    if x.val % 3 = 1 then 1 else 7

def LowPeriod (i : Fin 3) (u : ZMod 9) : Prop :=
  ∀ x, (profile (x+u)).val % 2^(i.val+1) = (profile x).val % 2^(i.val+1)

instance (i : Fin 3) (u : ZMod 9) : Decidable (LowPeriod i u) := by
  unfold LowPeriod
  infer_instance

theorem period_sizes (i : Fin 3) :
    Fintype.card {u : ZMod 9 // LowPeriod i u} = if i.val < 2 then 3 else 1 := by
  revert i
  decide +kernel

noncomputable def binary := Radix.chart (by decide : Nat.Prime 2) 3

open scoped Classical

theorem kernel_sizes (i : Fin 3) :
    Fintype.card (binary.kernelAt profile i) = if i.val < 2 then 3 else 1 := by
  rw [← period_sizes i]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun u =>
    Radix.kernel_iff (p := 2) (n := 3) (by decide) profile i u

theorem graph_exact :
    Fintype.card (All (steps profile)) = 243 ∧
    Fintype.card (Fixed (steps profile)) = 27 := by
  have h := binary.tree_count profile
    (by rw [ZMod.card,ZMod.card]; decide)
  have v : binary.dualProduct profile = 27 := by
    unfold Chart.dualProduct
    simp only [kernel_sizes]
    decide +kernel
  rw [ZMod.card,v] at h
  exact h

end HallSeries
