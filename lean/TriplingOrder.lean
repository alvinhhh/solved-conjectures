import TriplingMean
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max

/-! Orders use positions starting at one. Values of the order outside those
positions are immaterial. The length is always the cardinality of the row set. -/
noncomputable section
namespace Tripling
open Finset

variable {α : Type*} [Fintype α]

structure Order (α : Type*) [Fintype α] where
  pick : ℕ → α
  time : α → ℕ
  position : ∀ x, time x ∈ Icc 1 (Fintype.card α)
  pick_time : ∀ x, pick (time x) = x
  time_pick : ∀ i ∈ Icc 1 (Fintype.card α), time (pick i) = i

def Greedy (s : α → ℕ → ℝ) (P : Order α) : Prop :=
  ∀ i ∈ Icc 1 (Fintype.card α), ∀ x, i ≤ P.time x →
    window (s x) i (3*i) ≤ window (s (P.pick i)) i (3*i)

def value (s : α → ℕ → ℝ) (P : Order α) (k : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 k, ∑ i ∈ Icc 1 t, s (P.pick i) t

def left (s : α → ℕ → ℝ) (P : Order α) (x : α) (t : ℕ) : ℝ :=
  if t < P.time x then s x t else 0

def missed [Nonempty α] (s : α → ℕ → ℝ) (P : Order α) (K i : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun x => window (left s P x) i K

end Tripling

#print axioms Tripling.Order
#print axioms Tripling.Greedy
#print axioms Tripling.value
#print axioms Tripling.left
#print axioms Tripling.missed
