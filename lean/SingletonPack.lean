import SingletonChain
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SingletonRatio
open Finset

variable {ι α : Type} {k : ℕ}

def Vanishes (x z : ι → ℝ) : Prop :=
  ∀ S, wt x S = 0 ∨ wt x S = 1 → wt z S = 0

theorem vanishes_pins [DecidableEq ι] (x : ι → ℝ)
    (hinj : ∀ z, Vanishes x z → ∀ i, z i = 0) :
    Pins (extend x (-1)) none := by
  apply row_pins (ρ := {S : Finset ι // wt x S = 0 ∨ wt x S = 1}) Subtype.val x
  · exact fun r => r.property
  · exact fun z hz => hinj z fun S h => hz ⟨S, h⟩

theorem test_binary [Fintype ι] {x z : ι → ℝ} (hz : Vanishes x z)
    (u : ι → ℝ) (hu : ∀ i, u i = 0 ∨ u i = 1) :
    (∑ i, u i * x i) = 0 ∨ (∑ i, u i * x i) = 1 → (∑ i, u i * z i) = 0 := by
  let S := univ.filter fun i => u i = 1
  have he (w : ι → ℝ) : wt w S = ∑ i, u i * w i := by
    unfold wt S
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by rcases hu i with h | h <;> simp [h]
  simpa only [he] using hz S

abbrev Space (α : Type) (k : ℕ) := Option (α ⊕ Fin (k+1))

def pack (t : ℝ) (y : α → ℝ) (x : Fin (k+1) → ℝ) : Space α k → ℝ
  | none => t
  | some (.inl i) => y i
  | some (.inr j) => x j

def probe [Fintype α] (v : ℝ) (b : α → ℝ) (c : Fin (k+1) → ℝ)
    (t : ℝ) (y : α → ℝ) (x : Fin (k+1) → ℝ) :=
  v * t + ((∑ i, b i * y i) + ∑ j, c j * x j)

theorem test_pack [Fintype α] {t t' : ℝ} {y y' : α → ℝ} {x x' : Fin (k+1) → ℝ}
    (hz : Vanishes (pack t y x) (pack t' y' x'))
    (v : ℝ) (b : α → ℝ) (c : Fin (k+1) → ℝ)
    (hv : v = 0 ∨ v = 1) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (hc : ∀ j, c j = 0 ∨ c j = 1) :
    probe v b c t y x = 0 ∨ probe v b c t y x = 1 → probe v b c t' y' x' = 0 := by
  have hu : ∀ i, pack v b c i = 0 ∨ pack v b c i = 1 := by
    rintro (_ | (i | j))
    · exact hv
    · exact hb i
    · exact hc j
  simpa only [probe, Fintype.sum_option, Fintype.sum_sum_type, pack] using
    test_binary hz (pack v b c) hu

#print axioms Vanishes
#print axioms vanishes_pins
#print axioms test_binary
#print axioms Space
#print axioms pack
#print axioms probe
#print axioms test_pack
end SingletonRatio
