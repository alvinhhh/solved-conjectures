import ToeplitzTape
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

open Finset
open scoped Classical
noncomputable section
namespace ToeplitzBits

/-- Ordinary integer addition of products of bits. The diagonal is indexed
by row minus column. -/
def response (h W : ℕ) (u : ℤ → Bool) (x : Fin W → Bool) (i : Fin h) : ℕ :=
  ∑ c : Fin W, (u ((i.val : ℤ) - c.val)).toNat * (x c).toNat

def binary (h J : ℕ) (d : ℤ) : Bool := decide (tape h J d = 1)

variable {h J W : ℕ}

theorem integer_readout (F : Fit h J W) (x : Fin W → Bool) (i : Fin h) :
    (response h W (binary h J) x i : ℝ) = product h (tape h J) x i := by
  unfold response product
  push_cast
  refine sum_congr rfl fun c _ => ?_
  have e := binary_tape F ((i.val : ℤ) - c.val)
  rcases e with e|e <;> cases hc : x c <;> simp [digit, binary, e]

def chosen (F : Fit h J W) : Finset (Fin W) := univ.image (slotCol F)

theorem chosen_card (F : Fit h J W) : (chosen F).card = Fintype.card (Slot h J) := by
  rw [chosen, card_image_of_injective _ (slot_inj F), card_univ]

/-- Output together with the unselected bits determines every input bit. -/
theorem determined (F : Fit h J W) (x y : Fin W → Bool)
    (e : response h W (binary h J) x = response h W (binary h J) y)
    (same : ∀ c, c ∉ chosen F → x c = y c) : x = y := by
  apply recover F x y _ same
  funext i
  rw [← integer_readout F, ← integer_readout F, e]

section Probability
variable {Y : Type*} (f : (Fin W → Bool) → Y)

def fiber (x : Fin W → Bool) := univ.filter fun y => f y = f x

/-- Shannon entropy in bits of f on the uniform Boolean cube. The average
runs over inputs, so an output is weighted by its number of preimages. -/
def entropy : ℝ :=
  (∑ x, Real.logb 2 ((2:ℝ)^W / (fiber f x).card)) / (2:ℝ)^W

theorem fiber_bound (S : Finset (Fin W))
    (det : ∀ x y, f x = f y → (∀ c, c ∉ S → x c = y c) → x = y)
    (x : Fin W → Bool) : (fiber f x).card ≤ 2 ^ (W - S.card) := by
  let T := univ \ S
  let key : ↥(fiber f x) → (↥T → Bool) := fun y c => y.val c.val
  have hk : Function.Injective key := by
    intro y z eq
    apply Subtype.ext
    apply det y.val z.val
    · exact ((mem_filter.mp y.property).2).trans ((mem_filter.mp z.property).2.symm)
    · intro c hc
      exact congrFun eq ⟨c, mem_sdiff.mpr ⟨mem_univ c,hc⟩⟩
  simpa [T, Fintype.card_fun, card_sdiff_of_subset (subset_univ S)] using
    Fintype.card_le_of_injective key hk

theorem entropy_lower (S : Finset (Fin W))
    (det : ∀ x y, f x = f y → (∀ c, c ∉ S → x c = y c) → x = y) :
    (S.card : ℝ) ≤ entropy f := by
  have hs : S.card ≤ W := by simpa using S.card_le_univ
  have p (x : Fin W → Bool) : (S.card : ℝ) ≤ Real.logb 2 ((2 : ℝ)^W / (fiber f x).card) := by
    have hf : 0 < (fiber f x).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have hu : ((fiber f x).card : ℝ) ≤ (2:ℝ) ^ (W-S.card) := by
      exact_mod_cast fiber_bound f S det x
    have hm : (2:ℝ)^S.card ≤ (2:ℝ)^W / (fiber f x).card := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ (2:ℝ)^S.card * 2^(W-S.card) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hs]
    have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hm
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] at hl
  rw [entropy, le_div_iff₀ (by positivity)]
  have hall := sum_le_sum (s := (univ : Finset (Fin W → Bool))) fun x _ => p x
  simpa [Fintype.card_fun,mul_comm] using hall

end Probability

theorem entropy_slots (F : Fit h J W) :
    (Fintype.card (Slot h J) : ℝ) ≤ entropy (response h W (binary h J)) := by
  rw [← chosen_card F]
  exact entropy_lower _ _ (determined F)

end ToeplitzBits

#print axioms ToeplitzBits.response
#print axioms ToeplitzBits.binary
#print axioms ToeplitzBits.integer_readout
#print axioms ToeplitzBits.chosen
#print axioms ToeplitzBits.chosen_card
#print axioms ToeplitzBits.determined
#print axioms ToeplitzBits.fiber
#print axioms ToeplitzBits.entropy
#print axioms ToeplitzBits.fiber_bound
#print axioms ToeplitzBits.entropy_lower
#print axioms ToeplitzBits.entropy_slots
