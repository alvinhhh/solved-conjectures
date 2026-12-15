import FarSpread

namespace FarBasis
open Finset
variable {α : Type*} [DecidableEq α]

/-- Integral value of one side of the potential, scaled by `z^H`. -/
def cost (z H t : ℕ) (X T : Finset α) := z ^ ((X ∩ T).card + (H - t))

def penalty (z H b R : ℕ) (A B F C : Finset α) :=
  let t := limit b R (dist A C)
  cost z H t (edits A B) ((A \ C) \ F) + cost z H t (edits A B) ((C \ A) \ F)

/-- If the potential at a rounded basis is at most 1/2, the approximation
holds simultaneously for all the inputs. The potential test uses a common
positive denominator z^H. -/
theorem rounded {b z H n : ℕ} {A O B F : Finset α} (S : Finset (Finset α))
    (hb : 0 < b) (hz : 0 < z) (size : B.card ≤ n)
    (ho : O.card = A.card) (opt : ∀ C ∈ S, dist O A ≤ dist O C)
    (forced : F ⊆ edits A O) (kept : F ⊆ edits A B)
    (test : 2*(dist O A*z^H + (n+1)*(∑ C ∈ S, penalty z H b (dist O A) A B F C))
      ≤ (2*dist B A + 1)*z^H) :
    ∀ C ∈ S, b * dist O A ≤ b * dist B C + dist O A := by
  have pos : 0 < z^H := Nat.pow_pos hz
  have anchor : dist O A ≤ dist B A := by
    by_contra! h
    have := Nat.mul_le_mul_right (z^H) (show dist B A + 1 ≤ dist O A from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.add_mul (2*dist B A), Nat.one_mul, Nat.mul_assoc 2 (dist B A)] at test
    omega
  have valid : ∀ C ∈ S, penalty z H b (dist O A) A B F C < z^H := by
    intro C hc
    have ha : dist B A ≤ n := (card_le_card sdiff_subset).trans size
    by_contra! bad
    have lift := bad.trans (single_le_sum
      (f := fun c => penalty z H b (dist O A) A B F c) (fun _ _ => Nat.zero_le _) hc)
    have lo := Nat.mul_le_mul_left (n+1) lift
    have hi := Nat.mul_le_mul_right (z^H) ha
    rw [Nat.add_mul, Nat.one_mul] at lo
    rw [Nat.add_mul (2*dist B A), Nat.one_mul, Nat.mul_assoc 2 (dist B A)] at test
    omega
  have ok {T : Finset α} {t : ℕ} (hh : cost z H t (edits A B) T < z^H) :
      (edits A B ∩ T).card < t := by
    by_contra! bad
    exact hh.not_ge (Nat.pow_le_pow_right hz (by omega))
  apply certified S hb ho opt anchor forced kept
  · intro C hc
    exact ok (lt_of_le_of_lt (Nat.le_add_right _ _) (valid C hc))
  · intro C hc
    exact ok (lt_of_le_of_lt (Nat.le_add_left _ _) (valid C hc))

end FarBasis

#print axioms FarBasis.cost
#print axioms FarBasis.penalty
#print axioms FarBasis.rounded
