import ToeplitzFilter
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
namespace ToeplitzBits

/-- J consecutive blocks of h columns, with the largest filters first. -/
structure Fit (h J W : ℕ) : Prop where
  room : h * J ≤ W
  small : ∀ i : Fin J, 2 * Q i.val ≤ h

abbrev Slot (h J : ℕ) := Σ i : Fin J, Fin (Q i.val) × Fin (span h i.val)
def start (h : ℕ) {J : ℕ} (i : Fin J) := h * (J - 1 - i.val)

variable {h J W : ℕ}

theorem start_sep {i k : Fin J} (hlt : i < k) :
    start h k + h ≤ start h i := by
  unfold start
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left h (by omega)

theorem start_end (i : Fin J) : start h i + h ≤ h * J := by
  unfold start
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left h (by omega)

theorem placed {j : ℕ} (a : Fin (Q j)) (b : Fin (span h j)) :
    place (Q j) a.val b.val + Q j ≤ h := by
  have h₁ : Q j * (2 * b.val) + 2 * Q j = 2 * Q j * (b.val+1) := by ring
  have h₂ := Nat.mul_le_mul_left (2 * Q j) (show b.val + 1 ≤ span h j from b.isLt)
  have h₃ : 2 * Q j * span h j ≤ h := Nat.mul_div_le _ _
  unfold place
  omega

def slotCol (F : Fit h J W) (s : Slot h J) : Fin W :=
  ⟨start h s.1 + place (Q s.1.val) s.2.1.val s.2.2.val, by
    have := placed (h := h) (j := s.1.val) s.2.1 s.2.2
    have := qpos s.1.val
    have := start_end (h := h) s.1
    have := F.room
    omega⟩

private theorem place_lt (s : Slot h J) :
    place (Q s.1.val) s.2.1.val s.2.2.val < h := by
  have := placed (h := h) (j := s.1.val) s.2.1 s.2.2
  have := qpos s.1.val
  omega

theorem slot_inj (F : Fit h J W) : Function.Injective (slotCol F) := by
  have sep : ∀ s t : Slot h J, s.1 < t.1 → slotCol F t < slotCol F s := by
    intro s t hlt
    have := start_sep (h := h) hlt
    have := place_lt t
    rw [Fin.lt_def]
    simp only [slotCol]
    omega
  intro s t e
  have same : s.1 = t.1 := by
    rcases lt_trichotomy s.1 t.1 with l|l|l
    · exact False.elim ((sep s t l).ne e.symm)
    · exact l
    · exact False.elim ((sep t s l).ne e)
  rcases s with ⟨i,a,b⟩
  rcases t with ⟨k,c,d⟩
  change i = k at same
  subst k
  have he := congrArg Fin.val e
  simp only [slotCol,place,Nat.add_left_cancel_iff] at he
  have e₁ := congrArg (· % Q i.val) he
  have e₂ := congrArg (· / Q i.val) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt c.isLt] at e₁
  simp only [Nat.add_mul_div_left _ _ (qpos i.val),Nat.div_eq_of_lt a.isLt,
    Nat.div_eq_of_lt c.isLt] at e₂
  have ea : a = c := Fin.ext e₁
  have eb : b = d := Fin.ext (by omega)
  rw [ea,eb]

theorem count_slots (h J : ℕ) :
    Fintype.card (Slot h J) = ∑ i : Fin J, Q i.val * span h i.val := by
  simp [Slot, Fintype.card_sigma, Fintype.card_prod]

theorem many_slots (F : Fit h J W) : h * J ≤ 4 * Fintype.card (Slot h J) := by
  have hh (i : Fin J) : h ≤ 4 * (Q i.val * span h i.val) := by
    have q := F.small i
    have hq := qpos i.val
    have hp : 0 < 2 * Q i.val := by omega
    have hm : 1 ≤ span h i.val := (Nat.le_div_iff_mul_le hp).mpr (by simpa using q)
    have a : h < (span h i.val + 1) * (2 * Q i.val) :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    nlinarith [Nat.mul_le_mul_left (Q i.val) hm]
  rw [count_slots, Finset.mul_sum]
  simpa [mul_comm] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J))) (fun i _ => hh i)

end ToeplitzBits

#print axioms ToeplitzBits.Fit
#print axioms ToeplitzBits.Slot
#print axioms ToeplitzBits.start
#print axioms ToeplitzBits.start_sep
#print axioms ToeplitzBits.start_end
#print axioms ToeplitzBits.placed
#print axioms ToeplitzBits.slotCol
#print axioms ToeplitzBits.slot_inj
#print axioms ToeplitzBits.count_slots
#print axioms ToeplitzBits.many_slots
