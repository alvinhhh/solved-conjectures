import CombLists
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.OfFn

/-! Residue words and the independent rotations of their ternary decorations. -/
namespace CombModel

theorem steps_length (m : ℕ) : (steps m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [steps, ih]

theorem slots_length (n j : ℕ) : (slots n j).length = 2*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [slots, List.length_cons, ih]
    omega

theorem steps_product (m : ℕ) : (steps m).prod = Nat.factorial m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [steps, List.prod_cons, ih, Nat.factorial_succ]

theorem slots_positive (n j : ℕ) : 0 < (slots n j).prod := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    rw [slots, List.prod_cons, List.prod_cons]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) ih)

theorem slots_product (n j : ℕ) :
    (slots n j).prod * (forced n j).prod * Nat.factorial n = Nat.factorial (n+3*j) := by
  induction j with
  | zero => simp [slots, forced]
  | succ j ih =>
    rw [slots, forced, List.prod_cons, List.prod_cons, List.prod_cons,
      show n + 3 * (j+1) = n + 3*j + 3 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, ← ih]
    change _ = (n+3*j+3) * ((n+3*j+2) * ((n+3*j+1) *
      ((slots n j).prod * (forced n j).prod * Nat.factorial n)))
    ac_rfl

/-- One bounded integer at each position of the radix list. -/
abbrev Digits (l : List ℕ) := (i : Fin l.length) → Fin (l.get i)

theorem digits_card (l : List ℕ) : Fintype.card (Digits l) = l.prod := by
  unfold Digits
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← Fin.prod_ofFn, List.ofFn_get]

/-- Remove the powers of three from the slot sizes to obtain the uncoloured choices. -/
def strip (l : List ℕ) := l.map fun a => ordCompl[3] a

/-- The number of independent ternary choices after paying for the permutation. -/
def tokens (n : ℕ) : ℕ :=
  n + (slots n n).prod.factorization 3 - (Nat.factorial (2*n)).factorization 3

/-- Each letter is read in the quotient of the two arranged radix chains. -/
def bases (n : ℕ) := residual (arrange (strip (slots n n)))
  (arrange (strip (steps (2*n))))

abbrev Colors (n : ℕ) := Fin n → Fin 3

abbrev Objects (n : ℕ) := Colors (tokens n) × Digits (bases n)

def rotate {n : ℕ} (g : Colors (tokens n)) (w : Objects n) : Objects n := (g + w.1, w.2)

theorem rotate_zero {n : ℕ} (w : Objects n) : rotate 0 w = w := by
  simp [rotate]

theorem rotate_add {n : ℕ} (g h : Colors (tokens n)) (w : Objects n) :
    rotate (g+h) w = rotate g (rotate h w) := by
  simp [rotate, add_assoc]

theorem rotate_free {n : ℕ} (g : Colors (tokens n)) (w : Objects n) (h : rotate g w = w) :
    g = 0 := by
  have he : g + w.1 = w.1 := congrArg Prod.fst h
  exact add_right_cancel (he.trans (zero_add w.1).symm)

theorem colors_card (n : ℕ) : Fintype.card (Colors n) = 3^n := by
  unfold Colors
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem objects_card (n : ℕ) :
    Fintype.card (Objects n) = 3^tokens n * (bases n).prod := by
  unfold Objects
  rw [Fintype.card_prod, colors_card, digits_card]

end CombModel

#print axioms CombModel.steps_length
#print axioms CombModel.slots_length
#print axioms CombModel.steps_product
#print axioms CombModel.slots_positive
#print axioms CombModel.slots_product
#print axioms CombModel.Digits
#print axioms CombModel.digits_card
#print axioms CombModel.strip
#print axioms CombModel.tokens
#print axioms CombModel.bases
#print axioms CombModel.Colors
#print axioms CombModel.Objects
#print axioms CombModel.rotate
#print axioms CombModel.rotate_zero
#print axioms CombModel.rotate_add
#print axioms CombModel.rotate_free
#print axioms CombModel.colors_card
#print axioms CombModel.objects_card
