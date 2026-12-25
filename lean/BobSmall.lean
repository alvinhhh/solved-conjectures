import Mathlib.Data.Nat.Basic

/-!
The endgame of Section 4 with singletons, pairs and a pool of p vertices.
The formulas count future Bob pool moves. We verify terminal values,
bounds on every option, and attainment of the required extrema.
-/

namespace BobSmall

/-- Closed form with Alice to move: `min (m-1) (p/2 + [x+p even] (y-1))`. -/
def alice (x y p : Nat) : Nat := min (x + y - 1) (p / 2 + if (x + p) % 2 = 0 then y - 1 else 0)

/-- Closed form with Bob to move at pool zero: `[x odd] (y-1)`. -/
def bobZero (x y : Nat) : Nat := if x % 2 = 1 then y - 1 else 0

/-- Closed form with Bob to move: `bobZero` at pool zero, else zero when nothing is unopened, else eat. -/
def bob (x y p : Nat) : Nat := if p = 0 then bobZero x y else if x + y = 0 then 0 else 1 + alice x y (p - 1)

/-- Terminal value with Alice to move. -/
theorem alice_terminal (p : Nat) : alice 0 0 p = 0 := by
  (unfold alice; split_ifs) <;>
    omega

/-- Terminal value with Bob to move. -/
theorem bob_terminal (p : Nat) : bob 0 0 p = 0 := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- Alice eating is no better than the closed form. -/
theorem alice_le_eat (x y p : Nat) : alice x y (p + 1) ≤ bob x y p := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    omega

/-- Alice opening a singleton is no better than the closed form. -/
theorem alice_le_open_one (x y p : Nat) : alice (x + 1) y p ≤ bob x y p := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    omega

/-- Alice opening a pair is no better than the closed form. -/
theorem alice_le_open_two (x y p : Nat) : alice x (y + 1) p ≤ bob x y (p + 1) := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- At pool one Alice attains the closed form by eating. -/
theorem alice_eq_eat_at_one (x y : Nat) : alice x y 1 = bob x y 0 := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- At pool zero Alice attains the closed form by opening a singleton. -/
theorem alice_eq_open_one_at_zero (x y : Nat) : alice (x + 1) y 0 = bob x y 0 := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- At pool zero with no ones Alice attains the closed form by opening a pair. -/
theorem alice_eq_open_two_at_zero (y : Nat) : alice 0 (y + 1) 0 = bob 0 y 1 := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

private theorem bob_succ (x y p : Nat) : bob x y (p + 1) = if x + y = 0 then 0 else 1 + alice x y p := by
  unfold bob
  rw [ite_eq_right (Nat.add_one_ne_zero p), Nat.add_sub_cancel]

private theorem attain_two_aux (z r : Nat) : alice 0 (z + 1) (r + 2) = 1 + alice 0 (z + 1) r ∨ alice 0 (z + 1) (r + 2) = (if 0 + z = 0 then 0 else 1 + alice 0 z (r + 2)) := by
  (unfold alice; split_ifs) <;>
    omega

private theorem attain_one_aux (w y r : Nat) : alice (w + 1) y (r + 2) = 1 + alice (w + 1) y r ∨ alice (w + 1) y (r + 2) = (if w + y = 0 then 0 else 1 + alice w y (r + 1)) := by
  (unfold alice; split_ifs) <;>
    omega

/-- Whenever a part is unopened, one of Alice's legal moves attains the closed form. -/
theorem alice_attains (x y p : Nat) (h : 1 ≤ x + y) : (∃ q, p = q + 1 ∧ alice x y p = bob x y q) ∨ (∃ w, x = w + 1 ∧ alice x y p = bob w y p) ∨ (∃ z, y = z + 1 ∧ alice x y p = bob x z (p + 1)) := by
  rcases p with _ | _ | r
  · rcases x with _ | w
    · rcases y with _ | z
      · omega
      · exact Or.inr (Or.inr ⟨z, rfl, alice_eq_open_two_at_zero z⟩)
    · exact Or.inr (Or.inl ⟨w, rfl, alice_eq_open_one_at_zero w y⟩)
  · exact Or.inl ⟨0, rfl, alice_eq_eat_at_one x y⟩
  · rcases x with _ | w
    · rcases y with _ | z
      · omega
      · rcases attain_two_aux z r with h1 | h2
        · exact Or.inl ⟨r + 1, rfl, by rw [bob_succ, ite_eq_right (show ¬(0 + (z + 1) = 0) by omega)]; exact h1⟩
        · exact Or.inr (Or.inr ⟨z, rfl, by rw [bob_succ]; exact h2⟩)
    · rcases attain_one_aux w y r with h1 | h2
      · exact Or.inl ⟨r + 1, rfl, by rw [bob_succ, ite_eq_right (show ¬(w + 1 + y = 0) by omega)]; exact h1⟩
      · exact Or.inr (Or.inl ⟨w, rfl, by rw [bob_succ]; exact h2⟩)

/-- Bob opening a singleton at pool zero is no better than the closed form. -/
theorem bobZero_ge_open_one (x y : Nat) : alice x y 0 ≤ bob (x + 1) y 0 := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- Bob opening a pair at pool zero is no better than the closed form. -/
theorem bobZero_ge_open_two (x y : Nat) : alice x y 1 ≤ bob x (y + 1) 0 := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- At pool zero Bob attains the closed form by opening a singleton. -/
theorem bobZero_eq_open_one (x y : Nat) : bob (x + 1) y 0 = alice x y 0 := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- At pool zero with no ones Bob attains the closed form by opening a pair. -/
theorem bobZero_eq_open_two (y : Nat) : bob 0 (y + 1) 0 = alice 0 y 1 := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- At positive pool with a part unopened, the closed form is Bob eating. -/
theorem bob_eq_eat (x y p : Nat) (h : 1 ≤ x + y) : bob x y (p + 1) = 1 + alice x y p := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- At positive pool Bob opening a singleton is no better than the closed form. -/
theorem bob_ge_open_one (x y p : Nat) : alice x y (p + 1) ≤ bob (x + 1) y (p + 1) := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

/-- At positive pool Bob opening a pair is no better than the closed form. -/
theorem bob_ge_open_two (x y p : Nat) : alice x y (p + 2) ≤ bob x (y + 1) (p + 1) := by
  ((try unfold bob); (try unfold bobZero); (try unfold alice); split_ifs) <;>
    first | contradiction | omega

end BobSmall

#print axioms BobSmall.alice
#print axioms BobSmall.bobZero
#print axioms BobSmall.bob
#print axioms BobSmall.alice_terminal
#print axioms BobSmall.bob_terminal
#print axioms BobSmall.alice_le_eat
#print axioms BobSmall.alice_le_open_one
#print axioms BobSmall.alice_le_open_two
#print axioms BobSmall.alice_eq_eat_at_one
#print axioms BobSmall.alice_eq_open_one_at_zero
#print axioms BobSmall.alice_eq_open_two_at_zero
#print axioms BobSmall.alice_attains
#print axioms BobSmall.bobZero_ge_open_one
#print axioms BobSmall.bobZero_ge_open_two
#print axioms BobSmall.bobZero_eq_open_one
#print axioms BobSmall.bobZero_eq_open_two
#print axioms BobSmall.bob_eq_eat
#print axioms BobSmall.bob_ge_open_one
#print axioms BobSmall.bob_ge_open_two
