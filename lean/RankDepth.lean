import RankGrid
import RankFill

/-! Each test name has a reserved position in its own block. Unused
positions are filled with candidates private to that ballot. -/

set_option autoImplicit false

noncomputable section
namespace RankElection
open RankCuts Finset
open scoped Classical

variable {s : ℕ}

def rowPos (v : Voter s) := if zone v = none then finish s else 0

def nextPos (v : Voter s) : ℕ :=
  match zone v with
  | none => 0
  | some none => finish s
  | some (some _) => 1

def offset (t : Test s) := (Fintype.equivFin (Test s) t).val

def testPos (t : Test s) := 2 + stage (side t.1) * block s + offset t

def position (v : Voter s) : Core s → ℕ
  | .inl a => if a = v.1 then rowPos v else finish s + 1
  | .inr (.inl a) => if a = dest v then nextPos v else finish s + 1
  | .inr (.inr t) => if early t v then testPos t else finish s + 1

theorem testPos_range (t : Test s) : 2 ≤ testPos t ∧ testPos t < finish s := by
  have ho : offset t < block s := (Fintype.equivFin (Test s) t).isLt
  unfold testPos finish
  cases side t.1 <;> simp only [stage] <;> omega

theorem testPos_cut (t : Test s) (r : Cut) :
    testPos t < limit s r ↔ stage (side t.1) ≤ stage r := by
  have ho : offset t < block s := (Fintype.equivFin (Test s) t).isLt
  unfold testPos limit
  cases side t.1 <;> cases r <;> simp only [stage] <;> omega

theorem testPos_inj : Function.Injective (testPos (s := s)) := by
  intro t u h
  apply (Fintype.equivFin (Test s)).injective
  apply Fin.ext
  change offset t = offset u
  have ht : offset t < block s := (Fintype.equivFin (Test s) t).isLt
  have hu : offset u < block s := (Fintype.equivFin (Test s) u).isLt
  unfold testPos at h
  cases ht' : side t.1 <;> cases hu' : side u.1 <;> simp only [ht', hu', stage] at h <;> omega

private theorem separate (v : Voter s) (t : Test s) :
    rowPos v ≠ nextPos v ∧ rowPos v ≠ testPos t ∧ nextPos v ≠ testPos t := by
  obtain ⟨lo,hi⟩ := testPos_range t
  unfold rowPos nextPos
  rcases zone v with _ | (_ | i) <;> simp <;> omega

private theorem separate_pair (v : Voter s) : rowPos v ≠ nextPos v := by
  have hl : 2 ≤ finish s := by unfold finish; omega
  unfold rowPos nextPos
  rcases zone v with _ | (_ | i) <;> simp <;> omega

private theorem reserved_lt {p : Prop} [Decidable p] {a d : ℕ} :
    (if p then a else d) < d ↔ p ∧ a < d := by
  by_cases h : p <;> simp [h]

theorem position_inj (v : Voter s) (x y : Core s)
    (hx : position v x < finish s + 1) (hxy : position v x = position v y) : x = y := by
  have hy : position v y < finish s + 1 := hxy ▸ hx
  rcases x with a | (a|t) <;> rcases y with b | (b|u) <;>
    simp only [position, reserved_lt] at hx hy <;>
    simp only [position, ite_eq_left hx.1, ite_eq_left hy.1] at hxy
  · rw [hx.1, hy.1]
  · exact (separate_pair v hxy).elim
  · exact ((separate v u).2.1 hxy).elim
  · exact (separate_pair v hxy.symm).elim
  · rw [hx.1, hy.1]
  · exact ((separate v u).2.2 hxy).elim
  · exact ((separate v t).2.1 hxy.symm).elim
  · exact ((separate v t).2.2 hxy.symm).elim
  · rw [testPos_inj hxy]

structure Layout (P : Poll s) : Prop where
  core : ∀ (v : Voter s) (r : ℕ), r ≤ finish s + 1 → ∀ x : Core s,
    Top P v r (.inl x) ↔ position v x < r
  pad : ∀ v u : Voter s, ∀ i : Fin (finish s + 1),
    Top P v (finish s + 1) (.inr (u,i)) → u = v

theorem layout_exists (s : ℕ) : ∃ P : Poll s, Layout P := by
  have h (v : Voter s) := fill_ballot v (position v) (position_inj v)
  choose P hP hQ using h
  exact ⟨P, hP, hQ⟩

end RankElection
