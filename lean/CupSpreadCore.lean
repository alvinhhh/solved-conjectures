import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace CupSpread

abbrev State (k : ℕ) := Fin k → ℕ

def Positive {k : ℕ} (a : State k) : Prop := ∀ i, 0 < a i

def Move {k : ℕ} (a b : State k) : Prop :=
  ∃ i j, i ≠ j ∧ a i < a j ∧
    b = fun t => if t = i then 2 * a i else if t = j then a j - a i else a t

inductive Reach {k : ℕ} : State k → State k → Prop
  | refl (a : State k) : Reach a a
  | tail {a b c : State k} : Reach a b → Move b c → Reach a c

def Scale {k : ℕ} (g : ℕ) (a : State k) : State k := fun i => g * a i

def SpreadBound {k : ℕ} (a : State k) (s : ℕ) : Prop := ∀ i j, a i ≤ a j + s

def Fair {k : ℕ} (a : State k) : Prop := SpreadBound a 1

def Attains {k : ℕ} (a : State k) (s : ℕ) : Prop :=
  ∃ b, Reach a b ∧ SpreadBound b s

def MinimumSpread {k : ℕ} (a : State k) (s : ℕ) : Prop :=
  Attains a s ∧ ∀ t, t < s → ¬ Attains a t

theorem move_positive {k : ℕ} {a b : State k}
    (ha : Positive a) (h : Move a b) : Positive b := by
  rcases h with ⟨i,j,hij,hlt,rfl⟩
  intro t
  dsimp only
  split
  · have := ha i
    omega
  · split
    · exact Nat.sub_pos_of_lt hlt
    · exact ha t

theorem reach_positive {k : ℕ} {a b : State k}
    (ha : Positive a) (h : Reach a b) : Positive b := by
  induction h with
  | refl => exact ha
  | tail _ hm ih => exact move_positive ih hm

theorem move_preserves_divisor {k : ℕ} {a b : State k} {g : ℕ}
    (ha : ∀ i, g ∣ a i) (h : Move a b) : ∀ i, g ∣ b i := by
  rcases h with ⟨i,j,hij,hlt,rfl⟩
  intro t
  dsimp only
  split
  · exact Nat.dvd_mul_left_of_dvd (ha i) 2
  · split
    · exact Nat.dvd_sub (ha j) (ha i)
    · exact ha t

theorem reach_preserves_divisor {k : ℕ} {a b : State k} {g : ℕ}
    (ha : ∀ i, g ∣ a i) (h : Reach a b) : ∀ i, g ∣ b i := by
  induction h with
  | refl => exact ha
  | tail _ hm ih => exact move_preserves_divisor ih hm

theorem move_scale {k : ℕ} {a b : State k} {g : ℕ}
    (hg : 0 < g) (h : Move a b) : Move (Scale g a) (Scale g b) := by
  rcases h with ⟨i,j,hij,hlt,rfl⟩
  refine ⟨i,j,hij,(Nat.mul_lt_mul_left hg).mpr hlt,?_⟩
  funext t
  simp only [Scale]
  by_cases hti : t = i
  · simp [hti, Nat.mul_assoc, Nat.mul_comm]
  · by_cases htj : t = j
    · simp [htj, Ne.symm hij, Nat.mul_sub_left_distrib]
    · simp [hti, htj]

theorem reach_scale {k : ℕ} {a b : State k} {g : ℕ}
    (hg : 0 < g) (h : Reach a b) : Reach (Scale g a) (Scale g b) := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hm ih => exact Reach.tail ih (move_scale hg hm)

theorem spread_scale_iff {k : ℕ} {a : State k} {g s : ℕ} (hg : 0 < g) :
    SpreadBound (Scale g a) (g*s) ↔ SpreadBound a s := by
  constructor
  · intro h i j
    apply Nat.le_of_mul_le_mul_left (c := g) _ hg
    simpa only [Scale, Nat.mul_add] using h i j
  · intro h i j
    simpa only [Scale, Nat.mul_add] using Nat.mul_le_mul_left g (h i j)

theorem spread_mono {k : ℕ} {a : State k} {s t : ℕ}
    (h : SpreadBound a s) (hst : s ≤ t) : SpreadBound a t := by
  intro i j
  have := h i j
  omega

theorem attainable_scale {k : ℕ} {a : State k} {g s : ℕ} (hg : 0 < g)
    (h : Attains a s) : Attains (Scale g a) (g*s) := by
  rcases h with ⟨b,hr,hb⟩
  exact ⟨Scale g b,reach_scale hg hr,(spread_scale_iff hg).mpr hb⟩

theorem exact_two_of_not_fair {k : ℕ} {a : State k}
    (hn : ¬ ∃ b, Reach a b ∧ Fair b) (hu : Attains a 2) : MinimumSpread a 2 := by
  refine ⟨hu,?_⟩
  intro t ht hat
  rcases hat with ⟨b,hr,hb⟩
  apply hn
  exact ⟨b,hr,spread_mono hb (by omega)⟩

end CupSpread

#print axioms CupSpread.State
#print axioms CupSpread.Positive
#print axioms CupSpread.Move
#print axioms CupSpread.Reach
#print axioms CupSpread.Scale
#print axioms CupSpread.SpreadBound
#print axioms CupSpread.Fair
#print axioms CupSpread.Attains
#print axioms CupSpread.MinimumSpread
#print axioms CupSpread.move_positive
#print axioms CupSpread.reach_positive
#print axioms CupSpread.move_preserves_divisor
#print axioms CupSpread.reach_preserves_divisor
#print axioms CupSpread.move_scale
#print axioms CupSpread.reach_scale
#print axioms CupSpread.spread_scale_iff
#print axioms CupSpread.spread_mono
#print axioms CupSpread.attainable_scale
#print axioms CupSpread.exact_two_of_not_fair
