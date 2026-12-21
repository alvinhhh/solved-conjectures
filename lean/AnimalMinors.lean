import AnimalTotals
import Mathlib.Tactic.Ring

/-! Strict inequalities for adjacent-row binomial counts and their two by two minors. -/

namespace DirectedAnimals.Quota

open List Acute
open scoped Classical

variable {d a b x y : ℕ}

theorem ways_value (ha : d ≤ a) (x : ℕ) : ways d a x = (a-d+x).choose x := by
  by_cases h : x = 0 <;> simp [h,ways,ha]

theorem too_few (h : a < d) (hx : 0 < x) : ways d a x = 0 := by
  simp [ways,not_le.mpr h,hx.ne']

theorem ways_pos (ha : d ≤ a) (x : ℕ) : 0 < ways d a x := by
  rw [ways_value ha]
  exact Nat.choose_pos (by omega)

theorem choose_strict (hx : 0 < x) (ha : x ≤ a) (e : a < b) :
    a.choose x < b.choose x := by
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose x e)
  cases x with
  | zero => contradiction
  | succ x =>
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

theorem ways_strict (hx : 0 < x) (e : a < b) (hb : d ≤ b) :
    ways d a x < ways d b x := by
  by_cases g : d ≤ a
  · rw [ways_value g,ways_value hb]
    exact choose_strict hx (by omega) (by omega)
  rw [too_few (by omega : a < d) hx]
  exact ways_pos hb _

theorem root_strict (hd : 0 < d) (ha : 0 < a) (e : a < b) (hb : d ≤ b) :
    ways d a b < ways d b a := by
  by_cases g : d ≤ a
  · have t := choose_strict hd g e
    have q := Nat.mul_lt_mul_of_pos_left t (ways_pos g b)
    rw [reverse_pair ha (ha.trans e)] at q
    exact (mul_lt_mul_iff_left₀ (Nat.choose_pos g)).mp q
  rw [too_few (by omega : a < d) (ha.trans e)]
  exact ways_pos hb _

theorem next_child (ha : d ≤ a) (x : ℕ) :
    ways d a (x+1)*(x+1) = (a-d+x+1)*ways d a x := by
  rw [ways_value ha,ways_value ha,← Nat.add_assoc]
  exact (Nat.add_one_mul_choose_eq _ _).symm

/-- Strict total positivity of order two on the eligible parent rows. -/
theorem minor_strict (ha : d ≤ a) (e : a < b) (h : x < y) :
    ways d a y * ways d b x < ways d a x * ways d b y := by
  have hb : d ≤ b := by omega
  induction y with
  | zero => omega
  | succ y ih =>
    have old : ways d a y * ways d b x ≤ ways d a x * ways d b y := by
      rcases eq_or_lt_of_le (show x ≤ y by omega) with rfl|f
      · exact le_rfl
      exact (ih f).le
    apply (mul_lt_mul_iff_left₀ (Nat.succ_pos y)).mp
    calc
      _ = (a-d+y+1)*(ways d a y * ways d b x) := by
        rw [mul_right_comm,next_child ha,mul_assoc]
      _ ≤ (a-d+y+1)*(ways d a x * ways d b y) := Nat.mul_le_mul_left _ old
      _ < (b-d+y+1)*(ways d a x * ways d b y) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (ways_pos ha x) (ways_pos hb y))
      _ = _ := by rw [mul_assoc (ways _ _ _),next_child hb]; ring

abbrev Duo := ℕ × ℕ
def positive (p : Duo) : Prop := 0 < p.1 ∧ 0 < p.2

def start (d : ℕ) (p : Duo) : ℤ :=
  (ways d p.2 p.1 : ℤ) - ways d p.1 p.2
def finish (d : ℕ) (p : Duo) (x : ℕ) : ℤ :=
  (ways d p.2 x : ℤ) - ways d p.1 x
def pair (d : ℕ) (p q : Duo) : ℤ :=
  (ways d p.1 q.1 : ℤ) * ways d p.2 q.2
def minor (d : ℕ) (p q : Duo) : ℤ := pair d p q - pair d p.swap q

def orient (p : Duo) : Duo := if p.1 ≤ p.2 then p else p.swap
def dir (p : Duo) : ℤ := if p.1 ≤ p.2 then 1 else -1

variable {p q : Duo}

theorem dir_sq (p : Duo) : dir p * dir p = 1 := by unfold dir; split <;> decide

theorem flip_start (d : ℕ) (p : Duo) : start d p.swap = -start d p := by
  simp [start]

theorem flip_minor (d : ℕ) (p q : Duo) :
    minor d p.swap q = -minor d p q := by simp [minor]

theorem flip_other (d : ℕ) (p q : Duo) :
    minor d p q.swap = -minor d p q := by
  simp [minor,pair]
  ring

theorem orient_start (d : ℕ) (p : Duo) : start d p = dir p * start d (orient p) := by
  unfold dir orient; split <;> simp [flip_start]

theorem orient_finish (d : ℕ) (p : Duo) (x : ℕ) :
    finish d p x = dir p * finish d (orient p) x := by
  unfold dir orient; split <;> simp [finish]

theorem orient_minor (d : ℕ) (p q : Duo) :
    minor d p q = dir p * dir q * minor d (orient p) (orient q) := by
  unfold dir orient; split_ifs <;> simp [flip_minor,flip_other]

theorem orient_positive (h : positive p) : positive (orient p) := by
  unfold orient; split
  · exact h
  · exact ⟨h.2,h.1⟩

theorem orient_le (p : Duo) : (orient p).1 ≤ (orient p).2 := by
  unfold orient; split
  · assumption
  · change p.2 ≤ p.1
    omega

theorem start_ok (hd : 0 < d) (hp : positive p) (a : p.1 ≤ p.2) :
    0 ≤ start d p ∧ (0 < start d p ↔ p.1 < p.2 ∧ d ≤ p.2) := by
  unfold start
  rcases eq_or_lt_of_le a with e|e
  · simp [e]
  by_cases h : d ≤ p.2
  · have g := root_strict hd hp.1 e h
    omega
  rw [too_few (show p.2 < d by omega) hp.1,too_few (show p.1 < d by omega) hp.2]
  omega

theorem finish_ok (d : ℕ) (a : p.1 ≤ p.2) (hx : 0 < x) :
    0 ≤ finish d p x ∧ (0 < finish d p x ↔ p.1 < p.2 ∧ d ≤ p.2) := by
  unfold finish
  rcases eq_or_lt_of_le a with e|e
  · simp [e]
  by_cases h : d ≤ p.2
  · have g := ways_strict hx e h
    omega
  rw [too_few (show p.2 < d by omega) hx,too_few (show p.1 < d by omega) hx]
  omega

theorem minor_ok (d : ℕ) (a : p.1 ≤ p.2) (b : q.1 ≤ q.2) (hq : positive q) :
    0 ≤ minor d p q ∧ (0 < minor d p q ↔ d ≤ p.1 ∧ p.1 < p.2 ∧ q.1 < q.2) := by
  simp only [minor,pair,Prod.fst_swap,Prod.snd_swap,← Int.natCast_mul]
  rcases eq_or_lt_of_le a with e|e
  · simp [e]
  rcases eq_or_lt_of_le b with f|f
  · simp [f,mul_comm]
  by_cases h : d ≤ p.1
  · have g := minor_strict h e f
    rw [mul_comm (ways d p.2 q.1)]
    omega
  rw [too_few (show p.1 < d by omega) hq.1,too_few (show p.1 < d by omega) hq.2]
  simp [h]

end DirectedAnimals.Quota
