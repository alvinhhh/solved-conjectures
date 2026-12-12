import Mathlib.Data.List.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card

/-! Two-letter scattered counts on the three-letter ordered alphabet C < B < A. -/
namespace TernaryRows

abbrev Letter := Fin 3
abbrev Word := List Letter
abbrev A : Letter := 2
abbrev B : Letter := 1
abbrev C : Letter := 0
abbrev run (c : Letter) (n : ℕ) : Word := List.replicate n c

def pairs (x y : Letter) : Word → ℕ
  | [] => 0
  | c :: w => pairs x y w + if c = x then w.count y else 0

def Same (w v : Word) : Prop :=
  w.count A = v.count A ∧ w.count B = v.count B ∧ w.count C = v.count C ∧
  pairs C A w = pairs C A v ∧ pairs C B w = pairs C B v ∧ pairs B A w = pairs B A v

def Earlier (u v : Word) : Prop := List.Lex (· < ·) u v

def Reject (w : Word) : Prop := ∃ v : Word, Same v w ∧ Earlier v w

def Zone (w : Word) (a b : ℕ) : Prop :=
  w.count A = a ∧ w.count B = b ∧ w.count C = 0

def front (a b q h : ℕ) : Word :=
  run B q ++ run A (a-h) ++ [B] ++ run A h ++ run B (b-1)

def start (a b q h d : ℕ) : Word := front a b q h ++ [C,C] ++ run A d

def test (f e : ℕ) : Word := run A f ++ run B e

def sample (a b q h D e : ℕ) : Word := front a b q h ++ [C,C] ++ test D e

def zones (x y z : Word) : Word := x ++ [C] ++ y ++ [C] ++ z

theorem joined (a b q h d f e : ℕ) :
    start a b q h d ++ test f e = sample a b q h (d+f) e := by
  simp only [start, sample, test, run, List.replicate_add, List.append_assoc]

theorem pairs_append (x y : Letter) (u v : Word) :
    pairs x y (u++v) = pairs x y u + pairs x y v + u.count x * v.count y := by
  induction u with
  | nil => simp [pairs]
  | cons c u ih =>
    rw [List.cons_append,pairs,pairs,ih,List.count_append,List.count_cons]
    by_cases h : c = x
    · subst c
      simp only [beq_self_eq_true, ite_true, Nat.add_mul, Nat.one_mul]
      omega
    · simp [h]

theorem pairs_run {x y : Letter} (h : x ≠ y) (c : Letter) (n : ℕ) :
    pairs x y (run c n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, List.replicate_succ, pairs]
    change pairs x y (run c n) + _ = 0
    rw [ih]
    by_cases hc : c = x
    · subst c
      simp [List.count_replicate, h]
    · simp [hc]

end TernaryRows
