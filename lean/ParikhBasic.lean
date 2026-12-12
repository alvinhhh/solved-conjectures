import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-! Scattered subword counts for the ordered alphabet a < b < c < d. -/
namespace ParikhDistance

inductive Letter where
  | a | b | c | d
  deriving DecidableEq

open Letter
abbrev Word := List Letter

/-- Count occurrences of the pattern in the word, with distinct position choices. -/
def occ (pattern : Word) : Word → ℕ
  | [] => if pattern = [] then 1 else 0
  | x :: w => occ pattern w +
      match pattern with
      | [] => 0
      | y :: t => if x = y then occ t w else 0

@[simp] theorem occ_nil (w : Word) : occ [] w = 1 := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [occ, ih]

@[simp] theorem occ_empty (x : Letter) (t : Word) : occ (x :: t) [] = 0 := rfl

theorem occ_cons (x y : Letter) (t w : Word) :
    occ (y::t) (x::w) = occ (y::t) w + if x = y then occ t w else 0 := rfl

/-- The ten nonconstant entries of the ordinary Parikh matrix. -/
def signature (w : Word) :=
  (occ [a] w, occ [b] w, occ [c] w, occ [d] w,
    occ [a,b] w, occ [b,c] w, occ [c,d] w,
    occ [a,b,c] w, occ [b,c,d] w, occ [a,b,c,d] w)

def Same (w z : Word) : Prop := signature w = signature z

/-- Hamming distance, used below only between words of the same length. -/
def ham : Word → Word → ℕ
  | x::u, y::v => (if x = y then 0 else 1) + ham u v
  | _, _ => 0

abbrev run (x : Letter) (n : ℕ) : Word := List.replicate n x

def form (u N A H : ℕ) : Word :=
  run b A ++ [a] ++ run b (N-(u+2)*A) ++ run c H ++ [d] ++
  run c (u*H) ++ run b (u*A) ++ [a] ++ run b A ++ run c (N-(u+2)*H) ++
  [d] ++ run c H

structure Target (u N : ℕ) (w : Word) : Prop where
  na : occ [a] w = 2
  nb : occ [b] w = N
  nc : occ [c] w = N
  nd : occ [d] w = 2
  nab : occ [a,b] w = N
  ncd : occ [c,d] w = N
  nbc : occ [b,c] w + 2*(u+1)*(u+1) = N*N
  nabc : occ [a,b,c] w + 2*(u+1)*(u+2) = N*N
  nbcd : occ [b,c,d] w + 2*(u+1)*(u+2) = N*N
  nabcd : occ [a,b,c,d] w + 2*(u+2)*(u+2) = N*N

end ParikhDistance
