import ParikhAppend

namespace ParikhDistance

open Letter

private theorem mono1 (x q : Letter) (n : ℕ) :
    occ [x] (run q n) = if q = x then n else 0 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [show run q (n+1) = q :: run q n from List.replicate_succ, occ_cons, ih]
    by_cases h : q = x <;> simp [h]

private theorem miss (x q : Letter) (t : Word) (n : ℕ) (h : q ≠ x) :
    occ (x :: t) (run q n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show run q (n+1) = q :: run q n from List.replicate_succ, occ_cons, ih]
    simp [h]

private theorem mono2 (x y q : Letter) (t : Word) (n : ℕ) (h : x ≠ y) :
    occ (x :: y :: t) (run q n) = 0 := by
  by_cases e : q = x
  · subst q
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show run x (n+1) = x :: run x n from List.replicate_succ, occ_cons, ih,
        miss y x t n h]
      simp
  · exact miss x q (y :: t) n e

theorem first_target (u : ℕ) : Target u (2*u+5) (form u (2*u+5) 1 2) := by
  have h₁ : 2*u+5 - (u+2)*1 = u+3 := by omega
  have h₂ : 2*u+5 - (u+2)*2 = 1 := by omega
  unfold form
  rw [h₁, h₂]
  constructor <;> simp [app1, app2, app3, app4, occ_cons, mono1, mono2] <;> ring

theorem second_target (u : ℕ) : Target u (2*u+5) (form u (2*u+5) 2 1) := by
  have h₁ : 2*u+5 - (u+2)*1 = u+3 := by omega
  have h₂ : 2*u+5 - (u+2)*2 = 1 := by omega
  unfold form
  rw [h₁, h₂]
  constructor <;> simp [app1, app2, app3, app4, occ_cons, mono1, mono2] <;> ring

end ParikhDistance
