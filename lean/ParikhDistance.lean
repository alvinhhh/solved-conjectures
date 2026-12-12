import ParikhBasic

namespace ParikhDistance

open Letter

theorem form_length (u : ℕ) :
    (form u (2*u+5) 1 2).length = 4*u+14 ∧
    (form u (2*u+5) 2 1).length = 4*u+14 := by
  simp [form, run]
  omega

private theorem ham_run {x y : Letter} (h : x ≠ y) (n : ℕ) (v w : Word) :
    ham (List.replicate n x ++ v) (List.replicate n y ++ w) = n + ham v w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append, ham,
      ite_eq_right h, ih]
    omega

theorem far (u : ℕ) (hu : 1 ≤ u) :
    ham (form u (2*u+5) 1 2) (form u (2*u+5) 2 1) = 4*u+8 := by
  obtain _ | t := u
  · omega
  -- Split off fixed letters to align three differing blocks of lengths t, 2t, t.
  have hb (m n : ℕ) : run b (m+n) = run b n ++ run b m := by
    rw [Nat.add_comm]
    exact List.replicate_add ..
  have hc (m n : ℕ) : run c (m+n) = run c m ++ run c n :=
    List.replicate_add ..
  have h₁ : 2*(t+1)+5 - (t+1+2) = t+4 := by omega
  have h₂ : 2*(t+1)+5 - (t+1+2)*2 = 1 := by omega
  have h₃ : (t+1)*2 = 2*t+2 := by omega
  simp only [form, Nat.mul_one, h₁, h₂, h₃, hb, hc, List.append_assoc]
  simp [run, List.replicate_succ, ham, ham_run (show b ≠ c by decide),
    ham_run (show c ≠ b by decide)]
  omega

end ParikhDistance
