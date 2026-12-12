import ParikhAppend

namespace ParikhDistance

open Letter

private theorem pair_bound (w : Word) : occ [a,b] w ≤ occ [a] w * occ [b] w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    cases x <;> simp [occ_cons, Nat.add_mul, Nat.mul_add] <;> omega

-- If all b's follow the unique a, every bc extends to an abc.
private theorem extend_bc (w : Word) (ha : occ [a] w = 1) (hab : occ [a,b] w = occ [b] w) :
    occ [b,c] w ≤ occ [a,b,c] w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hp := pair_bound w
    cases x with
    | a => simp [occ_cons]
    | b =>
      simp [occ_cons] at ha hab
      rw [ha, Nat.one_mul] at hp
      omega
    | c | d =>
      simp [occ_cons] at ha hab ⊢
      exact ih ha hab

theorem prefix_gap {u : ℕ} {l r : Word} (h : Target u (2*u+5) (l ++ r)) :
    occ [a,b] l + 1 ≠ 2*u+5 := by
  intro he
  have hab := h.nab
  have hb := h.nb
  rw [app2] at hab
  rw [app1] at hb
  have hl : 1 ≤ occ [a] l := by
    have hp := pair_bound l
    by_cases h0 : occ [a] l = 0
    · rw [h0, Nat.zero_mul] at hp
      omega
    · omega
  have hr : 1 ≤ occ [b] r := by
    have hp := pair_bound r
    by_cases h0 : occ [b] r = 0
    · rw [h0, Nat.mul_zero] at hp hab
      omega
    · omega
  have h₁ := Nat.mul_le_mul_left (occ [a] l) hr
  have h₂ := Nat.mul_le_mul_right (occ [b] r) hl
  rw [Nat.mul_one] at h₁
  rw [Nat.one_mul] at h₂
  have ha : occ [a] l = 1 := by omega
  have heq : occ [a,b] l = occ [b] l := by omega
  have hbc := extend_bc l ha heq
  have hlt : occ [a,b,c] (l ++ r) < occ [b,c] (l ++ r) := by
    have h₃ := h.nabc
    have h₄ := h.nbc
    rw [show 2*(u+1)*(u+2) = 2*(u+1)*(u+1) + 2*(u+1) by ring] at h₃
    omega
  rw [app3, app2 b c, ha, Nat.one_mul, heq] at hlt
  omega

end ParikhDistance
