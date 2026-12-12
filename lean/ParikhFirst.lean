import ParikhAppend
import Mathlib.Tactic.Linarith

/-! The forbidden prefix count forces the first a to precede the first d. -/
namespace ParikhDistance
open Letter

private theorem last_bound (p : Word) (x : Letter) (w : Word) :
    occ (p ++ [x]) w ≤ occ p w * occ [x] w := by
  induction w generalizing p with
  | nil =>
    cases p <;> simp
  | cons z w ih =>
    cases p with
    | nil => simp
    | cons y p =>
      have hle : occ [x] w ≤ occ [x] (z::w) := by rw [occ_cons]; omega
      apply le_trans _ (Nat.mul_le_mul_left _ hle)
      rw [List.cons_append, occ_cons, occ_cons z y p, Nat.add_mul]
      apply Nat.add_le_add (ih (y::p))
      by_cases h : z = y
      · rw [ite_eq_left h, ite_eq_left h]
        exact ih p
      · simp [h]

private theorem absent (p : Word) {x : Letter} {w : Word} (h : occ [x] w = 0) :
    occ (p ++ [x]) w = 0 := by
  have hb := last_bound p x w
  rw [h, Nat.mul_zero] at hb
  exact Nat.eq_zero_of_le_zero hb

private theorem no_d (l r : Word) (h : occ [d] r = 0) :
    occ [a,b,c,d] (l ++ r) = occ [a,b,c,d] l := by
  have h1 : occ [a,b,c,d] r = 0 := absent [a,b,c] h
  have h2 : occ [b,c,d] r = 0 := absent [b,c] h
  have h3 : occ [c,d] r = 0 := absent [c] h
  rw [app4, h1, h2, h3, h]
  simp

private theorem no_c (l r : Word) (h : occ [c] r = 0) :
    occ [a,b,c] (l ++ r) = occ [a,b,c] l := by
  have h1 : occ [a,b,c] r = 0 := absent [a,b] h
  have h2 : occ [b,c] r = 0 := absent [b] h
  rw [app3, h1, h2, h]
  simp

private theorem one_c {w : Word} (hw : occ [c] w = 1) :
    ∃ y z : Word, w = y ++ [c] ++ z ∧ occ [c] y = 0 ∧ occ [c] z = 0 := by
  induction w with
  | nil => simp at hw
  | cons x w ih =>
    rw [occ_cons, occ_nil] at hw
    by_cases he : x = c
    · subst x
      exact ⟨[], w, rfl, rfl, by simp at hw; exact hw⟩
    · rw [ite_eq_right he, Nat.add_zero] at hw
      obtain ⟨y, z, rfl, hy, hz⟩ := ih hw
      exact ⟨x::y, z, rfl, by rw [occ_cons, ite_eq_right he, hy], hz⟩

theorem first_marker {u : ℕ} (s t v : Word) (hs : occ [d] s = 0)
    (ht : occ [d] t = 0) (hv : occ [d] v = 0)
    (h : Target u (2*u+5) (s ++ [d] ++ t ++ [d] ++ v))
    (hgap : ∀ l r : Word, s ++ [d] ++ t ++ [d] ++ v = l ++ r →
      occ [a,b] l + 1 ≠ 2*u+5) : 0 < occ [a] s := by
  by_contra hneg
  have ha : occ [a] s = 0 := Nat.eq_zero_of_not_pos hneg
  have hab : occ [a,b] s = 0 := by
    have h1 : occ [a,b] s ≤ occ [a] s * occ [b] s := last_bound [a] b s
    simpa [ha] using h1
  have habc : occ [a,b,c] s = 0 := by
    have h1 : occ [a,b,c] s ≤ occ [a,b] s * occ [c] s := last_bound [a,b] c s
    simpa [hab] using h1
  have h0 : occ [a,b,c,d] s = 0 := absent [a,b,c] hs
  have hadd (w : Word) :
      occ [a,b,c,d] (w ++ [d]) = occ [a,b,c,d] w + occ [a,b,c] w := by
    rw [app4]
    simp [occ]
  let l := s ++ [d] ++ t ++ [d]
  have he : occ [a,b,c,d] (l ++ v) = occ [a,b,c] l := by
    rw [no_d l v hv]
    unfold l
    rw [hadd, no_d _ _ ht, hadd, h0, habc, no_c _ [d] (by rfl)]
    simp
  have hd := h.nabcd
  rw [he] at hd
  have step : occ [a,b,c] (l ++ v) + 1 = occ [a,b,c] l + (2*u+5) := by
    have h3 : occ [a,b,c] (l ++ v) + 2*(u+1)*(u+2) = (2*u+5)*(2*u+5) := h.nabc
    nlinarith only [hd, h3]
  have hc : occ [c] (l ++ v) = 2*u+5 := h.nc
  rw [app1] at hc
  have big : 2*u+5 < 2 * occ [a,b] l := by
    have hb : occ [a,b,c] l ≤ occ [a,b] l * (2*u+5) :=
      le_trans (last_bound [a,b] c l) (Nat.mul_le_mul_left _ (by omega))
    by_contra hle
    have hmul := Nat.mul_le_mul_right (2*u+5) (Nat.le_of_not_gt hle)
    nlinarith only [hd, hb, hmul, Nat.zero_le u]
  have hv1 : occ [c] v = 1 := by
    by_cases hzero : occ [c] v = 0
    · rw [no_c _ _ hzero] at step
      omega
    by_contra hn
    have hmul := Nat.mul_le_mul_left (occ [a,b] l) (show 2 ≤ occ [c] v by omega)
    rw [app3] at step
    omega
  obtain ⟨y, z, hsplit, hy, hz⟩ := one_c hv1
  have hf : l ++ v = (l ++ y) ++ [c] ++ z := by rw [hsplit]; simp [List.append_assoc]
  rw [hf, no_c _ _ hz, app3 a b c (l ++ y) [c], no_c l y hy] at step
  simp [occ] at step
  exact hgap (l ++ y) ([c] ++ z) (by rw [← List.append_assoc]; exact hf) (by omega)

end ParikhDistance
