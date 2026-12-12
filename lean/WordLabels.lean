import WordDefs
import Mathlib.Tactic.Linarith

namespace WordsLower

/-- Even positions carry an index modulo M. Odd positions carry a recursively
    copied index with the parity bit flipped. -/
def label (M n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 % M else
    let r := label M (n/2)
    if r < M then r+M else r-M
termination_by n
decreasing_by omega

theorem label_even (M n : ℕ) : label M (2*n) = n%M := by
  rw [label, ite_eq_left (by omega), show 2*n/2=n by omega]

def flip (M r : ℕ) := if r < M then r+M else r-M

theorem label_odd (M n : ℕ) : label M (2*n+1) = flip M (label M n) := by
  rw [label, ite_eq_right (by omega), show (2*n+1)/2=n by omega]; rfl

theorem label_lt {M : ℕ} (hm : 0 < M) (n : ℕ) : label M n < 2*M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [label]
    split
    · have := Nat.mod_lt (n/2) hm
      omega
    · have := ih (n/2) (by omega)
      dsimp
      split <;> omega

private theorem odd_obstruction {M s p m : ℕ} (hm : 0 < M) (hl : 4 ≤ m)
    (h : Match (label M) s p m) : p%2 = 0 := by
  by_contra bad
  let i := (5-s%4)%4
  have e : s+i=2*(2*((s+i)/4))+1 := by unfold i; omega
  have e' : s+p+i=2*((s+p+i)/2) := by unfold i; omega
  have t := h i (by unfold i; omega)
  rw [e,e',label_even, label_odd, label_even] at t
  unfold flip at t
  have u := Nat.mod_lt ((s+i)/4) hm
  have v := Nat.mod_lt ((s+p+i)/2) hm
  rw [ite_eq_left u] at t
  omega

private theorem match_halve {M s q m : ℕ} (hm : 0 < M)
    (h : Match (label M) s (2*q) m) :
    Match (label M) (s/2) q (m/2) := by
  intro i hi
  let j := 2*(s/2+i)+1-s
  have t := h j (by unfold j; omega)
  rw [show s+j=2*(s/2+i)+1 by unfold j; omega,
      show s+2*q+j=2*(s/2+q+i)+1 by unfold j; omega, label_odd, label_odd] at t
  have a := label_lt hm (s/2+i)
  have b := label_lt hm (s/2+q+i)
  unfold flip at t
  split_ifs at t <;> omega

private theorem separated {M s q m : ℕ} (_hm : 0 < M) (hq : 0 < q) (hl : 4 ≤ m)
    (h : Match (label M) s (2*q) m) : M ≤ q := by
  let a := (s+1)/2
  have t := h (2*a-s) (by unfold a; omega)
  rw [show s+(2*a-s)=2*a by unfold a; omega,
    show s+2*q+(2*a-s)=2*(a+q) by unfold a; omega,label_even,label_even] at t
  have u := Nat.div_add_mod a M
  have v := Nat.div_add_mod (a+q) M
  have l : a/M < (a+q)/M := by
    by_contra bad
    have := Nat.mul_le_mul_left M (Nat.le_of_not_gt bad)
    omega
  have w := Nat.mul_le_mul_left M (show a/M+1 ≤ (a+q)/M from l)
  rw [Nat.mul_add, Nat.mul_one] at w
  omega

theorem label_bound {M s p m : ℕ} (hm : 0 < M) (hp : 0 < p) (hl : 4 ≤ m)
    (h : Match (label M) s p m) : M*(m+1) ≤ 8*p := by
  induction p using Nat.strong_induction_on generalizing s m with
  | h p ih =>
    have parity := odd_obstruction hm hl h
    let q := p/2
    have ep : p=2*q := by unfold q; omega
    rw [ep] at h
    have hq : 0 < q := by omega
    have sep := separated hm hq hl h
    by_cases e : 4 ≤ m/2
    · have t := ih q (by omega) hq e (match_halve hm h)
      have u := Nat.mul_le_mul_left M (show m+1 ≤ 2*(m/2+1) by omega)
      rw [Nat.mul_left_comm M 2 (m/2+1)] at u
      omega
    · have u := Nat.mul_le_mul_left M (show m+1 ≤ 8 by omega)
      rw [Nat.mul_comm M 8] at u
      omega

end WordsLower
