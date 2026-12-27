import KMArc
import Mathlib.Tactic.FieldSimp

/-!
# Exact bisection and the endpoint test

The algorithm bisects the potential rather than walking through all the
individual floor changes. Even an interval of zero integral suffices.
-/

namespace IntegerRounding

open Finset

/-- Retain the left half in case of a tie. -/
noncomputable def half (G : ℝ → ℝ) (s r : ℝ) : ℝ × ℝ :=
  if G s ≤ G ((s+r)/2) then (s,(s+r)/2) else ((s+r)/2,r)

noncomputable def search (G : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | k+1 =>
    let z := search G a b k
    half G z.1 z.2

theorem search_spec (G : ℝ → ℝ) (a b : ℝ) (hab : a < b) (h : G a ≤ G b)
    (k : ℕ) :
    let z := search G a b k
    a ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b ∧ G z.1 ≤ G z.2 ∧
      z.2-z.1 = (b-a) / 2^k := by
  induction k with
  | zero => simpa [search] using And.intro hab h
  | succ k ih =>
    rw [search]
    obtain ⟨ha,hw,hb,hg,hlen⟩ := ih
    let z := search G a b k
    change a ≤ z.1 at ha
    change z.1 < z.2 at hw
    change z.2 ≤ b at hb
    change G z.1 ≤ G z.2 at hg
    change z.2-z.1 = _ at hlen
    have hh : (b-a)/2^(k+1) = (z.2-z.1)/2 := by
      rw [hlen, pow_succ]
      field_simp
    change a ≤ (half G z.1 z.2).1 ∧ (half G z.1 z.2).1 < (half G z.1 z.2).2 ∧
      (half G z.1 z.2).2 ≤ b ∧ G (half G z.1 z.2).1 ≤ G (half G z.1 z.2).2 ∧
      (half G z.1 z.2).2 - (half G z.1 z.2).1 = (b-a)/2^(k+1)
    simp only [half, hh]
    split
    · exact ⟨ha, by linarith, by linarith, by assumption, by ring⟩
    · exact ⟨by linarith, by linarith, hb, by linarith, by ring⟩

variable {I : Type*} [Fintype I]

def Clear (w : I → ℝ) (s r : ℝ) : Prop :=
  ∀ i, r*w i ≤ (⌊s*w i⌋ : ℝ) + 1

noncomputable def gain (w : I → ℝ) (s : ℝ) : ℝ :=
  s - ∑ i, (s*w i - ⌊s*w i⌋)

private theorem prim_closed {x y : ℝ} (hl : x ≤ y) (hr : y ≤ (⌊x⌋ : ℝ)+1) :
    prim y = ((⌊x⌋ : ℝ)+(y-⌊x⌋)^2)/2 := by
  unfold prim
  rcases hr.eq_or_lt with h|h
  · have he : y = ((⌊x⌋+1 : ℤ) : ℝ) := by push_cast; exact h
    rw [he, Int.floor_intCast]
    push_cast
    ring
  · rw [Int.floor_eq_iff.mpr ⟨(Int.floor_le x).trans hl,h⟩]

theorem clear_identity (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (s r : ℝ) (hs : s ≤ r) (hc : Clear w s r) :
    potential w r - potential w s =
    (r-s)*(gain w s+(r-s)/2*(1-∑ i, w i)) := by
  have each (i : I) :
      prim (r*w i)/w i - prim (s*w i)/w i =
        (r-s)*(s*w i-⌊s*w i⌋)+(r-s)^2/2*w i := by
    have hi : 0 < w i := by linarith [hw i]
    rw [prim_closed (mul_le_mul_of_nonneg_right hs hi.le) (hc i)]
    unfold prim
    field_simp
    ring
  have h := sum_congr (show (univ : Finset I) = univ from rfl) (fun i _ => each i)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  unfold gain potential
  linarith

theorem left_positive (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (hn : 1 < ∑ i, w i) (s r : ℝ) (hs : s < r) (hc : Clear w s r)
    (hg : potential w s ≤ potential w r) : 0 < gain w s := by
  have hid := clear_identity w hw s r hs.le hc
  have hp : 0 ≤ gain w s + (r-s)/2*(1-∑ i, w i) := by
    by_contra! hlt
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hs) hlt
    linarith
  have hneg := mul_neg_of_pos_of_neg (show 0 < (r-s)/2 by linarith)
    (show (1:ℝ)-(∑ i, w i) < 0 by linarith)
  linarith

end IntegerRounding

#print axioms IntegerRounding.search_spec
#print axioms IntegerRounding.clear_identity
#print axioms IntegerRounding.left_positive
