import DescentCouple
import DescentSplit
import DescentStep
import Mathlib.Tactic.Linarith

open Finset
namespace DescentRatio

/-- A strict increase in conditional ascent probability gives a likelihood ratio inequality. -/
theorem odds {u v d e : ℝ} (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (he : 0 < e)
    (h : u / (u+d) < v / (v+e)) : u / d < v / e := by
  apply (div_lt_div_iff₀ hd he).2
  have hh := (div_lt_div_iff₀ (add_pos hu hd) (add_pos hv he)).1 h
  linarith only [hh]


/-- At successive totals, the first count can stay put or increase by one. -/
theorem flip {n : ℕ} {p q f g : ℕ → ℝ} {u v d e : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (he : 0 < e)
    (hp : ∑ i ∈ range (n + 1), p i = 1)
    (hq : ∑ i ∈ range (n + 1), q i = 1)
    (hprefix : ∀ i ≤ n, (∑ l ∈ range i, p l) ≤ (∑ l ∈ range (i + 1), q l) ∧
      (∑ l ∈ range (i + 1), q l) ≤ ∑ l ∈ range (i + 1), p l)
    (hf : ∀ i ≤ n, f i ≤ g i) (hs : ∀ i < n, f i ≤ g (i+1))
    (hstrict : ∃ i ≤ n, 0 < p i ∧ f i < g i ∧ (i < n → f i < g (i+1)))
    (hbefore : u / (u+d) = ∑ i ∈ range (n+1), p i * f i)
    (hafter : v / (v+e) = ∑ i ∈ range (n+1), q i * g i) :
    u / d < v / e := by
  apply odds hu hv hd he
  rw [hbefore, hafter]
  exact DescentCouple.expectation_lt hp hq hprefix hf hs hstrict


/-- Row j counts configurations after j prescribed comparisons change direction. -/
theorem reciprocal_ratios (a : ℕ → ℕ → ℝ) (m r : ℕ)
    (pos : ∀ j ≤ m, ∀ k ≤ r, 0 < a j k)
    (rev : ∀ k ≤ r, a 0 k = a m (r - k))
    (step : ∀ j < m, ∀ k < r,
      a (j+1) k / a j k < a (j+1) (k+1) / a j (k+1)) :
    ∀ k < r, a m k / a m (r-k) ≤ a m (k+1) / a m (r-(k+1)) ∧
      (0 < m → a m k / a m (r-k) < a m (k+1) / a m (r-(k+1))) := by
  intro k hk
  have hz := pos 0 (Nat.zero_le m) k hk.le
  have hw := pos 0 (Nat.zero_le m) (k+1) hk
  have inc : ∀ j ≤ m, a j k / a 0 k ≤ a j (k+1) / a 0 (k+1) ∧
      (0 < j → a j k / a 0 k < a j (k+1) / a 0 (k+1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [div_self hz.ne', div_self hw.ne']
      exact ⟨le_rfl, fun h => False.elim (lt_irrefl _ h)⟩
    | succ j ih =>
      intro hj
      have h := Nat.le_of_succ_le hj
      have hx := pos j h k hk.le
      have hy := pos j h (k+1) hk
      have h1 := mul_lt_mul_of_pos_right (step j hj k hk) (div_pos hx hz)
      have h2 := mul_le_mul_of_nonneg_left (ih h).1
        (div_pos (pos (j+1) hj (k+1) hk) hy).le
      have h3 := h1.trans_le h2
      rw [div_mul_div_cancel₀ hx.ne', div_mul_div_cancel₀ hy.ne'] at h3
      exact ⟨h3.le, fun _ => h3⟩
  rw [← rev k hk.le, ← rev (k+1) hk]
  exact inc m le_rfl


end DescentRatio
