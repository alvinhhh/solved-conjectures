import SixGallaiBase

/-! The numerical comparisons that turn the cut and four-block estimates
into the sharp parity-sensitive upper bound. -/
namespace SixGallai

/-- Unrestricted bound. Only indices at least two are used for arbitrary graphs. -/
def Q (n : ℕ) : ℕ := bound n n

theorem Q_formula (n : ℕ) : Q n = B n + if n % 2 = 0 then 0 else n - 2 := by
  simp [Q, bound]

theorem bound_le_Q (n d : ℕ) : bound n d ≤ Q n := by
  rw [Q_formula, bound]
  split <;> omega

theorem B_le_bound (n d : ℕ) : B n ≤ bound n d := Nat.le_add_right _ _

theorem B_mono {a b : ℕ} (h : a ≤ b) : B a ≤ B b := by
  induction h with
  | refl => exact le_refl _
  | step h ih =>
    exact ih.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (B_double _))

theorem B_linear {m : ℕ} (hm : 2 ≤ m) : 2 * m < B m := by
  induction m, hm using Nat.le_induction with
  | base => rw [B_step 0, B_zero]; decide
  | succ m hm ih => have := B_double m; omega

theorem B_next_even {n : ℕ} (even : n % 2 = 0) : B (n + 1) = 2 * B n := by
  obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by omega⟩
  rw [B_odd, B_even]

/-- For an even total palette, even two one-vertex losses leave strict slack. -/
theorem even_cut {t : ℕ} (ht : 4 ≤ t) (even : t % 2 = 0) :
    2 * Q (t - 1) + 2 < B t := by
  have h1 : t - 1 = t - 2 + 1 := by omega
  have ht' : t = t - 2 + 2 := by omega
  have e : (t - 2) % 2 = 0 := by omega
  have odd : (t - 1) % 2 ≠ 0 := by omega
  have base : B t = 5 * B (t - 2) := by
    exact (congrArg B ht').trans (B_step _)
  have prev : B (t - 1) = 2 * B (t - 2) :=
    (congrArg B h1).trans (B_next_even e)
  have := B_linear (m := t - 2) (by omega)
  rw [Q_formula]
  split <;> omega

/-- For an odd total palette there is no slack before adding triangle colours. -/
theorem odd_cut {t : ℕ} (odd : t % 2 ≠ 0) : 2 * Q (t - 1) = B t := by
  have e : (t - 1) % 2 = 0 := by omega
  have b := B_next_even e
  rw [show t - 1 + 1 = t by omega] at b
  simp [Q_formula, e, b]

/-- Four blocks, with two side-cover costs, are strictly below the even baseline. -/
theorem four_cost {n : ℕ} (hn : 2 ≤ n) :
    4 * Q n + 2 * B (n / 2) < B (n + 2) := by
  by_cases h2 : n = 2
  · subst n
    decide
  by_cases h3 : n = 3
  · subst n
    decide
  have big : 2 ≤ n - 2 := by omega
  have half := B_mono (a := n / 2) (b := n - 2) (by omega)
  have prev := B_linear big
  have base := B_step (n - 2)
  rw [show n - 2 + 2 = n by omega] at base
  rw [Q_formula, B_step]
  split <;> omega

/-- The sharp bound has room for one vertex whenever a triangle colour is allowed. -/
theorem one_extra {t d : ℕ} (ht : 3 ≤ t) (odd : t % 2 ≠ 0) (pos : 1 ≤ d) :
    B t + 1 ≤ bound t d := by
  rw [bound]
  split <;> omega

theorem two_extra {t d : ℕ} (ht : 5 ≤ t) (odd : t % 2 ≠ 0) (two : 2 ≤ d) :
    B t + 2 ≤ bound t d := by
  rw [bound]
  split <;> omega

theorem three_bound {d : ℕ} (pos : 1 ≤ d) : 11 ≤ bound 3 d := by
  have h := one_extra (t := 3) (by decide) (by decide) pos
  exact (show 11 ≤ B 3 + 1 by decide).trans h

end SixGallai

#print axioms SixGallai.Q
#print axioms SixGallai.Q_formula
#print axioms SixGallai.bound_le_Q
#print axioms SixGallai.B_le_bound
#print axioms SixGallai.B_mono
#print axioms SixGallai.B_linear
#print axioms SixGallai.B_next_even
#print axioms SixGallai.even_cut
#print axioms SixGallai.odd_cut
#print axioms SixGallai.four_cost
#print axioms SixGallai.one_extra
#print axioms SixGallai.two_extra
#print axioms SixGallai.three_bound
