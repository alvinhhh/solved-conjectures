import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Sharp rounding in pairwise maximin share bounds

Here c = k - 1. The arguments use the strict inequality 2q < c*r + 1
to avoid any rounding convention at an integer. The combinatorial
transfer arguments for matroids are separate.
-/
noncomputable section
namespace MnwTies

/-- Upper bound on the quotient of a feasible integer by its denominator. -/
def Majorizes (c D : ℝ) : Prop :=
  ∀ r q : ℤ, 0 < r → 2 * (q : ℝ) < c * r + 1 → (q : ℝ) ≤ D * r

/-- The fractional part after subtracting an even integer.
    The parameter a is the floor of 1/f. -/
theorem residual {a r q : ℤ} {f : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hf : f < 2) (hu : a * f ≤ 1) (hq : 2 * (q : ℝ) < f * r + 1) :
    (a + 1) * q ≤ r := by
  have rr : 0 < (r : ℝ) := by exact_mod_cast hr
  by_cases h : a = 0
  · have h1 : (2 : ℝ) * q < 2 * r + 1 := by
      linarith [mul_lt_mul_of_pos_right hf rr]
    have h2 : 2 * q < 2 * r + 1 := by exact_mod_cast h1
    subst a
    omega
  have aa : 1 ≤ a := by omega
  by_cases hq' : 0 < q
  · have ap : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have h1 : (2 : ℝ) * q * a < r + a := by
      linarith [mul_lt_mul_of_pos_right hq ap, mul_le_mul_of_nonneg_right hu rr.le]
    have h2 : 2 * q * a < r + a := by exact_mod_cast h1
    have h3 : 0 ≤ (q - 1) * (a - 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) hr.le

/-- The upper bound and an attaining integer pair for 0 < f < 2. -/
theorem exact_step {a j : ℤ} {f D : ℝ} (ha : 0 ≤ a) (hf : f < 2)
    (hu : a * f ≤ 1) (hl : 1 < ((a : ℝ) + 1) * f)
    (hD : ((a : ℝ) + 1) * (D - j) = 1) :
    Majorizes (2 * j + f) D ∧
      ∃ r q : ℤ, 0 < r ∧ 2 * (q : ℝ) < (2 * j + f) * r + 1 ∧ (q : ℝ) = D * r := by
  have aa : (0 : ℝ) ≤ a := by exact_mod_cast ha
  constructor
  · intro r q hr h
    have hh : 2 * ((↑(q - j * r) : ℝ)) < f * r + 1 := by
      push_cast
      linarith
    have h1 := residual ha hr hf hu hh
    have h2 : ((a : ℝ) + 1) * (q - (j : ℝ) * r) ≤ r := by exact_mod_cast h1
    apply le_of_mul_le_mul_left _ (show 0 < (a : ℝ) + 1 by linarith)
    linarith [congrArg (fun x : ℝ => x * r) hD]
  · refine ⟨a+1, j*(a+1)+1, by omega, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith

/-- Even c has no residual term. -/
theorem even_step (j : ℤ) : Majorizes (2 * j) j ∧
    2 * (j : ℝ) < 2 * j * 1 + 1 := by
  refine ⟨?_, by linarith⟩
  intro r q _ h
  have h1 : 2 * q < 2 * j * r + 1 := by exact_mod_cast h
  have h2 : q ≤ j * r := by linarith
  exact_mod_cast h2

/-- For a part of the proposed split, t is the original rank, s the
    excess, z the outside count, e the size change, h = t - 2z. -/
def slack (c : ℝ) (e h : ℤ) : ℝ := 2 * (e : ℝ) - c * h

/-- Arithmetic consequences of both rank upper bounds on a violating part. -/
theorem split_bound {k D t s z u : ℝ} {e h : ℤ} (hk : 1 < k)
    (hd : k - 1 ≤ 2 * D) (ht : 0 ≤ t) (hs : 0 ≤ s) (hz : 0 ≤ z) (hh : (h : ℝ) = t - 2*z)
    (hc : u ≤ t+s+e + (k-1)*(t+z)) (hm : u ≤ k*(t+s+e))
    (bad : (k + D)*(k*t+s) < k*u) :
    2*D*s < k * slack (k-1) e h ∧ D*t - (k-1)*s < k*e ∧ D*h < (e : ℝ) := by
  have kp : 0 < k := by linarith
  have ds : 0 ≤ D*s := mul_nonneg (by linarith) hs
  have zz := mul_nonneg (show 0 ≤ 2*D - (k-1) by linarith) hz
  have zz' := mul_nonneg kp.le zz
  have h1 := mul_le_mul_of_nonneg_left hc kp.le
  have h2 := mul_le_mul_of_nonneg_left hm kp.le
  refine ⟨?_, ?_, ?_⟩
  · unfold slack
    rw [hh]
    linarith [mul_nonneg (mul_nonneg kp.le (show 0 ≤ 2*D - (k-1) by linarith)) ht]
  · apply lt_of_mul_lt_mul_left _ kp.le
    linarith
  · rw [hh]
    apply lt_of_mul_lt_mul_left _ kp.le
    linarith

/-- A small slack has negative h and zero excess change. -/
theorem small_slack {k D t s : ℝ} {e h : ℤ}
    (hk : 1 < k) (hd : k - 1 ≤ 2 * D) (hr : Majorizes (k-1) D)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (bound : 2*D*s < k * slack (k-1) e h)
    (size : D*t - (k-1)*s < k*e) (step : D*h < (e : ℝ))
    (low : slack (k-1) e h ≤ 1) (side : slack (k-1) e h < 1 ∨ h ≤ 0) :
    h < 0 ∧ e = 0 ∧ 0 < s ∧ k - 1 ≤ slack (k-1) e h ∧ s < k / (k-1) := by
  have kp : 0 < k := by linarith
  have hn : h < 0 := by
    by_contra! hh
    rcases eq_or_lt_of_le hh with hh | hh
    · subst h
      have eh : 0 < (e : ℝ) := by simpa using step
      have ei : 0 < e := by exact_mod_cast eh
      have er : 1 ≤ (e : ℝ) := by exact_mod_cast (show 1 ≤ e by omega)
      unfold slack at low
      simp at low
      linarith
    · have strict := side.resolve_right (not_le_of_gt hh)
      unfold slack at strict
      exact (not_le_of_gt step) (hr h e hh (by linarith))
  have hh : (h : ℝ) ≤ -1 := by exact_mod_cast (show h ≤ -1 by omega)
  have sk : (k-1)*s < k := by
    linarith [mul_le_mul_of_nonneg_right hd hs, mul_le_mul_of_nonneg_left low kp.le]
  have dt : 0 ≤ D*t := mul_nonneg (by linarith) ht
  have eq : e = 0 := by
    by_cases he : e < 0
    · have he' : (e : ℝ) ≤ -1 := by exact_mod_cast (show e ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_left he' kp.le]
    · by_contra hne
      have ep : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
      unfold slack at low
      linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ k-1 by linarith)]
  subst e
  have sp : 0 < s := by
    by_contra! hn'
    have : s = 0 := le_antisymm hn' hs
    simp [this] at size
    linarith
  refine ⟨hn, rfl, sp, ?_, (lt_div_iff₀ (by linarith : 0 < k - 1)).2 ?_⟩
  · unfold slack
    push_cast
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ k-1 by linarith)]
  · linarith

/-- The three conclusions of split_bound for a single part. -/
def Part (k D t s : ℝ) (e h : ℤ) : Prop :=
  2*D*s < k * slack (k-1) e h ∧ D*t - (k-1)*s < k*e ∧ D*h < (e : ℝ)

/-- If the other bundle meets the closure, every violating split
    saturates the transfer bound. This includes 1 < k < 2. -/
theorem tight_pair {k D t s x y : ℝ} {e₁ e₂ h₁ h₂ : ℤ}
    (hk : 1 < k) (hd : k - 1 ≤ 2 * D) (hr : Majorizes (k-1) D)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hy : 1 ≤ y)
    (p : Part k D t s e₁ h₁) (q : Part k D t s e₂ h₂)
    (goods : (e₁ : ℝ) + e₂ = x+y-t-s)
    (outside : (h₁ : ℝ) + h₂ = 2*(t-x))
    (one : k*x + y ≤ k*t+s+1)
    (swap : 0 < s → 0 < x → k*x + y ≤ k*t+s+(k-1))
    (empty : x ≤ 0 → 0 ≤ h₁ ∧ 0 ≤ h₂) :
    k*x + y = k*t+s+1 ∧ slack (k-1) e₁ h₁ = 1 ∧ slack (k-1) e₂ h₂ = 1 ∧
    (2 ≤ k → s < 2) ∧ (0 < s → 0 < x → 2 ≤ k) := by
  have total : slack (k-1) e₁ h₁ + slack (k-1) e₂ h₂ = 2*(k*x+y-(k*t+s)) := by
    unfold slack
    linarith [congrArg (fun r : ℝ => r*(k-1)) outside]
  have cp : 0 < k-1 := by linarith
  have low (e h : ℤ) (hp : Part k D t s e h) (hl : slack (k-1) e h < 1) :
      h < 0 ∧ e = 0 ∧ 0 < s ∧ k - 1 ≤ slack (k-1) e h := by
    obtain ⟨a,b,c,d,_⟩ := small_slack hk hd hr ht hs hp.1 hp.2.1 hp.2.2 hl.le (.inl hl)
    exact ⟨a,b,c,d⟩
  have both : 1 ≤ slack (k-1) e₁ h₁ ∧ 1 ≤ slack (k-1) e₂ h₂ := by
    by_contra! h
    have alt : slack (k-1) e₁ h₁ < 1 ∨ slack (k-1) e₂ h₂ < 1 := by
      by_cases a : 1 ≤ slack (k-1) e₁ h₁
      · exact Or.inr (h a)
      · exact Or.inl (not_le.mp a)
    have info : 0 < s ∧ 0 < x ∧ k < 2 := by
      rcases alt with a | a
      · obtain ⟨n,_,sp,b⟩ := low _ _ p a
        exact ⟨sp, lt_of_not_ge (fun z => (not_le_of_gt n) (empty z).1), by linarith⟩
      · obtain ⟨n,_,sp,b⟩ := low _ _ q a
        exact ⟨sp, lt_of_not_ge (fun z => (not_le_of_gt n) (empty z).2), by linarith⟩
    have cap := swap info.1 info.2.1
    have lb (e h : ℤ) (hp : Part k D t s e h) : k-1 ≤ slack (k-1) e h := by
      rcases lt_or_ge (slack (k-1) e h) 1 with a | a
      · exact (low _ _ hp a).2.2.2
      · linarith [info.2.2]
    have f := lb _ _ p
    have g := lb _ _ q
    have a : slack (k-1) e₁ h₁ = k-1 := by linarith
    obtain ⟨n₁,r₁,_,_⟩ := low _ _ p (by linarith [info.2.2])
    obtain ⟨n₂,r₂,_,_⟩ := low _ _ q (by linarith [info.2.2])
    have hn₁ : (h₁ : ℝ) ≤ -1 := by exact_mod_cast (show h₁ ≤ -1 by omega)
    have hn₂ : (h₂ : ℝ) ≤ -1 := by exact_mod_cast (show h₂ ≤ -1 by omega)
    rw [r₁,r₂] at goods
    push_cast at goods
    have s2 : 2 ≤ s := by linarith
    have high := p.1
    rw [a] at high
    linarith [mul_le_mul_of_nonneg_right hd hs, mul_lt_mul_of_pos_right
      (lt_of_lt_of_le info.2.2 s2) cp]
  obtain ⟨p1,q1⟩ := both
  have eq : slack (k-1) e₁ h₁ = 1 := by linarith
  refine ⟨by linarith, eq, by linarith, ?_, ?_⟩
  · intro k2
    have high := p.1
    rw [eq] at high
    by_contra! s2
    linarith [mul_le_mul_of_nonneg_right hd hs, mul_le_mul_of_nonneg_right s2 cp.le]
  · intro sp xp
    linarith [swap sp xp]

/-- In the remaining boundary case x=t and s=1 a nonpositive h
    leaves only k=2 and (for positive integer rank) t=1. -/
theorem exceptional {k D t : ℝ} {e h : ℤ} (hk : 2 ≤ k)
    (hd : k - 1 ≤ 2 * D) (hr : Majorizes (k-1) D) (ht : 0 ≤ t)
    (p : Part k D t 1 e h) (hn : h ≤ 0) (eq : slack (k-1) e h = 1) :
    k = 2 ∧ t < 2 := by
  obtain ⟨_,he,_,c,_⟩ := small_slack (by linarith : 1 < k) hd hr ht
    zero_le_one p.1 p.2.1 p.2.2 eq.le (.inr hn)
  have size := p.2.1
  rw [he] at size
  push_cast at size
  have kk : k = 2 := by linarith
  subst k
  exact ⟨rfl, by linarith [mul_le_mul_of_nonneg_right hd ht]⟩

/-- The transfer comparison used after exchanging any one basis member. -/
theorem deficit {k v u q : ℝ} (h : (v+k)*(u-q) ≤ v*u) :
    k*u ≤ (v+k)*q := by
  linarith

end MnwTies

#print axioms MnwTies.Majorizes
#print axioms MnwTies.residual
#print axioms MnwTies.exact_step
#print axioms MnwTies.even_step
#print axioms MnwTies.slack
#print axioms MnwTies.split_bound
#print axioms MnwTies.small_slack
#print axioms MnwTies.Part
#print axioms MnwTies.tight_pair
#print axioms MnwTies.exceptional
#print axioms MnwTies.deficit
