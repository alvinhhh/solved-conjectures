import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced two-phase Borda drafts

The independent set has size `q` and its complement comes first in the
initial order. The two directions of an edge therefore have different
guaranteed suffix scores. All subtractions in the defect bounds are real.
-/

noncomputable section

namespace DraftGap

/-- Squared constant for permutation rounds. -/
def roundSq (n : ℝ) : ℝ := 2 * (n - 2) * (n + 1) / (n * (n + 2))

/-- Squared constant for the balanced two-phase construction. -/
def gapSq (n q : ℝ) : ℝ :=
  2 * (n - 2) * (n + 1) / (n ^ 2 + (n + 2) * q)

/-- Fraction of the prefix played in the initial order before reversal. -/
def fraction (n q : ℝ) : ℝ := (1 + q * gapSq n q / 2) / n

/-- The least even integer at least the square-root target. -/
def budget (d : ℝ) (T : ℕ) : ℕ := 2 * ⌈Real.sqrt (d * T) / 2⌉₊

/-- Number of rounds in the initial order. -/
def cut (n q : ℝ) (K : ℕ) : ℕ := ⌊fraction n q * K⌋₊

variable {n q : ℝ}

/-- The denominator improves by at least four, including at `q = 2`. -/
theorem denominator_gap (hn : 3 ≤ n) (hq : 2 ≤ q) :
    n * (n + 2) + 4 ≤ n ^ 2 + (n + 2) * q := by
  nlinarith [mul_nonneg (show 0 ≤ n + 2 by linarith) (sub_nonneg.mpr hq)]

theorem strict_improvement (hn : 3 ≤ n) (hq : 2 ≤ q) :
    0 < gapSq n q ∧ gapSq n q < roundSq n ∧ roundSq n < 2 ∧
      Real.sqrt (gapSq n q) < Real.sqrt (roundSq n) := by
  have hn0 : 0 < n := by linarith
  have hp : 0 < 2 * (n - 2) * (n + 1) := by
    have : 0 < n - 2 := by linarith
    positivity
  have hb : 0 < n * (n + 2) := by positivity
  have hd : n * (n + 2) < n ^ 2 + (n + 2) * q := by
    linarith [denominator_gap hn hq]
  have hpos : 0 < gapSq n q := div_pos hp (hb.trans hd)
  have hlt : gapSq n q < roundSq n := div_lt_div_of_pos_left hp hb hd
  have ht : roundSq n < 2 := by
    rw [roundSq, div_lt_iff₀ hb]
    nlinarith
  exact ⟨hpos, hlt, ht, Real.sqrt_lt_sqrt hpos.le hlt⟩

theorem fraction_range (hn : 3 ≤ n) (hq : 2 ≤ q) (hqn : q + 1 ≤ n) :
    0 < fraction n q ∧ fraction n q < 1 := by
  have hn0 : 0 < n := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨hd, hd', hc, _⟩ := strict_improvement hn hq
  unfold fraction
  refine ⟨by positivity, (div_lt_iff₀ hn0).mpr ?_⟩
  linarith [mul_lt_mul_of_pos_left (hd'.trans hc) hq0]

/-- The same switch fraction solves the two directional balance equations. -/
theorem balance (hn : 3 ≤ n) (hq : 2 ≤ q) :
    n - 1 - 2 * fraction n q = (n + q) * gapSq n q / 2 ∧
      n * fraction n q - 1 = q * gapSq n q / 2 := by
  have hn0 : 0 < n := by linarith
  have hq0 : 0 < q := by linarith
  have hp : 0 < n ^ 2 + (n + 2) * q := by positivity
  unfold fraction gapSq
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem cut_rounding (hn : 3 ≤ n) (hq : 2 ≤ q) (hqn : q + 1 ≤ n) (K : ℕ) :
    (cut n q K : ℝ) ≤ fraction n q * K ∧
      fraction n q * K < (cut n q K : ℝ) + 1 ∧ cut n q K ≤ K := by
  obtain ⟨hx, hx'⟩ := fraction_range hn hq hqn
  have hK : 0 ≤ (K : ℝ) := by positivity
  exact ⟨Nat.floor_le (mul_nonneg hx.le hK), Nat.lt_floor_add_one _,
    Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hx'.le hK)⟩

theorem budget_rounding {d : ℝ} (hd : 0 ≤ d) (T : ℕ) :
    Even (budget d T) ∧ Real.sqrt (d * T) ≤ (budget d T : ℝ) ∧
      (budget d T : ℝ) < Real.sqrt (d * T) + 2 ∧ d * T ≤ (budget d T : ℝ) ^ 2 := by
  have h0 := Real.sqrt_nonneg (d * T)
  have h1 := Nat.le_ceil (Real.sqrt (d * T) / 2)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt (d * T) / 2 by positivity)
  have lo : Real.sqrt (d * T) ≤ (budget d T : ℝ) := by
    unfold budget
    push_cast
    linarith
  have hi : (budget d T : ℝ) < Real.sqrt (d * T) + 2 := by
    unfold budget
    push_cast
    linarith
  refine ⟨⟨⌈Real.sqrt (d * T) / 2⌉₊, two_mul _⟩, lo, hi, ?_⟩
  rw [← Real.sq_sqrt (show 0 ≤ d * T by positivity)]
  exact pow_le_pow_left₀ h0 lo 2

/-- An explicit sufficient threshold for having a nonempty prefix
and a suffix long enough to absorb the switch rounding error. -/
theorem budget_range {d : ℝ} (hd : 0 < d) (hd' : d < 2) {T : ℕ}
    (hT : ⌈16 / d⌉₊ ≤ T) : 4 ≤ budget d T ∧ budget d T < T := by
  obtain ⟨_, hlo, hhi, _⟩ := budget_rounding hd.le T
  have h16 : 16 ≤ d * T := by
    rw [mul_comm, ← div_le_iff₀ hd]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hT)
  have ht : 8 ≤ (T : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hd'.le (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hlo' : (4 : ℝ) ≤ budget d T :=
    (Real.le_sqrt_of_sq_le (by linarith : (4 : ℝ) ^ 2 ≤ d * T)).trans hlo
  have hhalf : Real.sqrt (d * T) ≤ (T : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hd'.le (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hhi' : (budget d T : ℝ) < T := by linarith
  exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩

/-- Suffix score of a vertex in the complement of the independent set. -/
def earlyScore (n q h : ℝ) : ℝ := ((n + q) * h ^ 2 + h) / 2

/-- Suffix score of a vertex in the independent set. -/
def lateScore (q h : ℝ) : ℝ := (q * h ^ 2 + h) / 2

/-- In the forward direction the source is always in the first block. -/
def forward (n q K h a : ℝ) : ℝ := (n - 1) * K - 2 * a - earlyScore n q h

/-- The second endpoint may belong to either block. Use the smaller score. -/
def backward (n q K h a : ℝ) : ℝ := n * a - K - lateScore q h

theorem score_order (hn : 0 ≤ n) (q h : ℝ) : lateScore q h ≤ earlyScore n q h := by
  unfold lateScore earlyScore
  linarith only [mul_nonneg hn (sq_nonneg h)]

/-- Prefix bounds from the number of rounds in which the target comes first
and an upper bound on the last such round, in each direction. -/
theorem prefix_bounds (hn : 3 ≤ n) {K a b₁ b₂ : ℝ} (hb₁ : b₁ ≤ K) (hb₂ : b₂ ≤ a) :
    2 * (K - a) - K + (n - 2) * b₁ ≤ (n - 1) * K - 2 * a ∧
      2 * a - K + (n - 2) * b₂ ≤ n * a - K := by
  have hc : 0 ≤ n - 2 := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hb₁ hc]
  · linarith only [mul_le_mul_of_nonneg_left hb₂ hc]

/-- Rounding the switch loses less than two in the forward direction
and cannot hurt the reverse direction. -/
theorem defect_estimates (hn : 3 ≤ n) (hq : 2 ≤ q) (hqn : q + 1 ≤ n)
    (K : ℕ) (h : ℝ) :
    forward n q K h (cut n q K) < (n + q) * (gapSq n q * K - h ^ 2) / 2 + 2 - h / 2 ∧
      backward n q K h (cut n q K) ≤ q * (gapSq n q * K - h ^ 2) / 2 - h / 2 := by
  obtain ⟨h₁, h₂⟩ := balance hn hq
  obtain ⟨ha, ha', _⟩ := cut_rounding hn hq hqn K
  constructor
  · unfold forward earlyScore
    linarith only [ha', congrArg (fun t : ℝ => t * K) h₁]
  · unfold backward lateScore
    have hn0 : 0 ≤ n := by linarith
    linarith only [mul_le_mul_of_nonneg_left ha hn0, congrArg (fun t : ℝ => t * K) h₂]

/-- Nonpositivity for each direction, for any admissible prefix length
and suffix budget. No parity assumption is needed for these inequalities. -/
theorem directed_nonpos (hn : 3 ≤ n) (hq : 2 ≤ q) (hqn : q + 1 ≤ n)
    {K : ℕ} {h : ℝ} (hh : 4 ≤ h) (hs : gapSq n q * K ≤ h ^ 2) :
    forward n q K h (cut n q K) ≤ 0 ∧ backward n q K h (cut n q K) ≤ 0 := by
  obtain ⟨hf, hb⟩ := defect_estimates hn hq hqn K h
  have hs' := sub_nonpos.mpr hs
  constructor
  · have hp : 0 ≤ n + q := by linarith
    linarith only [hf, hh, mul_nonpos_of_nonneg_of_nonpos hp hs']
  · have hp : 0 ≤ q := by linarith
    linarith only [hb, hh, mul_nonpos_of_nonneg_of_nonpos hp hs']

/-- Apply the directed bounds to an edge ordered by the initial permutation.
Here `F` and `B` are its two prefix contributions, and `D` is the suffix
score of the second endpoint. This also covers two early endpoints. -/
theorem edge_nonpos (hn : 3 ≤ n) (hq : 2 ≤ q) (hqn : q + 1 ≤ n)
    {K : ℕ} {h F B D : ℝ} (hh : 4 ≤ h) (hs : gapSq n q * K ≤ h ^ 2)
    (hf : F ≤ (n - 1) * K - 2 * (cut n q K : ℝ))
    (hb : B ≤ n * (cut n q K : ℝ) - K)
    (hD : D = earlyScore n q h ∨ D = lateScore q h) :
    F - earlyScore n q h ≤ 0 ∧ B - D ≤ 0 := by
  obtain ⟨hf', hb'⟩ := directed_nonpos hn hq hqn hh hs
  have hd : lateScore q h ≤ D := by
    rcases hD with rfl | rfl
    · exact score_order (by linarith) q h
    · exact le_rfl
  exact ⟨(sub_le_sub hf le_rfl).trans hf', (sub_le_sub hb hd).trans hb'⟩

/-- Natural parameters for the balanced word, including the budget, switch,
and both directed bounds at the actual rounded values. -/
theorem balanced_parameters {N Q T : ℕ} (hn : 3 ≤ N) (hq : 2 ≤ Q) (hqn : Q < N)
    (hT : ⌈16 / gapSq N Q⌉₊ ≤ T) :
    let h := budget (gapSq N Q) T
    let K := T - h
    let a := cut N Q K
    Even h ∧ 4 ≤ h ∧ 0 < K ∧ K + h = T ∧ a ≤ K ∧
      (h : ℝ) < Real.sqrt (gapSq N Q * T) + 2 ∧ gapSq N Q * K ≤ (h : ℝ) ^ 2 ∧
      forward N Q K h a ≤ 0 ∧ backward N Q K h a ≤ 0 := by
  have hn' : (3 : ℝ) ≤ N := by exact_mod_cast hn
  have hq' : (2 : ℝ) ≤ Q := by exact_mod_cast hq
  have hqn' : (Q : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hqn
  obtain ⟨hd, hd', hc, _⟩ := strict_improvement hn' hq'
  obtain ⟨hev, _, hhi, hsq⟩ := budget_rounding hd.le T
  obtain ⟨hh, hlt⟩ := budget_range hd (hd'.trans hc) hT
  let h := budget (gapSq N Q) T
  let K := T - h
  have hk : (K : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T h
  have hs : gapSq N Q * K ≤ (h : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left hk hd.le).trans hsq
  exact ⟨hev, hh, Nat.sub_pos_of_lt hlt, Nat.sub_add_cancel hlt.le,
    (cut_rounding hn' hq' hqn' K).2.2, hhi, hs,
    directed_nonpos hn' hq' hqn' (by exact_mod_cast hh) hs⟩

/-- A block of `k` pairs of a width-`w` order and its reverse, with
`s` turns after the block. Pairs are indexed from the end, starting at zero.
In pair `t` the one-based position `r t` may vary with the order. -/
def pairedScore (w s : ℝ) (k : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range k,
    ((s + 2 * w * t + r t) + (s + 2 * w * t + (2 * w + 1 - r t)))

/-- Rank cancels within each pair, so no assumption on the ranks is needed. -/
theorem paired_score (w s : ℝ) (k : ℕ) (r : ℕ → ℝ) :
    pairedScore w s k r = (k : ℝ) * (2 * s + 2 * w * k + 1) := by
  unfold pairedScore
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The complement block has width `n-q` with `qh` turns still to come.
The independent set block has width `q` and ends the word. -/
theorem suffix_scores (n q : ℝ) (k : ℕ) (r : ℕ → ℝ) :
    pairedScore (n - q) (q * (2 * k : ℝ)) k r = earlyScore n q (2 * k) ∧
      pairedScore q 0 k r = lateScore q (2 * k) := by
  rw [paired_score, paired_score, earlyScore, lateScore]
  constructor <;> ring

/-- The endpoint terms in a round sum to `e`, either -1 or 1.
The other terms are the suffix maxima at the `N-2` remaining turns. -/
def segment (N len : ℕ) (e : ℝ) (u : ℕ → ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range len, (e + ∑ j ∈ Finset.range (N - 2), u t j)

/-- A pointwise cap on the non-endpoint terms in a segment. -/
def capped (N len : ℕ) (u : ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ t ∈ Finset.range len, ∀ j ∈ Finset.range (N - 2), u t j ≤ c

theorem segment_bound {N len : ℕ} (hn : 2 ≤ N) {u : ℕ → ℕ → ℝ} {c : ℝ}
    (hu : capped N len u c) (e : ℝ) :
    segment N len e u ≤ (len : ℝ) * (e + ((N : ℝ) - 2) * c) := by
  calc
    _ ≤ ∑ _t ∈ Finset.range len, (e + ∑ _j ∈ Finset.range (N - 2), c) :=
      Finset.sum_le_sum fun t ht => add_le_add le_rfl (Finset.sum_le_sum (hu t ht))
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_sub hn, mul_add]

/-- Finite-sum version of both prefix estimates. In the reverse direction
the walk never goes above zero after the initial `a` rounds. -/
theorem prefix_sums {N K a : ℕ} (hn : 2 ≤ N) (ha : a ≤ K)
    {f₀ f₁ b₀ b₁ : ℕ → ℕ → ℝ}
    (hf₀ : capped N a f₀ 1) (hf₁ : capped N (K - a) f₁ 1)
    (hb₀ : capped N a b₀ 1) (hb₁ : capped N (K - a) b₁ 0) :
    segment N a (-1) f₀ + segment N (K - a) 1 f₁ ≤ ((N : ℝ) - 1) * K - 2 * a ∧
      segment N a 1 b₀ + segment N (K - a) (-1) b₁ ≤ (N : ℝ) * a - K := by
  constructor
  · refine (add_le_add (segment_bound hn hf₀ (-1)) (segment_bound hn hf₁ 1)).trans ?_
    rw [Nat.cast_sub ha]
    exact le_of_eq (by ring)
  · refine (add_le_add (segment_bound hn hb₀ 1) (segment_bound hn hb₁ (-1))).trans ?_
    rw [Nat.cast_sub ha]
    exact le_of_eq (by ring)

/-- Two directed defects expressed as finite sums, with one reversal.
The second endpoint can be in either suffix block. The hypotheses on
non-endpoint terms are the respective walk maximum bounds. -/
theorem paired_defects {N Q K k : ℕ} (hn : 3 ≤ N) (hq : 2 ≤ Q) (hqn : Q < N)
    (hh : 4 ≤ (2 * k : ℝ)) (hs : gapSq N Q * K ≤ (2 * k : ℝ) ^ 2)
    {f₀ f₁ b₀ b₁ : ℕ → ℕ → ℝ}
    (hf₀ : capped N (cut N Q K) f₀ 1) (hf₁ : capped N (K - cut N Q K) f₁ 1)
    (hb₀ : capped N (cut N Q K) b₀ 1) (hb₁ : capped N (K - cut N Q K) b₁ 0)
    (r s : ℕ → ℝ) {D : ℝ}
    (hD : D = pairedScore ((N : ℝ) - Q) (Q * (2 * k : ℝ)) k s ∨
      D = pairedScore Q 0 k s) :
    let a := cut N Q K
    segment N a (-1) f₀ + segment N (K - a) 1 f₁ -
      pairedScore ((N : ℝ) - Q) (Q * (2 * k : ℝ)) k r ≤ 0 ∧
    segment N a 1 b₀ + segment N (K - a) (-1) b₁ - D ≤ 0 := by
  have hn' : (3 : ℝ) ≤ N := by exact_mod_cast hn
  have hq' : (2 : ℝ) ≤ Q := by exact_mod_cast hq
  have hqn' : (Q : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hqn
  have ha := (cut_rounding hn' hq' hqn' K).2.2
  obtain ⟨hf, hb⟩ := prefix_sums (show 2 ≤ N by omega) ha hf₀ hf₁ hb₀ hb₁
  obtain ⟨he, hl⟩ := suffix_scores N Q k s
  rw [he, hl] at hD
  dsimp only
  rw [(suffix_scores N Q k r).1]
  exact edge_nonpos hn' hq' hqn' hh hs hf hb hD

/-- One extra removal suffices for the numerical bound at an arbitrary
length, provided the padded word has the asserted defect property. -/
theorem padded_budget {d : ℝ} (hd : 0 ≤ d) {N : ℕ} (hn : 0 < N) (m : ℕ) :
    (budget d (m / N) : ℝ) + 1 < Real.sqrt (d * ((m : ℝ) / N)) + 3 := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have ht : ((m / N : ℕ) : ℝ) ≤ (m : ℝ) / N := by
    rw [le_div_iff₀ hn']
    exact_mod_cast Nat.div_mul_le_self m N
  have hu := (budget_rounding hd (m / N)).2.2.1
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht hd)
  linarith only [hu, hs]

open Filter

/-- Passage from an eventual bound on the integer budget to the normalized
limsup. No convergence hypothesis on the sequence is used. -/
theorem normalized_limsup {d : ℝ} (hd : 0 ≤ d) {N : ℕ} (hn : 0 < N)
    (H : ℕ → ℕ) (hH : ∀ᶠ m : ℕ in atTop, H m ≤ budget d (m / N) + 1) :
    limsup (fun m : ℕ => (H m : ℝ) / Real.sqrt ((m : ℝ) / N)) atTop ≤ Real.sqrt d := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hc : IsCoboundedUnder (· ≤ ·) atTop
      (fun m : ℕ => (H m : ℝ) / Real.sqrt ((m : ℝ) / N)) := by
    exact isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun m : ℕ =>
      show (0 : ℝ) ≤ (H m : ℝ) / Real.sqrt ((m : ℝ) / N) by positivity
  rw [← forall_gt_iff_le]
  intro z hz
  obtain ⟨y, hy, hyz⟩ := exists_between hz
  refine lt_of_le_of_lt ?_ hyz
  have he : 0 < y - Real.sqrt d := sub_pos.mpr hy
  let t := 3 / (y - Real.sqrt d)
  have ht : 0 < t := div_pos (by norm_num) he
  apply limsup_le_of_le hc
  apply (hH.and (eventually_ge_atTop ⌈t ^ 2 * N⌉₊)).mono
  intro m hm
  have hs : t ≤ Real.sqrt ((m : ℝ) / N) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hn']
    exact (Nat.le_ceil _).trans (by exact_mod_cast hm.2)
  have h₁ : (H m : ℝ) ≤ (budget d (m / N) : ℝ) + 1 := by exact_mod_cast hm.1
  have h₂ := padded_budget hd hn m
  rw [Real.sqrt_mul hd] at h₂
  have h₃ : 3 ≤ Real.sqrt ((m : ℝ) / N) * (y - Real.sqrt d) :=
    (div_le_iff₀ he).mp hs
  exact (div_le_iff₀ (ht.trans_le hs)).mpr (by linarith only [h₁, h₂, h₃])

/-- Conditional separation for a budget sequence dominated by the
construction, including the allowance for a partial final round. -/
theorem separation {N Q : ℕ} (hn : 3 ≤ N) (hq : 2 ≤ Q) (H : ℕ → ℕ)
    (hH : ∀ᶠ m : ℕ in atTop, H m ≤ budget (gapSq N Q) (m / N) + 1) :
    limsup (fun m : ℕ => (H m : ℝ) / Real.sqrt ((m : ℝ) / N)) atTop ≤
      Real.sqrt (gapSq N Q) ∧ Real.sqrt (gapSq N Q) < Real.sqrt (roundSq N) := by
  obtain ⟨hd, _, _, hlt⟩ := strict_improvement
    (show (3 : ℝ) ≤ N by exact_mod_cast hn) (show (2 : ℝ) ≤ Q by exact_mod_cast hq)
  exact ⟨normalized_limsup hd.le (by omega : 0 < N) H hH, hlt⟩

/-- A turn as seen from one directed edge. -/
inductive Turn where
  | source
  | target
  | other
  deriving DecidableEq

/-- An occurrence of the target is active exactly when at least `h`
further occurrences of that target remain. -/
def stepDelta (h : ℕ) (t : Turn) (rest : List Turn) : ℝ :=
  match t with
  | .source => -1
  | .target => if h ≤ rest.count .target then 1 else 0
  | .other => 0

/-- Peak height including the starting state, defect sum, and final height. -/
structure WalkData where
  peak : ℝ
  defect : ℝ
  finish : ℝ

/-- For a non-endpoint turn use the maximum from the current turn onward.
For an endpoint turn use the height just after that turn. -/
def walk (h : ℕ) : List Turn → ℝ → WalkData
  | [], v => ⟨v, 0, v⟩
  | t :: ts, v =>
    let x := v + stepDelta h t ts
    let u := walk h ts x
    ⟨max v u.peak, (if t = .other then u.peak else x) + u.defect, u.finish⟩

/-- Sum over source occurrences of the number of turns from there to the end,
counting the occurrence itself. -/
def sourceScore : List Turn → ℝ
  | [] => 0
  | t :: ts => (if t = .source then (ts.length : ℝ) + 1 else 0) + sourceScore ts

theorem sourceScore_nonneg (w : List Turn) : 0 ≤ sourceScore w := by
  induction w with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [sourceScore]
    exact add_nonneg (by split <;> positivity) ih

/-- Once all remaining target occurrences are ignored, the walk is
nonincreasing and the exact suffix defect is obtained by chronological scoring. -/
theorem ignored_suffix (h : ℕ) (w : List Turn) (v : ℝ) (hc : w.count .target ≤ h) :
    (walk h w v).peak = v ∧ (walk h w v).defect = (w.length : ℝ) * v - sourceScore w := by
  induction w generalizing v with
  | nil => simp [walk, sourceScore]
  | cons t ts ih =>
    rw [List.count_cons] at hc
    have ht : ts.count .target ≤ h := by omega
    have hd : stepDelta h t ts = if t = .source then (-1 : ℝ) else 0 := by
      cases t with
      | source => rfl
      | other => rfl
      | target =>
        simp at hc
        have hh : ¬ h ≤ ts.count .target := by omega
        simp [stepDelta, hh]
    obtain ⟨hm, hs⟩ := ih (v + stepDelta h t ts) ht
    simp only [walk, hm, hs, sourceScore, List.length_cons, Nat.cast_add, Nat.cast_one, ite_self]
    rw [hd]
    constructor
    · apply max_eq_left
      split <;> linarith
    · split <;> ring

/-- Appending a tail with at most `e` target occurrences and increasing
the budget by `e` cannot increase any step on the old word. -/
theorem step_padding (h e : ℕ) (t : Turn) (ts p : List Turn) (hp : p.count .target ≤ e) :
    stepDelta (h + e) t (ts ++ p) ≤ stepDelta h t ts := by
  cases t with
  | source => exact le_rfl
  | other => exact le_rfl
  | target =>
    simp only [stepDelta, List.count_append]
    split <;> split <;> norm_num
    omega

/-- Padding preserves the peak and defect upper bounds when the old final
height is nonpositive. For a tail of distinct vertices take `e = 1`. -/
theorem padding_mono (h e : ℕ) (w p : List Turn) (hp : p.count .target ≤ e)
    {v v' : ℝ} (hv : v' ≤ v) (hend : (walk h w v).finish ≤ 0) :
    (walk (h + e) (w ++ p) v').peak ≤ (walk h w v).peak ∧
      (walk (h + e) (w ++ p) v').defect ≤ (walk h w v).defect := by
  induction w generalizing v v' with
  | nil =>
    change v ≤ 0 at hend
    obtain ⟨hm, hd⟩ := ignored_suffix (h + e) p v' (by omega)
    simp only [List.nil_append, walk, hm, hd]
    exact ⟨hv, sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) (hv.trans hend)).trans (sourceScore_nonneg p))⟩
  | cons t ts ih =>
    have hx := add_le_add hv (step_padding h e t ts p hp)
    obtain ⟨hm, hd⟩ := ih hx hend
    simp only [List.cons_append, walk]
    refine ⟨max_le_max hv hm, add_le_add ?_ hd⟩
    split
    · exact hm
    · exact hx

end DraftGap
