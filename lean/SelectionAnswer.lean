import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace CumulativeSelection
open Finset

/-- The score decrease available to a comparison at the preceding step.
All positions are zero based. -/
def dropAt (U : ℕ → ℝ) (a : ℕ) : ℝ := U (a - 1) - U a

/-- Finite summation by parts with the last value kept explicit. -/
theorem prefix_identity (f H : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, f i * H i) =
      (∑ t ∈ range n, (∑ i ∈ range (t + 1), f i) * (H t - H (t+1))) +
        (∑ i ∈ range n, f i) * H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

theorem shift_drop (D H : ℕ → ℝ) (n : ℕ) :
    (∑ a ∈ range n, D a * dropAt H a) + D n * dropAt H n =
      ∑ t ∈ range n, D (t+1) * (H t - H (t+1)) := by
  induction n with
  | zero => simp [dropAt]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp [dropAt]

/-- A prefix surplus pays the next comparison's score decrease. -/
theorem settle {n : ℕ} {L C D H : ℕ → ℝ}
    (tail : H n = 0) (endD : D n = 0)
    (down : ∀ t < n, H (t+1) ≤ H t)
    (budget : ∀ t < n,
      (∑ a ∈ range (t+1), L a) + D (t+1) ≤ ∑ a ∈ range (t+1), C a) :
    (∑ t ∈ range n, L t * H t) +
      (∑ a ∈ range n, D a * dropAt H a) ≤ ∑ a ∈ range n, C a * H a := by
  have shift := shift_drop D H n
  rw [endD, zero_mul, add_zero] at shift
  rw [prefix_identity L H, prefix_identity C H, tail, mul_zero, mul_zero,
    add_zero, add_zero, shift, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (budget t (mem_range.mp ht))
    (sub_nonneg.mpr (down t (mem_range.mp ht)))

/-- A row indexed by its greedy position a is available through a. -/
def cost (W : ℕ → ℕ → ℝ) (a t : ℕ) : ℝ := if t ≤ a then W a t else 0

def load (n : ℕ) (W : ℕ → ℕ → ℝ) (t : ℕ) : ℝ := ∑ a ∈ range n, cost W a t

def spent (W : ℕ → ℕ → ℝ) (a T : ℕ) : ℝ := ∑ t ∈ range T, W a t

theorem cost_prefix (W : ℕ → ℕ → ℝ) (a T : ℕ) :
    ∑ t ∈ range T, cost W a t = spent W a (min T (a+1)) := by
  unfold spent
  symm
  calc
    _ = ∑ t ∈ range (min T (a+1)), cost W a t := by
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.mp ht
      exact (ite_eq_left (by omega : t ≤ a)).symm
    _ = _ := by
      refine sum_subset (range_mono (min_le_left T (a+1))) ?_
      intro t ht hnot
      rw [mem_range] at ht hnot
      exact ite_eq_right (by omega : ¬t ≤ a)

theorem prefix_mono {n : ℕ} {W : ℕ → ℕ → ℝ} {a t T : ℕ}
    (wn : ∀ a < n, ∀ t < n, 0 ≤ W a t)
    (ha : a < n) (ht : t ≤ T) (hT : T ≤ n) :
    spent W a t ≤ spent W a T := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono ht)
  intro i hi _
  exact wn a ha i (lt_of_lt_of_le (mem_range.mp hi) hT)

/-- A comparison saved when the greedy row has already been removed. -/
theorem saved (n T : ℕ) (W : ℕ → ℕ → ℝ) (hT : T ≤ n) :
    (∑ t ∈ range T, load n W t) +
      (∑ a ∈ range T, (spent W a T - spent W a (a+1))) =
        ∑ a ∈ range n, spent W a T := by
  unfold load
  rw [sum_comm]
  have rem : (∑ a ∈ range T, (spent W a T - spent W a (a+1))) =
      ∑ a ∈ range n, (spent W a T - spent W a (min T (a+1))) := by
    calc
      _ = ∑ a ∈ range T, (spent W a T - spent W a (min T (a+1))) := by
        refine sum_congr rfl fun a ha => ?_
        rw [min_eq_right (mem_range.mp ha)]
      _ = _ := by
        refine sum_subset (range_mono hT) ?_
        intro a _ ha
        rw [mem_range] at ha
        rw [min_eq_left (by omega : T ≤ a+1), sub_self]
  rw [rem, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by rw [cost_prefix]; ring

/-- Nominal budget B, reduced by the shortfall at the greedy selection time. -/
def credit (B m i : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (a : ℕ) : ℝ :=
  B a - max (m a - i a - spent W a (a+1)) 0

/-- A later prefix can pay the earlier shortfall with its saved comparisons. -/
theorem row_saving {B m i A A' V : ℝ} (inc : A ≤ A') (cap : min m V ≤ i + A') :
    B - max (m - V) 0 ≤ B - max (m - i - A) 0 + (A' - A) := by
  have h : max (m - i - A) 0 ≤ max (m - V) 0 + (A' - A) := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (sub_nonneg.mpr inc))
    rcases le_total m V with h|h
    · rw [min_eq_left h] at cap
      linarith only [cap, le_max_right (m - V) (0 : ℝ)]
    · rw [min_eq_right h] at cap
      linarith only [cap, le_max_left (m - V) (0 : ℝ)]
  linarith only [h]

theorem prefix_budget {n T : ℕ} {B m i D : ℕ → ℝ} {W : ℕ → ℕ → ℝ} {V : ℝ}
    (hT : T ≤ n) (wn : ∀ a < n, ∀ t < n, 0 ≤ W a t)
    (cap : ∀ a < T, min (m a) V ≤ i a + spent W a T)
    (balance : (∑ a ∈ range n, spent W a T) +
       (∑ a ∈ range T, max (m a - V) 0) + D T ≤ ∑ a ∈ range T, B a) :
    (∑ t ∈ range T, load n W t) + D T ≤ ∑ a ∈ range T, credit B m i W a := by
  have rows : (∑ a ∈ range T, (B a - max (m a - V) 0)) ≤
      ∑ a ∈ range T, (credit B m i W a + (spent W a T - spent W a (a+1))) := by
    refine sum_le_sum fun a ha => ?_
    have ha' := mem_range.mp ha
    exact row_saving (prefix_mono wn (lt_of_lt_of_le ha' hT) ha' hT) (cap a ha')
  rw [sum_sub_distrib, sum_add_distrib] at rows
  linarith only [rows, saved n T W hT, balance]

/-- Sum the comparisons of a row only while that row is available. -/
def paid (n : ℕ) (W : ℕ → ℕ → ℝ) (a : ℕ) (U : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range n, cost W a t * U t

theorem pay_all {n : ℕ} {W U : ℕ → ℕ → ℝ} {H : ℕ → ℝ}
    (wn : ∀ a < n, ∀ t < n, 0 ≤ W a t)
    (win : ∀ a < n, ∀ t ≤ a, U a t ≤ H t) :
    (∑ a ∈ range n, paid n W a (U a)) ≤ ∑ t ∈ range n, load n W t * H t := by
  unfold paid load
  rw [sum_comm]
  refine sum_le_sum fun t ht => ?_
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  unfold cost
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (win a (mem_range.mp ha) t h)
      (wn a (mem_range.mp ha) t (mem_range.mp ht))
  · simp

theorem drops_le {n : ℕ} {U : ℕ → ℕ → ℝ} {D H : ℕ → ℝ}
    (dn : ∀ a < n, 0 ≤ D a)
    (diag : ∀ a < n, U a a = H a)
    (win : ∀ a < n, ∀ t ≤ a, U a t ≤ H t) :
    ∑ a ∈ range n, D a * dropAt (U a) a ≤ ∑ a ∈ range n, D a * dropAt H a := by
  refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (dn a (mem_range.mp ha))
  unfold dropAt
  rw [diag a (mem_range.mp ha)]
  exact sub_le_sub (win a (mem_range.mp ha) _ (Nat.sub_le _ _)) le_rfl

/-- Prefix comparison for arbitrary real rewards, including horizons of zero reward.
Rows are indexed in greedy order, and i a is the benchmark position of row a. -/
theorem compare {n : ℕ} {ρ : ℝ} {P R B m i V D H : ℕ → ℝ} {W U : ℕ → ℕ → ℝ}
    (tail : H n = 0) (endD : D n = 0)
    (wn : ∀ a < n, ∀ t < n, 0 ≤ W a t)
    (dn : ∀ a < n, 0 ≤ D a)
    (diag : ∀ a < n, U a a = H a)
    (down : ∀ t < n, H (t+1) ≤ H t)
    (win : ∀ a < n, ∀ t ≤ a, U a t ≤ H t)
    (cap : ∀ T, 1 ≤ T → T ≤ n → ∀ a < T, min (m a) (V T) ≤ i a + spent W a T)
    (balance : ∀ T, 1 ≤ T → T ≤ n → (∑ a ∈ range n, spent W a T) +
        (∑ a ∈ range T, max (m a - V T) 0) + D T ≤ ∑ a ∈ range T, B a)
    (row : ∀ a < n, P a + credit B m i W a * U a a ≤
      ρ * R a + paid n W a (U a) + D a * dropAt (U a) a) :
    ∑ a ∈ range n, P a ≤ ρ * ∑ a ∈ range n, R a := by
  have budgets : ∀ t < n, (∑ z ∈ range (t+1), load n W z) + D (t+1) ≤
      ∑ a ∈ range (t+1), credit B m i W a := by
    intro t ht
    exact prefix_budget ht wn (cap _ (Nat.succ_pos t) ht) (balance _ (Nat.succ_pos t) ht)
  have rows := sum_le_sum (s := range n) (fun a ha => row a (mem_range.mp ha))
  have d : (∑ a ∈ range n, credit B m i W a * U a a) =
      ∑ a ∈ range n, credit B m i W a * H a :=
    sum_congr rfl fun a ha => by rw [diag a (mem_range.mp ha)]
  rw [sum_add_distrib, d, sum_add_distrib, sum_add_distrib, ← mul_sum] at rows
  linarith only [rows, settle tail endD down budgets, pay_all wn win, drops_le dn diag win]

/-- Nonnegative part of the difference between an endpoint and a position. -/
def part (x i : ℝ) : ℝ := max (x - i) 0

theorem part_nonneg (x i : ℝ) : 0 ≤ part x i := le_max_right _ _

theorem part_mix {x m a i u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    part x i ≤ u * part m i + (1-u) * part a i + part (x-a) (u*(m-a)) := by
  have v := sub_nonneg.mpr hu'
  have A : m - i ≤ part m i := le_max_left _ _
  have B : a - i ≤ part a i := le_max_left _ _
  have C : (x-a)-u*(m-a) ≤ part (x-a) (u*(m-a)) := le_max_left _ _
  refine max_le ?_ (add_nonneg (add_nonneg (mul_nonneg hu (part_nonneg _ _))
    (mul_nonneg v (part_nonneg _ _))) (part_nonneg _ _))
  linarith only [mul_le_mul_of_nonneg_left A hu, mul_le_mul_of_nonneg_left B v, C]

/-- The support argument only needs the one-sided numerical deficit bound. -/
theorem part_deficit {ρ x a m u delta : ℝ} (hr : 1 ≤ ρ)
    (hn : 0 ≤ delta) (hd : ρ * (u*(m-a)-(x-a)) ≤ delta) :
    part (x-a) (u*(m-a)) ≤ ρ*(x-a)-ρ*u*(m-a)+delta := by
  unfold part
  apply max_le
  · rcases le_total 0 (x-a-u*(m-a)) with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr hr) h, hn]
    · linarith only [h, hd]
  · linarith only [hd]

theorem active_row {ρ x a i m u delta A pay : ℝ}
    (hr : 1 ≤ ρ) (ha : a ≤ x) (ham : a ≤ m)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hn : 0 ≤ delta) (hd : ρ*(u*(m-a)-(x-a)) ≤ delta)
    (hA : 0 ≤ A) (left : u*A + (1-u)*part a i ≤ pay) :
    part x i + (ρ * part m a - max (m-i-A) 0) * u ≤
      ρ * part x a + pay + delta := by
  have pax : part x a = x-a := max_eq_left (sub_nonneg.mpr ha)
  have pam : part m a = m-a := max_eq_left (sub_nonneg.mpr ham)
  have Am : 0 ≤ A → part m i ≤ A + max (m-i-A) 0 := by
    intro hA
    refine max_le ?_ (add_nonneg hA (le_max_right _ _))
    linarith only [le_max_left (m-i-A) (0:ℝ)]
  rw [pax,pam]
  linarith only [part_mix (x := x) (m := m) (a := a) (i := i) hu hu',
    part_deficit hr hn hd, mul_le_mul_of_nonneg_left (Am hA) hu, left]

theorem paid_expand {n a : ℕ} (ha : a < n) (W : ℕ → ℕ → ℝ) (U : ℕ → ℝ) :
    paid n W a U = ∑ t ∈ range (a+1), W a t * U t := by
  symm
  calc
    _ = ∑ t ∈ range (a+1), cost W a t * U t := by
      refine sum_congr rfl fun t ht => ?_
      rw [cost, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp ht))]
    _ = _ := by
      refine sum_subset (range_mono ha) ?_
      intro t _ ht
      rw [mem_range] at ht
      rw [cost, ite_eq_right (by omega : ¬ t ≤ a), zero_mul]

/-- Evaluate the prefix at a cutoff reached by time a. -/
theorem paid_covers {n a : ℕ} {W : ℕ → ℕ → ℝ} {u : ℕ → ℕ → ℝ} {x z : ℕ} {i : ℝ}
    (wn : ∀ t < n, 0 ≤ W a t)
    (mono : ∀ t < n, u z t ≤ u x t)
    (vanish : ∀ t < n, a < t → u z t = 0)
    (cover : part z i ≤ ∑ t ∈ range n, W a t * u z t) :
    part z i ≤ paid n W a (u x) := by
  refine cover.trans (sum_le_sum fun t ht => ?_)
  unfold cost
  split
  · exact mul_le_mul_of_nonneg_left (mono _ (mem_range.mp ht)) (wn _ (mem_range.mp ht))
  · rename_i h
    rw [vanish t (mem_range.mp ht) (lt_of_not_ge h), mul_zero, zero_mul]

/-- Pointwise dilation of step scores yields the interpolation estimate. -/
theorem paid_mix {n a : ℕ} {W : ℕ → ℕ → ℝ} {u : ℕ → ℕ → ℝ} {x : ℕ} {i : ℝ}
    (ha : a < n)
    (wn : ∀ t < n, 0 ≤ W a t)
    (hu : u x a ≤ 1)
    (dilate : ∀ t ≤ a, u x a + (1-u x a)*u a t ≤ u x t)
    (cover : part a i ≤ paid n W a (u a)) :
    u x a * spent W a (a+1) + (1-u x a)*part a i ≤ paid n W a (u x) := by
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left cover (sub_nonneg.mpr hu))).trans ?_
  rw [paid_expand ha, paid_expand ha, spent, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp ht)
  have nw := wn t (lt_of_le_of_lt h ha)
  linarith only [mul_le_mul_of_nonneg_left (dilate t h) nw]

/-- With zero-based positions, an initial segment of length x has reward
min(x,k)-i when this is positive. -/
def unitReward (k x : ℕ) (i : ℝ) : ℝ := part (min x k : ℕ) i

def nominal (ρ : ℝ) (m : ℕ → ℝ) (a : ℕ) : ℝ := ρ * part (m a) a

/-- The full per-row comparison on an initial segment, at any integer horizon.
The numerical hypotheses are deliberately only about single-cutoff scores. -/
theorem unit_bound {n k a x : ℕ} {W u : ℕ → ℕ → ℝ} {m i D : ℕ → ℝ} {ρ : ℝ}
    (hr : 1 ≤ ρ) (ha : a < n)
    (wn : ∀ t < n, 0 ≤ W a t)
    (dn : 0 ≤ D a)
    (mrange : ((min a k : ℕ) : ℝ) ≤ m a ∧ m a ≤ k)
    (un : 0 ≤ u x a) (ub : u x a ≤ 1)
    (mono : ∀ z ≤ x, ∀ t < n, u z t ≤ u x t)
    (vanish : ∀ z t, z ≤ t → u z t = 0)
    (dec : u x a ≤ u x (a-1))
    (cover : ∀ z ≤ k, part z (i a) ≤ ∑ t ∈ range n, W a t * u z t)
    (dilate : a < min x k → ∀ t ≤ a, u x a + (1-u x a)*u a t ≤ u x t)
    (gap : a < min x k →
      ρ*(u x a*(m a-a)-((min x k : ℕ) - (a:ℝ))) ≤ D a*dropAt (u x) a) :
    unitReward k x (i a) + credit (nominal ρ m) m i W a * u x a ≤
      ρ * unitReward k x a + paid n W a (u x) + D a * dropAt (u x) a := by
  have delta : 0 ≤ D a * dropAt (u x) a := mul_nonneg dn (sub_nonneg.mpr dec)
  rcases le_or_gt (min x k) a with h|h
  · have cp : unitReward k x (i a) ≤ paid n W a (u x) := by
      exact paid_covers wn (mono _ (min_le_left x k))
        (fun t _ hat => vanish _ _ (le_trans h hat.le)) (cover _ (min_le_right x k))
    have cr : credit (nominal ρ m) m i W a * u x a ≤ 0 := by
      by_cases hx : x ≤ a
      · rw [vanish _ _ hx, mul_zero]
      have hk : k ≤ a := by omega
      have hka : (k : ℝ) ≤ a := by exact_mod_cast hk
      have hz : part (m a) a = 0 := max_eq_right (sub_nonpos.mpr (mrange.2.trans hka))
      unfold credit nominal
      rw [hz, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_right _ _)) un
    have h0 : 0 ≤ ρ * unitReward k x a :=
      mul_nonneg (le_trans zero_le_one hr) (part_nonneg _ _)
    linarith only [cp,cr,delta,h0]
  · have hak : a ≤ k := (lt_of_lt_of_le h (min_le_right _ _)).le
    have hata : (a:ℝ) ≤ (min x k : ℕ) := by exact_mod_cast h.le
    have hma : (a:ℝ) ≤ m a := by simpa [min_eq_left hak] using mrange.1
    have cov : part a (i a) ≤ paid n W a (u a) :=
      paid_covers wn (fun _ _ => le_rfl) (fun t _ ht => vanish _ _ ht.le) (cover a hak)
    have sa : 0 ≤ spent W a (a+1) := sum_nonneg fun t ht =>
      wn t (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp ht)) ha)
    exact active_row hr hata hma un ub delta (gap h) sa (paid_mix ha wn ub (dilate h) cov)

/-- Nonnegative combinations of the unit scores and rewards of a row. -/
def mix (n : ℕ) (d f : ℕ → ℝ) : ℝ := ∑ x ∈ range n, d x * f (x+1)

def score (n : ℕ) (d : ℕ → ℝ) (u : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  mix n d (fun x => u x t)

def reward (n k : ℕ) (d : ℕ → ℝ) (i : ℝ) : ℝ :=
  mix n d (fun x => unitReward k x i)

theorem mix_paid (n a : ℕ) (W u : ℕ → ℕ → ℝ) (d : ℕ → ℝ) :
    paid n W a (score n d u) = mix n d (fun x => paid n W a (u x)) := by
  unfold paid score mix
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
  ring

theorem mix_drop (n a : ℕ) (u : ℕ → ℕ → ℝ) (d : ℕ → ℝ) :
    dropAt (score n d u) a = mix n d (fun x => dropAt (u x) a) := by
  unfold score dropAt mix
  simp only [mul_sub, sum_sub_distrib]

theorem mix_row {n k a : ℕ} {u W : ℕ → ℕ → ℝ} {d : ℕ → ℝ} {ρ C D i : ℝ}
    (hd : ∀ x < n, 0 ≤ d x)
    (step : ∀ x < n, unitReward k (x+1) i + C * u (x+1) a ≤
      ρ * unitReward k (x+1) a + paid n W a (u (x+1)) + D * dropAt (u (x+1)) a) :
    reward n k d i + C * score n d u a ≤
      ρ * reward n k d a + paid n W a (score n d u) + D * dropAt (score n d u) a := by
  rw [mix_paid, mix_drop]
  unfold reward score mix
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have ix := mem_range.mp hx
  linarith only [mul_le_mul_of_nonneg_left (step x ix) (hd x ix)]

/-- Extend every input row by a zero in column n. -/
def diff (S : ℕ → ℝ) (x : ℕ) : ℝ := S x - S (x+1)

def collected (k i : ℕ) (S : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range k, if i ≤ t then S t else 0

theorem layers (S : ℕ → ℝ) (t n : ℕ) :
    (∑ x ∈ range n, diff S x * (if t < x+1 then 1 else 0)) = S (min t n) - S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, diff]
    by_cases ht : t < n+1
    · rw [ite_eq_left ht, min_eq_left (Nat.le_of_lt_succ ht), min_eq_left ht.le]
      ring
    · have hn : n+1 ≤ t := le_of_not_gt ht
      rw [ite_eq_right ht, min_eq_right hn, min_eq_right (le_trans (Nat.le_succ n) hn)]
      ring

theorem unit_collected (x k i : ℕ) :
    unitReward k x i = ∑ t ∈ range k, if i ≤ t ∧ t < x then (1:ℝ) else 0 := by
  unfold unitReward part
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    rcases le_or_gt x k with h|h
    · rw [min_eq_left h, min_eq_left (le_trans h (Nat.le_succ _)),
          ite_eq_right (by omega : ¬(i ≤ k ∧ k < x)), add_zero]
    rw [min_eq_right h, min_eq_right h.le]
    rcases le_or_gt i k with hi|hi
    · rw [ite_eq_left ⟨hi, h⟩, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hi.trans (Nat.le_succ k))),
          max_eq_left (sub_nonneg.mpr (by exact_mod_cast hi)), Nat.cast_succ]
      ring
    · rw [ite_eq_right (by omega : ¬(i ≤ k ∧ k < x)),
          max_eq_right (sub_nonpos.mpr (by exact_mod_cast (Nat.succ_le_of_lt hi))),
          max_eq_right (sub_nonpos.mpr (by exact_mod_cast hi.le)), add_zero]

/-- Reward in the layer representation agrees with the literal matrix sum. -/
theorem reward_eq {n k : ℕ} (hk : k ≤ n) (S : ℕ → ℝ) (zero : S n = 0) (i : ℕ) :
    reward n k (diff S) i = collected k i S := by
  unfold reward mix collected
  simp only [unit_collected, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have h := lt_of_lt_of_le (mem_range.mp ht) hk
  by_cases hi : i ≤ t
  · simpa [hi, min_eq_left h.le, zero] using layers S t n
  · simp [hi]

def winning (n : ℕ) (S u : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  if t < n then score n (diff (S t)) u t else 0

theorem winning_diag {n : ℕ} (S u : ℕ → ℕ → ℝ) (t : ℕ) (ht : t < n) :
    score n (diff (S t)) u t = winning n S u t := (ite_eq_left ht).symm

/-- The score at a later winning step cannot exceed the previous maximum. -/
theorem winning_down {n : ℕ} {S u : ℕ → ℕ → ℝ}
    (dec : ∀ a < n, ∀ x < n, S a (x+1) ≤ S a x)
    (un : ∀ x < n, ∀ t < n, 0 ≤ u (x+1) t)
    (udown : ∀ x < n, ∀ t < n, u (x+1) (t+1) ≤ u (x+1) t)
    (greedy : ∀ a < n, ∀ t ≤ a, score n (diff (S a)) u t ≤ score n (diff (S t)) u t) :
    ∀ t < n, winning n S u (t+1) ≤ winning n S u t := by
  intro t ht
  rw [← winning_diag S u t ht]
  by_cases h : t+1 < n
  · rw [← winning_diag S u _ h]
    refine le_trans ?_ (greedy (t+1) h t (Nat.le_succ t))
    unfold score mix
    refine sum_le_sum fun x hx => ?_
    have ix := mem_range.mp hx
    exact mul_le_mul_of_nonneg_left (udown x ix t ht) (sub_nonneg.mpr (dec _ h x ix))
  · rw [winning, ite_eq_right h]
    unfold score mix
    refine sum_nonneg fun x hx => ?_
    have ix := mem_range.mp hx
    exact mul_nonneg (sub_nonneg.mpr (dec _ ht x ix)) (un x ix t ht)

/-- Structural conditions on scores u x t for a row with x initial ones. -/
structure Shape (u : ℕ → ℕ → ℝ) : Prop where
  nonnegative : ∀ x t, 0 ≤ u x t
  bounded : ∀ x t, u x t ≤ 1
  later : ∀ x t, u x (t+1) ≤ u x t
  longer : ∀ x y, x ≤ y → ∀ t, u x t ≤ u y t
  vanish : ∀ x t, x ≤ t → u x t = 0
  dilation : ∀ x a, a < x → ∀ t ≤ a, u x a + (1-u x a)*u a t ≤ u x t

/-- Costs W are reindexed in greedy row order. i a is the position of
row a in the benchmark order. All times and positions start at zero. -/
structure Budget (n k : ℕ) (ρ : ℝ) (u : ℕ → ℕ → ℝ) (i : ℕ → ℕ) where
  m : ℕ → ℝ
  V : ℕ → ℝ
  D : ℕ → ℝ
  W : ℕ → ℕ → ℝ
  endD : D n = 0
  weights : ∀ a < n, ∀ t < n, 0 ≤ W a t
  dn : ∀ a < n, 0 ≤ D a
  bounds : ∀ a < n, ((min a k : ℕ) : ℝ) ≤ m a ∧ m a ≤ k
  cover : ∀ a < n, ∀ z ≤ k, part z (i a) ≤ ∑ t ∈ range n, W a t * u z t
  gap : ∀ a < n, ∀ x ≤ n, a < min x k →
    ρ*(u x a*(m a-a)-((min x k : ℕ) - (a:ℝ))) ≤ D a * dropAt (u x) a
  cap : ∀ T, 1 ≤ T → T ≤ n → ∀ a < T, min (m a) (V T) ≤ i a + spent W a T
  balance : ∀ T, 1 ≤ T → T ≤ n → (∑ a ∈ range n, spent W a T) +
      (∑ a ∈ range T, max (m a - V T) 0) + D T ≤ ∑ a ∈ range T, nominal ρ m a

/-- All rewards refer to the input rows, with one terminal zero appended.
The winning comparisons and the order of rows are independent of k. -/
theorem compare_order {n k : ℕ} {ρ : ℝ} {u S : ℕ → ℕ → ℝ} {i : ℕ → ℕ}
    (hr : 1 ≤ ρ) (hk : k ≤ n) (shape : Shape u) (p : Budget n k ρ u i)
    (zero : ∀ a < n, S a n = 0) (dec : ∀ a < n, ∀ x < n, S a (x+1) ≤ S a x)
    (greedy : ∀ a < n, ∀ t ≤ a, score n (diff (S a)) u t ≤ score n (diff (S t)) u t) :
    (∑ a ∈ range n, collected k (i a) (S a)) ≤ ρ * ∑ a ∈ range n, collected k a (S a) := by
  have evalRow : ∀ j : ℕ → ℕ, (∑ a ∈ range n, collected k (j a) (S a)) =
      ∑ a ∈ range n, reward n k (diff (S a)) (j a) :=
    fun j => sum_congr rfl fun a ha => (reward_eq hk _ (zero a (mem_range.mp ha)) _).symm
  rw [evalRow i, evalRow (fun a => a)]
  have winners : ∀ a < n, ∀ t ≤ a, score n (diff (S a)) u t ≤ winning n S u t := by
    intro a ha t ht
    rw [← winning_diag S u t (lt_of_le_of_lt ht ha)]
    exact greedy _ ha _ ht
  apply compare (H := winning n S u) (U := fun a => score n (diff (S a)) u)
    (W := p.W) (m := p.m) (V := p.V) (B := nominal ρ p.m) (D := p.D) (i := fun a => i a)
    (by simp [winning]) p.endD p.weights p.dn (winning_diag S u)
    (winning_down dec (fun _ _ _ _ => shape.nonnegative _ _)
      (fun _ _ _ _ => shape.later _ _) greedy) winners p.cap p.balance
  intro a ha
  refine mix_row (fun x hx => sub_nonneg.mpr (dec a ha x hx)) ?_
  intro x hx
  have de : u (x+1) a ≤ u (x+1) (a-1) := by
    cases a with
    | zero => exact le_rfl
    | succ a => exact shape.later _ _
  exact unit_bound (i := fun b => (i b : ℝ)) hr ha (p.weights _ ha) (p.dn _ ha) (p.bounds _ ha)
    (shape.nonnegative _ _) (shape.bounded _ _)
    (fun z hz t _ => shape.longer _ _ hz t) shape.vanish de (p.cover a ha)
    (fun hx' => shape.dilation _ _ (lt_of_lt_of_le hx' (min_le_left _ _)))
    (p.gap a ha (x+1) hx)

/-- One fixed greedy order is compared to every benchmark at every horizon.
The shape and the family of numerical certificates are explicit hypotheses. -/
theorem all_horizons {n : ℕ} {u S : ℕ → ℕ → ℝ}
    (shape : Shape u)
    (plans : ∀ k, 0 < k → k ≤ n → ∀ i : ℕ → ℕ, (∀ a < n, i a < n) →
      (∀ a < n, ∀ b < n, i a = i b → a = b) → Nonempty (Budget n k (41/19) u i))
    (zero : ∀ a < n, S a n = 0) (dec : ∀ a < n, ∀ x < n, S a (x+1) ≤ S a x)
    (greedy : ∀ a < n, ∀ t ≤ a, score n (diff (S a)) u t ≤ score n (diff (S t)) u t) :
    ∀ k, 0 < k → k ≤ n → ∀ i : ℕ → ℕ, (∀ a < n, i a < n) →
      (∀ a < n, ∀ b < n, i a = i b → a = b) →
      19 * (∑ a ∈ range n, collected k (i a) (S a)) ≤ 41 * ∑ a ∈ range n, collected k a (S a) := by
  intro k pos hk i hi inj
  obtain ⟨p⟩ := plans k pos hk i hi inj
  have h := compare_order (by norm_num : (1:ℝ) ≤ 41/19) hk shape p zero dec greedy
  linarith only [h]

end CumulativeSelection
end

#print axioms CumulativeSelection.dropAt
#print axioms CumulativeSelection.prefix_identity
#print axioms CumulativeSelection.shift_drop
#print axioms CumulativeSelection.settle
#print axioms CumulativeSelection.cost
#print axioms CumulativeSelection.load
#print axioms CumulativeSelection.spent
#print axioms CumulativeSelection.cost_prefix
#print axioms CumulativeSelection.prefix_mono
#print axioms CumulativeSelection.saved
#print axioms CumulativeSelection.credit
#print axioms CumulativeSelection.row_saving
#print axioms CumulativeSelection.prefix_budget
#print axioms CumulativeSelection.paid
#print axioms CumulativeSelection.pay_all
#print axioms CumulativeSelection.drops_le
#print axioms CumulativeSelection.compare
#print axioms CumulativeSelection.part
#print axioms CumulativeSelection.part_nonneg
#print axioms CumulativeSelection.part_mix
#print axioms CumulativeSelection.part_deficit
#print axioms CumulativeSelection.active_row
#print axioms CumulativeSelection.paid_expand
#print axioms CumulativeSelection.paid_covers
#print axioms CumulativeSelection.paid_mix
#print axioms CumulativeSelection.unitReward
#print axioms CumulativeSelection.nominal
#print axioms CumulativeSelection.unit_bound
#print axioms CumulativeSelection.mix
#print axioms CumulativeSelection.score
#print axioms CumulativeSelection.reward
#print axioms CumulativeSelection.mix_paid
#print axioms CumulativeSelection.mix_drop
#print axioms CumulativeSelection.mix_row
#print axioms CumulativeSelection.diff
#print axioms CumulativeSelection.collected
#print axioms CumulativeSelection.layers
#print axioms CumulativeSelection.unit_collected
#print axioms CumulativeSelection.reward_eq
#print axioms CumulativeSelection.winning
#print axioms CumulativeSelection.winning_diag
#print axioms CumulativeSelection.winning_down
#print axioms CumulativeSelection.Shape
#print axioms CumulativeSelection.Budget
#print axioms CumulativeSelection.compare_order
#print axioms CumulativeSelection.all_horizons
