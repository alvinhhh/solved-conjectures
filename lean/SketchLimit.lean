import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Excluding truncation for binary linear sketches

The experiment consists of two rank-`k` linear observations of a uniform
word and its sum with independent Bernoulli noise. A common stochastic
channel simulating the extra-column sketch must satisfy a finite likelihood
inequality. A bound on differences of powers gives a uniform contradiction
away from zero correlation, even for arbitrarily close parameters.
-/

open Filter Topology

noncomputable section

namespace SketchLimit

abbrev Bit := ZMod 2
abbrev Cube (n : ℕ) := Fin n → Bit

variable {k n : ℕ} {a b p q : ℝ}

def bitMass (p : ℝ) (u : Bit) : ℝ := if u = 0 then 1 - p else p

def mass (p : ℝ) (z : Cube n) : ℝ := ∏ i, bitMass p (z i)

theorem sum_bits (f : Bit → ℝ) : ∑ u, f u = f 0 + f 1 := by
  have h : (Finset.univ : Finset Bit) = {0, 1} := by decide
  rw [h]
  simp

theorem mass_nonneg (hp : p ∈ Set.Icc (0 : ℝ) 1) (z : Cube n) : 0 ≤ mass p z := by
  apply Finset.prod_nonneg
  intro i _
  unfold bitMass
  split
  · exact sub_nonneg.mpr hp.2
  · exact hp.1

theorem mass_const (p : ℝ) (u : Bit) :
    mass p (fun _ : Fin n => u) = bitMass p u ^ n := by
  simp [mass]

theorem sum_snoc (p : ℝ) (f : Cube (n + 1) → ℝ) :
    ∑ z, mass p z * f z =
      ∑ u : Bit, ∑ z : Cube n, mass p z * bitMass p u * f (Fin.snoc z u) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => Bit)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
  change mass p (Fin.snoc z u : Cube (n + 1)) * _ = _
  unfold mass
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snocEquiv]

theorem mass_total (n : ℕ) (p : ℝ) : ∑ z : Cube n, mass p z = 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have h := sum_snoc (n := n) p (fun _ => 1)
    simp only [mul_one, ← Finset.sum_mul, ih, one_mul] at h
    rw [h, sum_bits]
    simp [bitMass]

/-- Full row rank is expressed by surjectivity onto the output cube. -/
structure Sketch (n k : ℕ) where
  map : Cube n →ₗ[Bit] Cube k
  onto : Function.Surjective map

def truncation (h : k ≤ n) : Sketch n k where
  map :=
    { toFun := fun z i => z (i.castLE h)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  onto := by
    intro y
    refine ⟨fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else 0, ?_⟩
    funext i
    change (if hi : i.val < k then y ⟨i.val, hi⟩ else 0) = y i
    rw [dite_eq_left i.isLt]

@[simp] theorem truncation_apply (h : k ≤ n) (z : Cube n) (i : Fin k) :
    (truncation h).map z i = z (i.castLE h) := rfl

/-- The identity followed by an all-ones column and any number of zero columns. -/
def extra (h : k < n) : Sketch n k where
  map :=
    { toFun := fun z i => z (i.castLE h.le) + z ⟨k, h⟩
      map_add' := by intros; ext; simp [add_add_add_comm]
      map_smul' := by intros; ext; simp [mul_add] }
  onto := by
    intro y
    refine ⟨fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else 0, ?_⟩
    funext i
    change (if hi : i.val < k then y ⟨i.val, hi⟩ else 0) +
      (if hi : k < k then y ⟨k, hi⟩ else 0) = y i
    rw [dite_eq_left i.isLt, dite_eq_right (Nat.lt_irrefl _), add_zero]

theorem truncation_marginal (h : k ≤ n) (p : ℝ) (f : Cube k → ℝ) :
    ∑ z : Cube n, mass p z * f ((truncation h).map z) =
      ∑ z : Cube k, mass p z * f z := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hs (z : Cube n) (u : Bit) :
        (truncation (Nat.le.step h)).map (Fin.snoc z u) = (truncation h).map z := by
      funext i
      change (Fin.snoc z u : Cube (n + 1)) (i.castLE h).castSucc = z (i.castLE h)
      rw [Fin.snoc_castSucc]
    rw [sum_snoc]
    simp_rw [hs, mul_right_comm (mass p _) (bitMass p _), ← Finset.sum_mul, ih]
    rw [sum_bits]
    simp [bitMass]
    ring

private theorem extra_zero_snoc (z : Cube k) (u : Bit) :
    (extra (Nat.lt_succ_self k)).map (Fin.snoc z u) = 0 ↔ z = fun _ => u := by
  have hu (v : Bit) : v + u = 0 ↔ v = u := by
    have h : ∀ x y : Bit, x + y = 0 ↔ x = y := by decide
    exact h v u
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  change (Fin.snoc z u : Cube (k + 1)) i.castSucc +
    (Fin.snoc z u : Cube (k + 1)) (Fin.last k) = 0 ↔ z i = u
  rw [Fin.snoc_castSucc, Fin.snoc_last, hu]

/-- Probability that all of the first `k+1` bits coincide. -/
def coincidence (k : ℕ) (p : ℝ) := (1 - p) ^ (k + 1) + p ^ (k + 1)

theorem extra_zero (h : k < n) (p : ℝ) :
    ∑ z : Cube n, mass p z * (if (extra h).map z = 0 then 1 else 0) =
      coincidence k p := by
  let f := fun z : Cube (k + 1) => if (extra (Nat.lt_succ_self k)).map z = 0 then (1 : ℝ) else 0
  change ∑ z : Cube n, mass p z * f ((truncation (show k + 1 ≤ n from h)).map z) = _
  rw [truncation_marginal, sum_snoc]
  unfold f
  simp_rw [extra_zero_snoc, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq', mass_const]
  rw [sum_bits]
  simp [coincidence, bitMass, pow_succ]

abbrev Output (k : ℕ) := Cube k × Cube k

/-- Expectation of an output test under independent uniform input and Bernoulli noise. -/
def experiment (A B : Sketch n k) (p : ℝ) (f : Output k → ℝ) : ℝ :=
  (Fintype.card (Cube n) : ℝ)⁻¹ *
    ∑ x : Cube n, ∑ z : Cube n, mass p z * f (A.map x, B.map (x + z))

theorem experiment_one (A B : Sketch n k) (p : ℝ) :
    experiment A B p (fun _ => 1) = 1 := by
  simp only [experiment, mul_one, mass_total, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact inv_mul_cancel₀ (by positivity)

structure Channel (k : ℕ) where
  weight : Output k → Output k → ℝ
  nonneg : ∀ x y, 0 ≤ weight x y
  total : ∀ x, ∑ y, weight x y = 1

def Channel.pull (K : Channel k) (f : Output k → ℝ) (x : Output k) : ℝ :=
  ∑ y, K.weight x y * f y

theorem Channel.pull_nonneg (K : Channel k) {f : Output k → ℝ} (hf : ∀ y, 0 ≤ f y)
    (x : Output k) : 0 ≤ K.pull f x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (K.nonneg x y) (hf y)

/-- A single channel reproduces every output test under both hypotheses. -/
def Dominates (p q : ℝ) (A B C D : Sketch n k) : Prop :=
  ∃ K : Channel k, ∀ r ∈ ({p, q} : Set ℝ), ∀ f : Output k → ℝ,
    experiment C D r f = experiment A B r (K.pull f)

def Best (h : k ≤ n) (p q : ℝ) : Prop :=
  ∀ C D : Sketch n k, Dominates p q (truncation h) (truncation h) C D

def equalTest (y : Output k) : ℝ := if y.1 = y.2 then 1 else 0

theorem extra_equal (h : k < n) (p : ℝ) :
    experiment (extra h) (extra h) p equalTest = coincidence k p := by
  have he (x z : Cube n) :
      equalTest ((extra h).map x, (extra h).map (x + z)) =
        if (extra h).map z = 0 then 1 else 0 := by
    simp [equalTest, eq_comm]
  unfold experiment
  simp_rw [he, extra_zero]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀]
  positivity

/-- The less likely bit may be either zero or one, consistently under both laws. -/
def Oriented (p q a b : ℝ) : Prop :=
  (p = a ∧ q = b) ∨ (p = 1 - a ∧ q = 1 - b)

theorem likelihood (ha : 0 ≤ a) (hab : a < b) (hb : b < 1 / 2)
    (ho : Oriented p q a b) (z : Cube k) :
    (1 - b) ^ k * mass p z ≤ (1 - a) ^ k * mass q z := by
  have hbit (u : Bit) : 0 ≤ (1 - b) * bitMass p u ∧
      (1 - b) * bitMass p u ≤ (1 - a) * bitMass q u := by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold bitMass <;> split <;>
      constructor
    all_goals first | exact mul_nonneg (by linarith) (by linarith) | nlinarith
  have hh : ∏ i, ((1 - b) * bitMass p (z i)) ≤ ∏ i, ((1 - a) * bitMass q (z i)) :=
    Finset.prod_le_prod₀ (fun i _ => (hbit (z i)).1) (fun i _ => (hbit (z i)).2)
  simpa [Finset.prod_mul_distrib, mass] using hh

/-- The all-zero word attains the bound in the lower-half orientation. -/
theorem likelihood_sharp (k : ℕ) (a b : ℝ) :
    (1 - b) ^ k * mass a (0 : Cube k) = (1 - a) ^ k * mass b (0 : Cube k) := by
  simp [mass, bitMass, mul_comm]

theorem truncation_test (h : k ≤ n) (p : ℝ) (f : Output k → ℝ) :
    experiment (truncation h) (truncation h) p f =
      (Fintype.card (Cube n) : ℝ)⁻¹ *
      ∑ x : Cube n, ∑ z : Cube k, mass p z *
        f ((truncation h).map x, (truncation h).map x + z) := by
  unfold experiment
  simp_rw [map_add]
  congr 1
  exact Finset.sum_congr rfl fun x _ =>
    truncation_marginal h p (fun z => f ((truncation h).map x, (truncation h).map x + z))

/-- Every nonnegative test after a shared channel obeys the same likelihood bound. -/
theorem channel_bound (h : k ≤ n) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1 / 2)
    (ho : Oriented p q a b) (K : Channel k) {f : Output k → ℝ} (hf : ∀ y, 0 ≤ f y) :
    (1 - b) ^ k * experiment (truncation h) (truncation h) p (K.pull f) ≤
    (1 - a) ^ k * experiment (truncation h) (truncation h) q (K.pull f) := by
  rw [truncation_test, truncation_test, mul_left_comm, mul_left_comm ((1 - a) ^ k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right (likelihood ha hab hb ho z) (K.pull_nonneg hf _)

def odds (p : ℝ) := p / (1 - p)

def g (k : ℕ) (p : ℝ) := 1 - p + p * odds p ^ k

theorem coincidence_factor (k : ℕ) (hp : p < 1 / 2) :
    coincidence k p = (1 - p) ^ k * g k p := by
  have hp' : 1 - p ≠ 0 := by linarith
  unfold coincidence g odds
  rw [div_pow, pow_succ, pow_succ]
  field_simp

/-- Simulating just the extra-column pair already imposes the finite condition. -/
theorem necessary (h : k < n) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1 / 2)
    (ho : Oriented p q a b)
    (hs : Dominates p q (truncation h.le) (truncation h.le) (extra h) (extra h)) :
    g k a ≤ g k b := by
  obtain ⟨K, hK⟩ := hs
  have he (y : Output k) : 0 ≤ equalTest y := by unfold equalTest; split <;> simp
  have H := channel_bound h.le ha hab hb ho K he
  rw [← hK p (by simp), ← hK q (by simp), extra_equal, extra_equal] at H
  have hc : coincidence k p = coincidence k a ∧ coincidence k q = coincidence k b := by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [coincidence, add_comm]
  rw [hc.1, hc.2, coincidence_factor k (hab.trans hb), coincidence_factor k hb,
    ← mul_assoc, ← mul_assoc, mul_comm ((1 - a) ^ k) ((1 - b) ^ k)] at H
  have h₁ : 0 < 1 - a := by linarith
  have h₂ : 0 < 1 - b := by linarith
  exact le_of_mul_le_mul_left H (by positivity)

/-! ## Uniform exclusion -/

private theorem odds_nonneg (ha : 0 ≤ a) (ha' : a < 1) : 0 ≤ odds a :=
  div_nonneg ha (sub_nonneg.mpr ha'.le)

private theorem odds_mono (hab : a ≤ b) (hb : b < 1) : odds a ≤ odds b := by
  unfold odds
  rw [div_le_div_iff₀ (by linarith : 0 < 1 - a) (by linarith : 0 < 1 - b)]
  linarith

/-- A difference bound with no lower bound on the gap between the hypotheses. -/
theorem power_difference (k : ℕ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1 / 2) :
    b * odds b ^ k - a * odds a ^ k ≤
      (b - a) * (1 + 2 * (k : ℝ)) * odds b ^ k := by
  have ha' : a < 1 := by linarith
  have hb' : b < 1 := by linarith
  have hta := odds_nonneg ha ha'
  have htb := odds_nonneg (ha.trans hab.le) hb'
  have ht := odds_mono hab.le hb'
  have hd : a * (odds b - odds a) ≤ 2 * (b - a) * odds b := by
    calc
      _ = (b - a) / (1 - b) * odds a := by
        unfold odds
        have h₁ : 0 < 1 - a := by linarith
        have h₂ : 0 < 1 - b := by linarith
        field_simp
        ring
      _ ≤ _ := by
        have hdiv : (b - a) / (1 - b) ≤ 2 * (b - a) := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - b)]
          nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (show 0 ≤ 1 - 2 * b by linarith)]
        exact mul_le_mul hdiv ht hta (by linarith)
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (b * odds b ^ k - a * odds a ^ k) * odds b +
          a * (odds b - odds a) * odds a ^ k := by ring
      _ ≤ ((b - a) * (1 + 2 * (k : ℝ)) * odds b ^ k) * odds b +
          (2 * (b - a) * odds b) * odds b ^ k := by
        exact add_le_add (mul_le_mul_of_nonneg_right ih htb)
          (mul_le_mul hd (pow_le_pow_left₀ hta ht k) (pow_nonneg hta k)
            (mul_nonneg (by linarith) htb))
      _ = _ := by push_cast; ring

theorem strict_failure (ha : 0 ≤ a) (hab : a < b) (hb : b < 1 / 2)
    (hk : (1 + 2 * (k : ℝ)) * odds b ^ k < 1) : g k b < g k a := by
  have h := mul_lt_mul_of_pos_left hk (sub_pos.mpr hab)
  unfold g
  linarith [power_difference k ha hab hb]

theorem eventual_threshold {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᶠ k : ℕ in atTop, (1 + 2 * (k : ℝ)) * r ^ k < 1 := by
  have H : Tendsto (fun k : ℕ => (1 + 2 * (k : ℝ)) * r ^ k) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').add
      ((tendsto_self_mul_const_pow_of_lt_one hr hr').const_mul 2)
    simpa only [add_mul, one_mul, mul_assoc, mul_zero, add_zero] using hh
  exact H.eventually (gt_mem_nhds zero_lt_one)

/-- In the normalized regime the finite condition eventually fails strictly. -/
theorem eventually_strict_failure (ha : 0 ≤ a) (hab : a < b) (hb : b < 1 / 2) :
    ∀ᶠ k : ℕ in atTop, g k b < g k a := by
  have ht : odds b < 1 := by
    unfold odds
    rw [div_lt_iff₀ (by linarith : 0 < 1 - b)]
    linarith
  exact (eventual_threshold (odds_nonneg (ha.trans hab.le) (by linarith : b < 1)) ht).mono
    fun _ hk => strict_failure ha hab hb hk

def rho (p : ℝ) := 1 - 2 * p

theorem Dominates.swap {A B C D : Sketch n k} (h : Dominates p q A B C D) :
    Dominates q p A B C D := by
  simpa only [Dominates, Set.pair_comm q p] using h

private theorem exclude_oriented {ε : ℝ} (h : k < n) (hε : 0 < ε)
    (hk : (1 + 2 * (k : ℝ)) * ((1 - ε) / (1 + ε)) ^ k < 1)
    (ha : 0 ≤ a) (hab : a < b) (hb : ε ≤ 1 - 2 * b) (ho : Oriented p q a b) :
    ¬ Dominates p q (truncation h.le) (truncation h.le) (extra h) (extra h) := by
  have hb' : b < 1 / 2 := by linarith
  have hratio : odds b ≤ (1 - ε) / (1 + ε) := by
    unfold odds
    rw [div_le_div_iff₀ (by linarith : 0 < 1 - b) (by linarith : 0 < 1 + ε)]
    linarith
  have hpow := pow_le_pow_left₀ (odds_nonneg (ha.trans hab.le) (by linarith : b < 1)) hratio k
  have hstrict := strict_failure ha hab hb'
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (by positivity)) hk)
  exact fun hs => hstrict.not_ge (necessary h ha hab hb' ho hs)

/-- Explicit finite exclusion, valid on either side of one half and for either labeling. -/
theorem exclude_at_threshold {ε : ℝ} (h : k < n) (hε : 0 < ε)
    (hk : (1 + 2 * (k : ℝ)) * ((1 - ε) / (1 + ε)) ^ k < 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hne : p ≠ q) (hs : 0 < rho p * rho q) (hpε : ε ≤ |rho p|) (hqε : ε ≤ |rho q|) :
    ¬ Dominates p q (truncation h.le) (truncation h.le) (extra h) (extra h) := by
  intro hd
  unfold rho at hs hpε hqε
  rcases mul_pos_iff.mp hs with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
  · rw [abs_of_pos hp'] at hpε
    rw [abs_of_pos hq'] at hqε
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact exclude_oriented h hε hk hp.1 hlt hqε (Or.inl ⟨rfl, rfl⟩) hd
    · exact exclude_oriented h hε hk hq.1 hgt hpε (Or.inl ⟨rfl, rfl⟩) hd.swap
  · rw [abs_of_neg hp'] at hpε
    rw [abs_of_neg hq'] at hqε
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact exclude_oriented h hε hk (sub_nonneg.mpr hq.2) (sub_lt_sub_left hlt 1)
        (by linarith) (Or.inr ⟨by ring, by ring⟩) hd.swap
    · exact exclude_oriented h hε hk (sub_nonneg.mpr hp.2) (sub_lt_sub_left hgt 1)
        (by linarith) (Or.inr ⟨by ring, by ring⟩) hd

/-- A single rank cutoff works for every compressed length and every distinct
same-side pair outside the strip of absolute correlation less than ε. -/
theorem uniform_exclusion {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (h : k < n) (p q : ℝ),
      p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → p ≠ q →
      0 < rho p * rho q → ε ≤ |rho p| → ε ≤ |rho q| → ¬ Best h.le p q := by
  let δ := min ε 1
  have hd : 0 < δ := lt_min hε zero_lt_one
  have hd' : δ ≤ 1 := min_le_right _ _
  have hdε : δ ≤ ε := min_le_left _ _
  have hr : 0 ≤ (1 - δ) / (1 + δ) := div_nonneg (sub_nonneg.mpr hd') (by linarith)
  have hr' : (1 - δ) / (1 + δ) < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < 1 + δ)]
    linarith
  filter_upwards [eventual_threshold hr hr'] with k hk
  intro n h p q hp hq hne hs hpε hqε hbest
  exact exclude_at_threshold h hd hk hp hq hne hs (hdε.trans hpε) (hdε.trans hqε)
    (hbest (extra h) (extra h))

/-- Pointwise exclusion for distinct parameters with correlations of equal sign. -/
theorem same_side_exclusion (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hne : p ≠ q) (hs : 0 < rho p * rho q) :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (h : k < n), ¬ Best h.le p q := by
  have hp' : rho p ≠ 0 := left_ne_zero_of_mul hs.ne'
  have hq' : rho q ≠ 0 := right_ne_zero_of_mul hs.ne'
  filter_upwards [uniform_exclusion (lt_min (abs_pos.mpr hp') (abs_pos.mpr hq'))] with k hk
  exact fun n h => hk n h p q hp hq hne hs (min_le_left _ _) (min_le_right _ _)

/-- Along any growing sequence of ranks, one spare coordinate suffices. -/
theorem exclusion_along {rank length : ℕ → ℕ} (hg : Tendsto rank atTop atTop)
    (hc : ∀ i, rank i < length i)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hne : p ≠ q) (hs : 0 < rho p * rho q) :
    ∀ᶠ i in atTop, ¬ Best (hc i).le p q := by
  filter_upwards [hg.eventually (same_side_exclusion hp hq hne hs)] with i hi
  exact hi (length i) (hc i)

#print axioms mass_total
#print axioms experiment_one
#print axioms extra_equal
#print axioms likelihood_sharp
#print axioms channel_bound
#print axioms necessary
#print axioms eventually_strict_failure
#print axioms exclude_at_threshold
#print axioms uniform_exclusion
#print axioms same_side_exclusion
#print axioms exclusion_along

end SketchLimit
