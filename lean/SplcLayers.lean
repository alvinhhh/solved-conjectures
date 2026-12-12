import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace SplcLayers

/-!
Kroer–Peters, arXiv 2503.16414v3, §5.6, footnote 9.
The two rows of prices below always belong to agents 1 and 2 respectively.
The demand constraints apply to the entire box, including bundles whose
total cost of production exceeds the public budget.
-/

structure Goods where
  a : ℝ
  b : ℝ

structure Layers where
  a₁ : ℝ
  a₂ : ℝ
  b : ℝ

def budget₁ : ℝ := 1
def budget₂ : ℝ := 1
def total : ℝ := 2

def Goods.nonneg (x : Goods) : Prop := 0 ≤ x.a ∧ 0 ≤ x.b

def Goods.box (x : Goods) : Prop := x.nonneg ∧ x.a ≤ total ∧ x.b ≤ total

def Goods.allocation (x : Goods) : Prop := x.box ∧ x.a + x.b ≤ total

def Goods.dot (p x : Goods) : ℝ := p.a * x.a + p.b * x.b

def Layers.nonneg (z : Layers) : Prop := 0 ≤ z.a₁ ∧ 0 ≤ z.a₂ ∧ 0 ≤ z.b

def lengths : Layers := ⟨1, 1, 2⟩

def Layers.box (z : Layers) : Prop :=
  z.nonneg ∧ z.a₁ ≤ lengths.a₁ ∧ z.a₂ ≤ lengths.a₂ ∧ z.b ≤ lengths.b

def Layers.allocation (z : Layers) : Prop := z.box ∧ z.a₁ + z.a₂ + z.b ≤ total

def Layers.dot (p z : Layers) : ℝ := p.a₁ * z.a₁ + p.a₂ * z.a₂ + p.b * z.b

def clears (amount price₁ price₂ : ℝ) : Prop :=
  price₁ + price₂ ≤ 1 ∧ (0 < amount → price₁ + price₂ = 1)

def Goods.profit (x p q : Goods) : Prop :=
  clears x.a p.a q.a ∧ clears x.b p.b q.b

def Layers.profit (z p q : Layers) : Prop :=
  clears z.a₁ p.a₁ q.a₁ ∧ clears z.a₂ p.a₂ q.a₂ ∧ clears z.b p.b q.b

def demands {X : Type} (box : X → Prop) (dot : X → X → ℝ)
    (u : X → ℝ) (budget : ℝ) (x p : X) : Prop :=
  dot p x ≤ budget ∧ ∀ y, box y → dot p y ≤ budget → u y ≤ u x

def f₁A (a : ℝ) : ℝ := 2 * a + 6 * min a 1
def f₁B (b : ℝ) : ℝ := 8 * b
def f₂A (a : ℝ) : ℝ := 8 * a
def f₂B (b : ℝ) : ℝ := 2 * b

def u₁ (x : Goods) : ℝ := f₁A x.a + f₁B x.b
def u₂ (x : Goods) : ℝ := f₂A x.a + f₂B x.b

def slopes₁ : Layers := ⟨8, 2, 8⟩
def slopes₂ : Layers := ⟨8, 8, 2⟩

def splcEquilibrium (x p q : Goods) : Prop :=
  x.allocation ∧ p.nonneg ∧ q.nonneg ∧
  demands Goods.box Goods.dot u₁ budget₁ x p ∧
  demands Goods.box Goods.dot u₂ budget₂ x q ∧ x.profit p q

def reducedEquilibrium (z p q : Layers) : Prop :=
  z.allocation ∧ p.nonneg ∧ q.nonneg ∧
  demands Layers.box Layers.dot slopes₁.dot budget₁ z p ∧
  demands Layers.box Layers.dot slopes₂.dot budget₂ z q ∧ z.profit p q

def respectsZeros (s p : Layers) : Prop :=
  (s.a₁ = 0 → p.a₁ = 0) ∧ (s.a₂ = 0 → p.a₂ = 0) ∧ (s.b = 0 → p.b = 0)

/- The common subdivision is (A₁,A₂) and (B). -/

def segment (f : ℝ → ℝ) (left len slope : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ len → f (left + t) = f left + slope * t

def component (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ total → 0 ≤ f t

def hasSegments (f g : ℝ → ℝ) (s : Layers) : Prop :=
  component f ∧ component g ∧ s.a₂ ≤ s.a₁ ∧ s.nonneg ∧
  segment f 0 lengths.a₁ s.a₁ ∧ segment f lengths.a₁ lengths.a₂ s.a₂ ∧
  segment g 0 lengths.b s.b

def commonSubdivision : Prop :=
  0 < lengths.a₁ ∧ 0 < lengths.a₂ ∧ 0 < lengths.b ∧
  lengths.a₁ + lengths.a₂ = total ∧ lengths.b = total ∧
  hasSegments f₁A f₁B slopes₁ ∧ hasSegments f₂A f₂B slopes₂ ∧
  (slopes₁.a₂ < slopes₁.a₁ ∨ slopes₂.a₂ < slopes₂.a₁) ∧
  ∀ x : Goods, x.box → u₁ x = f₁A x.a + f₁B x.b ∧ u₂ x = f₂A x.a + f₂B x.b

theorem subdivision_valid : commonSubdivision := by
  have hzero : min (0 : ℝ) 1 = 0 := min_eq_left (by norm_num)
  have hA : component f₁A := by
    refine ⟨by norm_num [f₁A, hzero], ?_⟩
    intro t ht _
    have hm : 0 ≤ min t 1 := le_min ht (by norm_num)
    unfold f₁A
    linarith
  have hB : component f₁B := by
    refine ⟨by norm_num [f₁B], ?_⟩
    intro t ht _
    unfold f₁B
    linarith
  have kA : component f₂A := hB
  have kB : component f₂B := by
    refine ⟨by norm_num [f₂B], ?_⟩
    intro t ht _
    unfold f₂B
    linarith
  refine ⟨by norm_num [lengths], by norm_num [lengths], by norm_num [lengths],
    by norm_num [lengths, total], by rfl, ?_, ?_, Or.inl (by norm_num [slopes₁]),
    fun _ _ => ⟨rfl, rfl⟩⟩
  · refine ⟨hA, hB, by norm_num [slopes₁], by norm_num [Layers.nonneg, slopes₁], ?_, ?_, ?_⟩
    · intro t _ ht
      change t ≤ 1 at ht
      simp only [f₁A, zero_add, min_eq_left ht, hzero, slopes₁]
      ring
    · intro t ht _
      have hm : min (1 + t) 1 = 1 := min_eq_right (by linarith)
      simp only [f₁A, lengths, slopes₁, hm, min_self]
      ring
    · intro t _ _
      simp only [f₁B, slopes₁]
      ring
  · refine ⟨kA, kB, by norm_num [slopes₂], by norm_num [Layers.nonneg, slopes₂], ?_, ?_, ?_⟩
    · intro t _ _
      simp only [f₂A, slopes₂]
      ring
    · intro t _ _
      simp only [f₂A, lengths, slopes₂]
      ring
    · intro t _ _
      simp only [f₂B, slopes₂]
      ring

def allPositive (s : Layers) : Prop := 0 < s.a₁ ∧ 0 < s.a₂ ∧ 0 < s.b

noncomputable def likedCapacity (s : Layers) : ℝ :=
  (if 0 < s.a₁ then lengths.a₁ else 0) +
  (if 0 < s.a₂ then lengths.a₂ else 0) +
  (if 0 < s.b then lengths.b else 0)

def friends (s t : Layers) : Prop :=
  (0 < s.a₁ ∧ 0 < t.a₁) ∨ (0 < s.a₂ ∧ 0 < t.a₂) ∨ (0 < s.b ∧ 0 < t.b)

open Classical in
noncomputable def friendBudget (s : Layers) : ℝ :=
  (if friends s slopes₁ then budget₁ else 0) + (if friends s slopes₂ then budget₂ else 0)

def wellBehaved : Prop :=
  friendBudget slopes₁ ≤ likedCapacity slopes₁ ∧ friendBudget slopes₂ ≤ likedCapacity slopes₂

theorem instance_valid :
    0 < budget₁ ∧ 0 < budget₂ ∧ budget₁ + budget₂ = total ∧ 0 < total ∧
    allPositive slopes₁ ∧ allPositive slopes₂ ∧
    total ≤ lengths.a₁ + lengths.a₂ + lengths.b ∧ wellBehaved := by
  norm_num [budget₁, budget₂, total, allPositive, slopes₁, slopes₂, lengths,
    wellBehaved, friendBudget, friends, likedCapacity]

def prefixFunded (z : Layers) : Prop := 0 < z.a₂ → z.a₁ = lengths.a₁

def collapse (z : Layers) : Goods := ⟨z.a₁ + z.a₂, z.b⟩

theorem prefix_sum (z : Layers) (hz : z.allocation) (hp : prefixFunded z) :
    (collapse z).allocation ∧ (collapse z).a + (collapse z).b = z.a₁ + z.a₂ + z.b ∧
    u₁ (collapse z) = slopes₁.dot z ∧ u₂ (collapse z) = slopes₂.dot z := by
  rcases hz with ⟨⟨⟨h₁, h₂, hb⟩, ha, ha', hB⟩, htotal⟩
  change z.a₁ ≤ 1 at ha
  change z.a₂ ≤ 1 at ha'
  have hm : min (z.a₁ + z.a₂) 1 = z.a₁ := by
    rcases eq_or_lt_of_le h₂ with he | he
    · rw [← he, add_zero, min_eq_left ha]
    · have hf : z.a₁ = 1 := hp he
      rw [hf, min_eq_right (by linarith : 1 ≤ 1 + z.a₂)]
  refine ⟨⟨⟨⟨add_nonneg h₁ h₂, hb⟩, ?_, hB⟩, htotal⟩, rfl, ?_, ?_⟩
  · change z.a₁ + z.a₂ ≤ 2
    linarith
  · simp only [u₁, f₁A, f₁B, collapse, hm, Layers.dot, slopes₁]
    ring
  · simp only [u₂, f₂A, f₂B, collapse, Layers.dot, slopes₂]
    ring

noncomputable def funded : Layers := ⟨1, 1 / 2, 1 / 2⟩
noncomputable def row₁ : Layers := ⟨1 / 2, 1 / 5, 4 / 5⟩
noncomputable def row₂ : Layers := ⟨1 / 2, 4 / 5, 1 / 5⟩
noncomputable def merged : Goods := ⟨3 / 2, 1 / 2⟩

theorem certificates (z : Layers) :
    slopes₁.dot z = 10 * row₁.dot z + 3 * z.a₁ ∧
    slopes₂.dot z = 10 * row₂.dot z + 3 * z.a₁ := by
  simp only [Layers.dot, slopes₁, slopes₂, row₁, row₂]
  constructor <;> ring

theorem funded_values :
    slopes₁.dot funded = 13 ∧ slopes₂.dot funded = 13 ∧
    row₁.dot funded = budget₁ ∧ row₂.dot funded = budget₂ := by
  norm_num [Layers.dot, funded, slopes₁, slopes₂, row₁, row₂, budget₁, budget₂]

theorem reduced_valid :
    reducedEquilibrium funded row₁ row₂ ∧
    respectsZeros slopes₁ row₁ ∧ respectsZeros slopes₂ row₂ := by
  obtain ⟨hv, hw, hp, hq⟩ := funded_values
  refine ⟨⟨?_, ?_, ?_, ⟨hp.le, ?_⟩, ⟨hq.le, ?_⟩, ?_⟩, ?_, ?_⟩
  · norm_num [Layers.allocation, Layers.box, Layers.nonneg, funded, total, lengths]
  · norm_num [Layers.nonneg, row₁]
  · norm_num [Layers.nonneg, row₂]
  · intro z hz hc
    have hcap : z.a₁ ≤ 1 := hz.2.1
    change row₁.dot z ≤ 1 at hc
    rw [hv, (certificates z).1]
    linarith
  · intro z hz hc
    have hcap : z.a₁ ≤ 1 := hz.2.1
    change row₂.dot z ≤ 1 at hc
    rw [hw, (certificates z).2]
    linarith
  · norm_num [Layers.profit, clears, funded, row₁, row₂]
  · norm_num [respectsZeros, slopes₁]
  · norm_num [respectsZeros, slopes₂]

theorem collapse_valid :
    prefixFunded funded ∧ collapse funded = merged ∧ merged.allocation ∧
    merged.a + merged.b = total ∧ u₁ merged = 13 ∧ u₂ merged = 13 := by
  have hp : prefixFunded funded := fun _ => rfl
  have he : collapse funded = merged := by
    norm_num [collapse, funded, merged]
  obtain ⟨ha, _, h₁, h₂⟩ := prefix_sum funded reduced_valid.1.1 hp
  rw [he] at ha h₁ h₂
  exact ⟨hp, he, ha, by norm_num [merged, total], h₁.trans funded_values.1,
    h₂.trans funded_values.2.1⟩

noncomputable def deviation : Goods := ⟨1, 2 / 3⟩

theorem price_bounds (p q : Goods) (hq : q.nonneg)
    (hc : q.dot merged ≤ budget₂) (hm : merged.profit p q) :
    q.a ≤ 2 / 3 ∧ 1 / 3 ≤ p.a ∧ p.b ≤ 1 := by
  have hA := hm.1.2 (by norm_num [merged])
  have hB := hm.2.1
  have hqb := hq.2
  simp only [Goods.dot, merged, budget₂] at hc
  have ha : q.a ≤ 2 / 3 := by linarith
  exact ⟨ha, by linarith, by linarith⟩

theorem affordable_improvement (p q : Goods) (hq : q.nonneg)
    (hc₁ : p.dot merged ≤ budget₁) (hc₂ : q.dot merged ≤ budget₂)
    (hm : merged.profit p q) :
    deviation.allocation ∧ p.dot deviation ≤ budget₁ ∧ u₁ merged < u₁ deviation := by
  obtain ⟨_, hA, hB⟩ := price_bounds p q hq hc₂ hm
  refine ⟨?_, ?_, ?_⟩
  · norm_num [deviation, Goods.allocation, Goods.box, Goods.nonneg, total]
  · simp only [Goods.dot, merged, deviation] at hc₁ ⊢
    linarith
  · rw [collapse_valid.2.2.2.2.1]
    norm_num [u₁, deviation, f₁A, f₁B]

theorem no_support : ¬ ∃ p q : Goods, splcEquilibrium merged p q := by
  rintro ⟨p, q, _, _, hq, h₁, h₂, hm⟩
  obtain ⟨ha, hc, hbetter⟩ := affordable_improvement p q hq h₁.1 h₂.1 hm
  exact (not_lt_of_ge (h₁.2 deviation ha.1 hc)) hbetter

def balanced : Goods := ⟨1, 1⟩
noncomputable def unit₁ : Goods := ⟨1 / 5, 4 / 5⟩
noncomputable def unit₂ : Goods := ⟨4 / 5, 1 / 5⟩

theorem alternative_valid : splcEquilibrium balanced unit₁ unit₂ := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · norm_num [Goods.allocation, Goods.box, Goods.nonneg, balanced, total]
  · norm_num [Goods.nonneg, unit₁]
  · norm_num [Goods.nonneg, unit₂]
  · norm_num [Goods.dot, unit₁, balanced, budget₁]
  · intro y _ hc
    norm_num [Goods.dot, unit₁, budget₁, u₁, f₁A, f₁B, balanced] at hc ⊢
    linarith [min_le_right y.a (1 : ℝ)]
  · norm_num [Goods.dot, unit₂, balanced, budget₂]
  · intro y _ hc
    norm_num [Goods.dot, unit₂, budget₂, u₂, f₂A, f₂B, balanced] at hc ⊢
    linarith
  · norm_num [Goods.profit, clears, balanced, unit₁, unit₂]

/-- Summing a prefix-funded zero-respecting equilibrium can fail to yield
a Lindahl equilibrium allocation even when the original instance has one. -/
theorem counterexample :
    0 < budget₁ ∧ 0 < budget₂ ∧ budget₁ + budget₂ = total ∧ 0 < total ∧
    commonSubdivision ∧ allPositive slopes₁ ∧ allPositive slopes₂ ∧
    total ≤ lengths.a₁ + lengths.a₂ + lengths.b ∧ wellBehaved ∧
    reducedEquilibrium funded row₁ row₂ ∧
    respectsZeros slopes₁ row₁ ∧ respectsZeros slopes₂ row₂ ∧
    prefixFunded funded ∧ collapse funded = merged ∧ merged.allocation ∧
    merged.a + merged.b = total ∧ u₁ merged = 13 ∧ u₂ merged = 13 ∧
    (¬ ∃ p q : Goods, splcEquilibrium (collapse funded) p q) ∧
    splcEquilibrium balanced unit₁ unit₂ := by
  obtain ⟨hb, hc, he, ht, h₁, h₂, hl, hw⟩ := instance_valid
  obtain ⟨hr, hp, hq⟩ := reduced_valid
  obtain ⟨hf, hs, ha, hm, hv, hu⟩ := collapse_valid
  exact ⟨hb, hc, he, ht, subdivision_valid, h₁, h₂, hl, hw, hr, hp, hq,
    hf, hs, ha, hm, hv, hu, by rw [hs]; exact no_support, alternative_valid⟩

end SplcLayers

/-! Program (16) with two unit budgets, caps (1, 1, 2) and valuations
(8, 2, 8), (8, 8, 2). All six valuations exceed one, so the support
constraints at zero valuations are vacuous. -/
noncomputable section
namespace SplcOptimum

open Real

/-- The two rows of payments, with projects numbered from one. -/
structure Payments where
  a₁ : ℝ
  a₂ : ℝ
  a₃ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  b₃ : ℝ

def spendA (p : Payments) := p.a₁ + p.a₂ + p.a₃
def spendB (p : Payments) := p.b₁ + p.b₂ + p.b₃
def x₁ (p : Payments) := p.a₁ + p.b₁
def x₂ (p : Payments) := p.a₂ + p.b₂
def x₃ (p : Payments) := p.a₃ + p.b₃
def funding (p : Payments) := (x₁ p, x₂ p, x₃ p)

structure Feasible (p : Payments) : Prop where
  a₁ : 0 ≤ p.a₁
  a₂ : 0 ≤ p.a₂
  a₃ : 0 ≤ p.a₃
  b₁ : 0 ≤ p.b₁
  b₂ : 0 ≤ p.b₂
  b₃ : 0 ≤ p.b₃
  rowA : spendA p ≤ 1
  rowB : spendB p ≤ 1
  cap₁ : x₁ p ≤ 1
  cap₂ : x₂ p ≤ 1
  cap₃ : x₃ p ≤ 2

def payoff (v a x : ℝ) := a * (log v - log (a / x))

theorem payoff_as_log {v a x : ℝ} (hv : 0 < v) (ha : 0 ≤ a) (hax : a ≤ x) :
    payoff v a x = a * log (v * x / a) := by
  rcases ha.eq_or_lt with h | h
  · simp [payoff, ← h]
  have hx := h.trans_le hax
  rw [payoff, log_div h.ne' hx.ne', log_div (mul_pos hv hx).ne' h.ne',
    log_mul hv.ne' hx.ne']
  ring

def column (v w a b : ℝ) := payoff v a (a + b) + payoff w b (a + b)

def objective (p : Payments) :=
  column 8 8 p.a₁ p.b₁ + column 2 8 p.a₂ p.b₂ + column 8 2 p.a₃ p.b₃

def Optimal (p : Payments) : Prop :=
  Feasible p ∧ ∀ q, Feasible q → objective q ≤ objective p

def optimizer : Payments := ⟨1/2, 1/10, 2/5, 1/2, 2/5, 1/10⟩
def optimum : ℝ := 2 * log 10 + log (16/10)

theorem optimizer_feasible : Feasible optimizer := by
  constructor <;> norm_num [optimizer, spendA, spendB, x₁, x₂, x₃]

theorem optimizer_funding : funding optimizer = (1, 1/2, 1/2) := by
  norm_num [funding, x₁, x₂, x₃, optimizer]

/-- A bound together with its exact equality condition. -/
structure Sharp (l r : ℝ) (P : Prop) : Prop where
  le : l ≤ r
  eq_iff : l = r ↔ P

theorem Sharp.add {a b c d : ℝ} {P Q : Prop} (h : Sharp a b P) (k : Sharp c d Q) :
    Sharp (a + c) (b + d) (P ∧ Q) := by
  refine ⟨add_le_add h.le k.le, ?_⟩
  rw [← h.eq_iff, ← k.eq_iff]
  constructor
  · intro e
    constructor <;> linarith only [e, h.le, k.le]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem Sharp.trans {a b c : ℝ} {P Q : Prop} (h : Sharp a b P) (k : Sharp b c Q) :
    Sharp a c (P ∧ Q) := by
  refine ⟨h.le.trans k.le, ?_⟩
  rw [← h.eq_iff, ← k.eq_iff]
  constructor
  · intro e
    constructor <;> linarith only [e, h.le, k.le]
  · exact fun ⟨e, f⟩ => e.trans f

/-- At a zero payment the slack is exactly the target share v*x/s.
For positive payments apply log t ≤ t - 1 at t = (v*x/s)/a. -/
theorem payment_bound {v s a x : ℝ} (hv : 0 < v) (hs : 0 < s)
    (ha : 0 ≤ a) (hax : a ≤ x) :
    Sharp (payoff v a x) (a * log s + (v * x / s - a)) (a = v * x / s) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    have hq := div_nonneg (mul_nonneg hv.le hax) hs.le
    constructor <;> simp [payoff, hq]
  have hx := h.trans_le hax
  have hq := div_pos (mul_pos hv hx) hs
  have he : payoff v a x = a * log s + a * log (v * x / s / a) := by
    rw [payoff, log_div h.ne' hx.ne', log_div hq.ne' h.ne',
      log_div (mul_pos hv hx).ne' hs.ne', log_mul hv.ne' hx.ne']
    ring
  rw [he]
  by_cases eq : a = v * x / s
  · rw [← eq, div_self h.ne', log_one, mul_zero, sub_self]
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  have ne : v * x / s / a ≠ 1 := fun e => eq ((div_eq_one_iff_eq h.ne').mp e).symm
  have strict := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hq h) ne) h
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at strict
  have lt := add_lt_add_right strict (a * log s)
  exact ⟨lt.le, iff_of_false lt.ne eq⟩

def proportional (v w a b : ℝ) : Prop :=
  a = v * (a + b) / (v + w) ∧ b = w * (a + b) / (v + w)

theorem column_bound {v w a b : ℝ} (hv : 0 < v) (hw : 0 < w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Sharp (column v w a b) ((a + b) * log (v + w)) (proportional v w a b) := by
  have hs := add_pos hv hw
  have h := (payment_bound hv hs ha (le_add_of_nonneg_right hb)).add
    (payment_bound hw hs hb (le_add_of_nonneg_left ha))
  have sum : v * (a + b) / (v + w) + w * (a + b) / (v + w) = a + b := by
    rw [← add_div, ← add_mul, mul_div_cancel_left₀ _ hs.ne']
  have e : a * log (v + w) + (v * (a + b) / (v + w) - a) +
      (b * log (v + w) + (w * (a + b) / (v + w) - b)) = (a + b) * log (v + w) := by
    linarith only [sum]
  rw [e] at h
  exact h

def linearBound (p : Payments) :=
  x₁ p * log 16 + x₂ p * log 10 + x₃ p * log 10

def allProportional (p : Payments) : Prop :=
  (proportional 8 8 p.a₁ p.b₁ ∧ proportional 2 8 p.a₂ p.b₂) ∧
    proportional 8 2 p.a₃ p.b₃

theorem sum_bound {p : Payments} (hp : Feasible p) :
    Sharp (objective p) (linearBound p) (allProportional p) := by
  have h₁ := column_bound (v := 8) (w := 8) (by norm_num) (by norm_num) hp.a₁ hp.b₁
  have h₂ := column_bound (v := 2) (w := 8) (by norm_num) (by norm_num) hp.a₂ hp.b₂
  have h₃ := column_bound (v := 8) (w := 2) (by norm_num) (by norm_num) hp.a₃ hp.b₃
  have h := (h₁.add h₂).add h₃
  simp only [show (8 : ℝ) + 8 = 16 by norm_num, show (2 : ℝ) + 8 = 10 by norm_num,
    show (8 : ℝ) + 2 = 10 by norm_num] at h
  exact h

theorem priced_bound {a r : ℝ} (ha : a ≤ 1) (hr : 0 < r) :
    Sharp (a * r) (1 * r) (a = 1) :=
  ⟨mul_le_mul_of_nonneg_right ha hr.le, mul_left_inj' hr.ne'⟩

def tight (p : Payments) : Prop :=
  (spendA p = 1 ∧ spendB p = 1) ∧ x₁ p = 1

/-- Every unit earns log 10 and the first project earns an extra log (16/10).
Both prices are positive, forcing both budgets and the first cap to bind. -/
theorem linear_bound {p : Payments} (hp : Feasible p) :
    Sharp (linearBound p) optimum (tight p) := by
  have h₁ : 0 < log 10 := log_pos (by norm_num)
  have h₂ : 0 < log (16/10) := log_pos (by norm_num)
  have h := ((priced_bound hp.rowA h₁).add (priced_bound hp.rowB h₁)).add
    (priced_bound hp.cap₁ h₂)
  have lhs : spendA p * log 10 + spendB p * log 10 + x₁ p * log (16/10) =
      linearBound p := by
    rw [log_div (by norm_num : (16 : ℝ) ≠ 0) (by norm_num : (10 : ℝ) ≠ 0)]
    unfold linearBound spendA spendB x₁ x₂ x₃
    ring
  have rhs : 1 * log 10 + 1 * log 10 + 1 * log (16/10) = optimum := by
    unfold optimum
    ring
  rw [lhs, rhs] at h
  exact h

theorem equality_conditions (p : Payments) :
    allProportional p ∧ tight p ↔ p = optimizer := by
  constructor
  · rintro ⟨⟨⟨⟨h₁, k₁⟩, ⟨h₂, k₂⟩⟩, ⟨h₃, k₃⟩⟩, ⟨⟨u, v⟩, w⟩⟩
    unfold spendA at u
    unfold spendB at v
    unfold x₁ at w
    cases p
    unfold optimizer
    congr 1 <;> linarith only [h₁, k₁, h₂, k₂, h₃, k₃, u, v, w]
  · rintro rfl
    norm_num [allProportional, proportional, tight, spendA, spendB, x₁, optimizer]

theorem objective_bound {p : Payments} (hp : Feasible p) :
    Sharp (objective p) optimum (p = optimizer) := by
  rw [← equality_conditions]
  exact (sum_bound hp).trans (linear_bound hp)

theorem optimizer_value : objective optimizer = 2 * log 10 + log (16/10) :=
  (objective_bound optimizer_feasible).eq_iff.mpr rfl

theorem strict_optimality {p : Payments} (hp : Feasible p) (hne : p ≠ optimizer) :
    objective p < objective optimizer := by
  rw [optimizer_value]
  have h := objective_bound hp
  exact lt_of_le_of_ne h.le (fun e => hne (h.eq_iff.mp e))

theorem optimizer_optimal : Optimal optimizer := by
  refine ⟨optimizer_feasible, fun p hp => ?_⟩
  rw [optimizer_value]
  exact (objective_bound hp).le

theorem unique_optimizer (p : Payments) : Optimal p ↔ p = optimizer := by
  constructor
  · intro hp
    by_contra hne
    exact (strict_optimality hp.1 hne).not_ge (hp.2 optimizer optimizer_feasible)
  · rintro rfl
    exact optimizer_optimal

theorem unique_funding {p : Payments} (hp : Optimal p) :
    funding p = (1, 1/2, 1/2) := by
  rw [(unique_optimizer p).mp hp, optimizer_funding]

end SplcOptimum
end

/-! Relating the spending optimizer to the segment prices and original utilities. -/
noncomputable section
namespace SplcLayers

open SplcOptimum

def amounts (p : Payments) : Layers := ⟨x₁ p, x₂ p, x₃ p⟩

def contributions (z p q : Layers) : Payments :=
  ⟨p.a₁ * z.a₁, p.a₂ * z.a₂, p.b * z.b, q.a₁ * z.a₁, q.a₂ * z.a₂, q.b * z.b⟩

theorem segment_objective (p : Payments) :
    objective p =
      column slopes₁.a₁ slopes₂.a₁ p.a₁ p.b₁ +
      column slopes₁.a₂ slopes₂.a₂ p.a₂ p.b₂ +
      column slopes₁.b slopes₂.b p.a₃ p.b₃ := rfl

theorem amounts_eq {p : Payments} (hp : Optimal p) :
    amounts p = funded ∧ contributions (amounts p) row₁ row₂ = p := by
  have h : amounts p = funded :=
    congrArg (fun z : ℝ × ℝ × ℝ => Layers.mk z.1 z.2.1 z.2.2) (unique_funding hp)
  refine ⟨h, ?_⟩
  rw [h, (unique_optimizer p).mp hp]
  norm_num [contributions, funded, row₁, row₂, optimizer]

/-- The three nonempty coalitions are the two singletons and the pair.
A blocking coalition could make all members weakly better off and at least
one strictly better off using just its combined budget. -/
def inCore (x : Goods) : Prop :=
  x.allocation ∧
  (∀ y : Goods, y.box → y.a + y.b ≤ budget₁ → u₁ y ≤ u₁ x) ∧
  (∀ y : Goods, y.box → y.a + y.b ≤ budget₂ → u₂ y ≤ u₂ x) ∧
  ∀ y : Goods, y.box → y.a + y.b ≤ budget₁ + budget₂ →
    u₁ x ≤ u₁ y → u₂ x ≤ u₂ y → u₁ y ≤ u₁ x ∧ u₂ y ≤ u₂ x

theorem merged_in_core : inCore merged := by
  obtain ⟨_, _, ha, _, h₁, h₂⟩ := collapse_valid
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro y _ hy
    rw [h₁]
    unfold budget₁ at hy
    unfold u₁ f₁A f₁B
    linarith [min_le_left y.a (1 : ℝ)]
  · intro y hy hy'
    rw [h₂]
    unfold budget₂ at hy'
    unfold u₂ f₂A f₂B
    linarith [hy.1.2]
  · intro y _ hy h k
    have hsum : u₁ y + u₂ y ≤ 26 := by
      unfold budget₁ budget₂ at hy
      unfold u₁ u₂ f₁A f₁B f₂A f₂B
      linarith [min_le_right y.a (1 : ℝ)]
    constructor <;> linarith

/-- Even the unique optimal payment matrix yields an unsupported core allocation. -/
theorem optimizer_failure :
    commonSubdivision ∧ wellBehaved ∧ (∃! p : Payments, Optimal p) ∧
    (∀ p : Payments, Optimal p →
      contributions (amounts p) row₁ row₂ = p ∧
      reducedEquilibrium (amounts p) row₁ row₂ ∧
      respectsZeros slopes₁ row₁ ∧ respectsZeros slopes₂ row₂ ∧
      prefixFunded (amounts p) ∧ collapse (amounts p) = merged ∧
      inCore (collapse (amounts p)) ∧
      ¬ ∃ r s : Goods, splcEquilibrium (collapse (amounts p)) r s) ∧
    splcEquilibrium balanced unit₁ unit₂ := by
  obtain ⟨_, _, _, _, _, _, _, hw⟩ := instance_valid
  refine ⟨subdivision_valid, hw, ⟨optimizer, optimizer_optimal,
    fun p hp => (unique_optimizer p).mp hp⟩, ?_, alternative_valid⟩
  intro p hp
  obtain ⟨h, hc⟩ := amounts_eq hp
  refine ⟨hc, ?_⟩
  obtain ⟨hr, hz, hz'⟩ := reduced_valid
  obtain ⟨hf, hm, _⟩ := collapse_valid
  rw [h, hm]
  exact ⟨hr, hz, hz', hf, rfl, merged_in_core, no_support⟩

end SplcLayers
end

#print axioms SplcLayers.subdivision_valid
#print axioms SplcLayers.instance_valid
#print axioms SplcLayers.prefix_sum
#print axioms SplcLayers.certificates
#print axioms SplcLayers.funded_values
#print axioms SplcLayers.reduced_valid
#print axioms SplcLayers.collapse_valid
#print axioms SplcLayers.price_bounds
#print axioms SplcLayers.affordable_improvement
#print axioms SplcLayers.no_support
#print axioms SplcLayers.alternative_valid
#print axioms SplcLayers.counterexample
#print axioms SplcOptimum.payoff_as_log
#print axioms SplcOptimum.optimizer_feasible
#print axioms SplcOptimum.optimizer_funding
#print axioms SplcOptimum.Sharp.add
#print axioms SplcOptimum.Sharp.trans
#print axioms SplcOptimum.payment_bound
#print axioms SplcOptimum.column_bound
#print axioms SplcOptimum.sum_bound
#print axioms SplcOptimum.priced_bound
#print axioms SplcOptimum.linear_bound
#print axioms SplcOptimum.equality_conditions
#print axioms SplcOptimum.objective_bound
#print axioms SplcOptimum.optimizer_value
#print axioms SplcOptimum.strict_optimality
#print axioms SplcOptimum.optimizer_optimal
#print axioms SplcOptimum.unique_optimizer
#print axioms SplcOptimum.unique_funding
#print axioms SplcLayers.segment_objective
#print axioms SplcLayers.amounts_eq
#print axioms SplcLayers.merged_in_core
#print axioms SplcLayers.optimizer_failure
