import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A public-goods market on a directed graph. The two auxiliary buyers on each
edge pay a single personal price per project, even across a change of slope. -/
noncomputable section
namespace ThresholdMarket

def R : ℝ := 10 ^ 9
def c : ℝ := 1 / 10 ^ 6
def d : ℝ := 1 / 1000
def leak : ℝ := 1 / 10 ^ 30
def tol : ℝ := 1 / 10 ^ 13
def err : ℝ := 1 / 10 ^ 40

variable {V E : Type}

/-- The three blocks are vertex buyers, edge buyers K and edge buyers H. -/
abbrev Person (V E : Type) := V ⊕ E ⊕ E

/-- The three blocks are vertex levels, reservoirs and edge projects. -/
abbrev Good (V E : Type) := V ⊕ V ⊕ E

abbrev P (v : V) : Person V E := .inl v
abbrev K (e : E) : Person V E := .inr (.inl e)
abbrev H (e : E) : Person V E := .inr (.inr e)
abbrev X (v : V) : Good V E := .inl v
abbrev U (v : V) : Good V E := .inr (.inl v)
abbrev Q (e : E) : Good V E := .inr (.inr e)

def budget : Person V E → ℝ
  | .inl _ => R
  | .inr (.inl _) => 1 - c
  | .inr (.inr _) => 4 * c

def box {J : Type} (T : ℝ) (z : J → ℝ) : Prop := ∀ j, 0 ≤ z j ∧ z j ≤ T

def cost {J : Type} [Fintype J] (p z : J → ℝ) := ∑ j, p j * z j

variable [Fintype V] [Fintype E] [DecidableEq V]

def enter (head : E → V) (v : V) := Finset.univ.filter (fun e => head e = v)

structure Graph (V E : Type) [Fintype E] [DecidableEq V] where
  tail : E → V
  head : E → V
  out_two : ∀ v, (enter tail v).card ≤ 2
  in_two : ∀ v, (enter head v).card ≤ 2
  two : ∃ v w : V, v ≠ w

def population (V E : Type) [Fintype V] [Fintype E] : ℝ := Fintype.card (Person V E)
def money (V E : Type) [Fintype V] [Fintype E] : ℝ := ∑ i : Person V E, budget i

def A (G : Graph V E) (v : V) :=
  1 - (enter G.tail v).card * c + (1 / 2 - 3 * (enter G.head v).card) * (c * d)

/-- Uncapped linear slopes. -/
def line (G : Graph V E) : Person V E → Good V E → ℝ
  | .inl v, .inr (.inl w) => if w = v then 1 else 0
  | .inr (.inl e), .inl u => if G.tail e = u then c else 0
  | .inr (.inl e), .inr (.inr f) => by classical exact if f = e then 1 else 0
  | .inr (.inr e), .inr (.inl v) => if G.head e = v then 1 / R else 0
  | _, _ => 0

/-- Additional slope below the unit breakpoint. -/
def kink (G : Graph V E) : Person V E → Good V E → ℝ
  | .inl v, .inl w => if w = v then A G v else 0
  | .inr (.inr e), .inl v => if G.head e = v then d else 0
  | .inr (.inr e), .inr (.inr f) => by classical exact if f = e then 5 else 0
  | _, _ => 0

def value (G : Graph V E) (i : Person V E) (j : Good V E) (t : ℝ) :=
  line G i j * t + kink G i j * min t 1

def util (G : Graph V E) (i : Person V E) (z : Good V E → ℝ) :=
  ∑ j, value G i j (z j)

/-- The additive definition with actual project prices and the entire individual box. -/
structure Approx (G : Graph V E) (ε : ℝ) (z : Good V E → ℝ)
    (p : Person V E → Good V E → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ p i j
  feasible : box (money V E) z
  total : (∑ j, z j) ≤ money V E + ε
  affordable : ∀ i, cost (p i) z ≤ budget i
  demand : ∀ i y, box (money V E) y → cost (p i) y ≤ budget i →
    util G i y ≤ util G i z + ε
  upper : ∀ j, (∑ i, p i j) ≤ 1
  lower : ∀ j, z j * (1 - ∑ i, p i j) ≤ ε

def Accurate (V E : Type) [Fintype V] [Fintype E] (ε : ℝ) : Prop :=
  0 ≤ ε ∧ population V E * ε ≤ err

def Threshold (G : Graph V E) (y : V → ℝ) : Prop :=
  ∀ v, (0 ≤ y v ∧ y v ≤ 1) ∧
    ((∑ e ∈ enter G.head v, y (G.tail e)) < 2 / 5 → 9 / 10 ≤ y v) ∧
    (3 / 5 < (∑ e ∈ enter G.head v, y (G.tail e)) → y v ≤ 1 / 10)

def decode (z : Good V E → ℝ) (v : V) := min (z (X v)) 1

end ThresholdMarket
end

namespace ThresholdMarket
noncomputable section

theorem budget_support {X : Type} (D : Set X) (cost util : X → ℝ) (b A : ℝ)
    (hzero : ∃ z ∈ D, cost z < b)
    (hmix : ∀ y ∈ D, ∀ z ∈ D, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ∃ x ∈ D, cost x = u * cost y + v * cost z ∧ u * util y + v * util z ≤ util x)
    (hbest : ∀ x ∈ D, cost x ≤ b → util x ≤ A) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ y ∈ D, util y - A ≤ l * (cost y - b) := by
  let S : Set ℝ := {r | r = 0 ∨ ∃ y ∈ D, b < cost y ∧ r = (util y - A) / (cost y - b)}
  have h0 : (0 : ℝ) ∈ S := Or.inl rfl
  -- Mixing to the budget turns each strictly affordable point into an upper bound.
  have hupper (z : X) (hz : z ∈ D) (hzb : cost z < b) :
      (A - util z) / (b - cost z) ∈ upperBounds S := by
    intro r hr
    rcases hr with rfl | ⟨y, hy, hyb, rfl⟩
    · exact div_nonneg (sub_nonneg.mpr (hbest z hz hzb.le)) (sub_nonneg.mpr hzb.le)
    have hd : 0 < cost y - cost z := sub_pos.mpr (hzb.trans hyb)
    have hu := sub_pos.mpr hzb
    have hv := sub_pos.mpr hyb
    obtain ⟨x, hx, hcost, hutil⟩ := hmix y hy z hz
      ((b - cost z) / (cost y - cost z)) ((cost y - b) / (cost y - cost z))
      (div_nonneg hu.le hd.le) (div_nonneg hv.le hd.le) (by
        rw [← add_div, div_eq_iff hd.ne']
        ring)
    have hxb : cost x = b := by
      rw [hcost, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
      ring
    have hA := hutil.trans (hbest x hx hxb.le)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd] at hA
    rw [div_le_div_iff₀ hv hu]
    linarith only [hA]
  obtain ⟨z, hz, hzb⟩ := hzero
  have hb : BddAbove S := ⟨_, hupper z hz hzb⟩
  refine ⟨sSup S, le_csSup hb h0, ?_⟩
  intro y hy
  rcases lt_trichotomy (cost y) b with h | h | h
  · have hle := csSup_le (Set.nonempty_of_mem h0) (hupper y hy h)
    linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hle]
  · rw [h, sub_self, mul_zero]
    exact sub_nonpos.mpr (hbest y hy h.le)
  · apply (div_le_iff₀ (sub_pos.mpr h)).mp
    exact le_csSup hb (Or.inr ⟨y, hy, h, rfl⟩)

end
end ThresholdMarket

/-! Bounds for the threshold market and slack in every individual box. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type}

theorem budget_pos (i : Person V E) : 0 < budget i := by
  rcases i with v | e | e <;> norm_num [budget, c, R]

variable [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] in

theorem A_bound (G : Graph V E) (v : V) : 0 < A G v ∧ A G v ≤ 2 := by
  have hout : ((enter G.tail v).card : ℝ) ≤ 2 := by exact_mod_cast G.out_two v
  have hin : ((enter G.head v).card : ℝ) ≤ 2 := by exact_mod_cast G.in_two v
  have hout₀ : (0 : ℝ) ≤ (enter G.tail v).card := Nat.cast_nonneg _
  have hin₀ : (0 : ℝ) ≤ (enter G.head v).card := Nat.cast_nonneg _
  norm_num [A, c, d]
  constructor <;> linarith

omit [Fintype V] in
theorem kink_nonneg (G : Graph V E) (i : Person V E) (j : Good V E) :
    0 ≤ kink G i j := by
  rcases i with v | e | e <;> rcases j with w | w | f <;> simp [kink]
  · split
    · exact (A_bound G v).1.le
    · exact le_rfl
  · split <;> norm_num [d]
  · split <;> norm_num

omit [Fintype V] in
theorem full_slope (G : Graph V E) (i : Person V E) :
    ∃ j, 1 / R ≤ line G i j ∧ kink G i j = 0 := by
  rcases i with v | e | e
  · exact ⟨U v, by norm_num [U, line, kink, R]⟩
  · exact ⟨Q e, by norm_num [Q, line, kink, R]⟩
  · exact ⟨U (G.head e), by simp [line, kink]⟩

variable {G : Graph V E} {ε : ℝ} {z : Good V E → ℝ}
    {p : Person V E → Good V E → ℝ}

theorem Accurate.small (h : Accurate V E ε) (G : Graph V E) : ε ≤ err := by
  obtain ⟨v, _, _⟩ := G.two
  have hpop : 1 ≤ population V E := by
    unfold population
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨(P v : Person V E)⟩)
  exact (le_mul_of_one_le_left h.1 hpop).trans h.2

theorem Approx.price_le (h : Approx G ε z p) (i : Person V E) (j : Good V E) :
    p i j ≤ 1 := by
  exact (Finset.single_le_sum (f := fun k => p k j) (fun k _ => h.nonneg k j)
    (Finset.mem_univ i)).trans (h.upper j)

private theorem bounds_util (G : Graph V E) (v : V) (y : Good V E → ℝ) :
    util G (P v) y = A G v * min (y (X v)) 1 + y (U v) := by
  simp [util, Fintype.sum_sum_type, value, line, kink, P, X, U, ite_mul]

/-- A vertex buyer can spend the entire budget on its reservoir. -/
theorem Approx.funding_floor (h : Approx G ε z p) (ha : Accurate V E ε) (v : V) :
    R - 3 ≤ z (U v) := by
  classical
  have hR : 0 ≤ R := by norm_num [R]
  have hmoney : R ≤ money V E :=
    Finset.single_le_sum (f := budget) (fun i _ => (budget_pos i).le)
      (Finset.mem_univ (P v : Person V E))
  let y : Good V E → ℝ := fun j => if j = U v then R else 0
  have hy : box (money V E) y := by
    intro j
    unfold y
    split
    · exact ⟨hR, hmoney⟩
    · exact ⟨le_rfl, hR.trans hmoney⟩
  have hc : cost (p (P v)) y ≤ R := by
    simp [cost, y, mul_ite]
    exact mul_le_of_le_one_left hR (h.price_le _ _)
  have hu := h.demand (P v) y hy hc
  rw [bounds_util, bounds_util] at hu
  simp [y, X, U] at hu
  have hA := A_bound G v
  have hk := mul_le_of_le_one_right hA.1.le (min_le_right (z (X v)) 1)
  have he := ha.small G
  norm_num [err] at he
  linarith [hA.2]

/-- A distinct reservoir absorbs enough funding to leave a unit of slack. -/
theorem Approx.room (h : Approx G ε z p) (ha : Accurate V E ε) (j : Good V E) :
    z j + 1 ≤ money V E := by
  classical
  obtain ⟨v, w, hvw⟩ := G.two
  have hd : ∃ u : V, j ≠ U u := by
    by_cases hj : j = U v
    · exact ⟨w, by simp [hj, U, hvw]⟩
    · exact ⟨v, hj⟩
  obtain ⟨u, hu⟩ := hd
  have hpair : z j + z (U u) ≤ money V E + ε := by
    calc
      _ = ∑ k ∈ ({j, U u} : Finset (Good V E)), z k := by simp [hu]
      _ ≤ ∑ k, z k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => (h.feasible k).1)
      _ ≤ _ := h.total
  have hf := h.funding_floor ha u
  have he := ha.small G
  norm_num [R] at hf
  norm_num [err] at he
  linarith

end ThresholdMarket
end

/-! Market legality and a positive accuracy parameter for the reduction. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

structure Legal (G : Graph V E) : Prop where
  high : 1 < money V E
  budgets : ∀ i : Person V E, 0 < budget i
  slopes : ∀ i j, 0 ≤ line G i j ∧ 0 ≤ kink G i j
  covered : ∀ j, ∃ i, 0 < line G i j + kink G i j
  full : ∀ i, ∃ j, 1 / R ≤ line G i j ∧ kink G i j = 0
  first : ∀ i j x, x ≤ 1 → value G i j x = (line G i j + kink G i j) * x
  last : ∀ i j x, 1 ≤ x → value G i j x = line G i j * x + kink G i j

theorem legal (G : Graph V E) : Legal G where
  high := by
    obtain ⟨v, _, _⟩ := G.two
    have hm : R ≤ money V E :=
      Finset.single_le_sum (f := budget) (fun i _ => (budget_pos i).le)
        (Finset.mem_univ (P v : Person V E))
    exact lt_of_lt_of_le (by norm_num [R]) hm
  budgets := budget_pos
  slopes := by
    intro i j
    refine ⟨?_, kink_nonneg G i j⟩
    rcases i with v | e | e <;> rcases j with w | w | f <;> simp [line]
    all_goals split <;> norm_num [c, R]
  covered := by
    intro j
    rcases j with v | v | e
    · exact ⟨P v, by simpa [P, line, kink] using (A_bound G v).1⟩
    · exact ⟨P v, by simp [line, kink]⟩
    · exact ⟨K e, by simp [line, kink]⟩
  full := full_slope G
  first := by
    intro i j x hx
    rw [value, min_eq_left hx, add_mul]
  last := by
    intro i j x hx
    rw [value, min_eq_right hx, mul_one]

theorem accuracy (G : Graph V E) :
    0 < err / population V E ∧ Accurate V E (err / population V E) := by
  obtain ⟨v, _, _⟩ := G.two
  have hp : 0 < population V E := by
    unfold population
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(P v : Person V E)⟩
  have hε := div_pos (show 0 < err by norm_num [err]) hp
  exact ⟨hε, hε.le, by rw [mul_comm, div_mul_cancel₀ _ hp.ne']⟩

end ThresholdMarket
end

/-! Personal bids from a supporting line for each buyer's budget problem. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {ε : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}

structure Bids (G : Graph V E) (ε : ℝ) (z : Good V E → ℝ)
    (p : Person V E → Good V E → ℝ) (t : Person V E → ℝ) : Prop where
  approx : Approx G ε z p
  acc : Accurate V E ε
  pos : ∀ i, 0 < t i
  test : ∀ i y, box (money V E) y →
    budget i + t i * (util G i y - util G i z) ≤ cost (p i) y + 2 * R * ε
  unit : ∀ i j u, 0 ≤ u → u ≤ money V E →
    t i * (value G i j u - value G i j (z j)) - p i j * (u - z j) ≤ 2 * R * ε

private theorem bid_shift (h : Approx G ε z p) (i : Person V E) (j : Good V E)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ money V E) :
    ∃ y, box (money V E) y ∧
      util G i y - util G i z = value G i j u - value G i j (z j) ∧
      cost (p i) y - cost (p i) z = p i j * (u - z j) := by
  classical
  let y := Function.update z j u
  have hd (f : Good V E → ℝ → ℝ) :
      (∑ k, f k (y k)) - (∑ k, f k (z k)) = f j u - f j (z j) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [y]
    · intro k _ hk
      simp [y, hk]
    · simp
  refine ⟨y, ?_, hd (value G i), ?_⟩
  · intro k
    by_cases hk : k = j
    · subst k
      simpa [y] using And.intro hu hu'
    · simpa [y, hk] using h.feasible k
  · rw [mul_sub]
    exact hd (fun k x => p i k * x)

private theorem bid_mix (G : Graph V E) (i : Person V E) (q : Good V E → ℝ)
    (y : Good V E → ℝ) (hy : box (money V E) y)
    (w : Good V E → ℝ) (hw : box (money V E) w)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) :
    ∃ x, box (money V E) x ∧ cost q x = u * cost q y + v * cost q w ∧
      u * util G i y + v * util G i w ≤ util G i x := by
  refine ⟨fun j => u * y j + v * w j, ?_, ?_, ?_⟩
  · intro j
    refine ⟨add_nonneg (mul_nonneg hu (hy j).1) (mul_nonneg hv (hw j).1), ?_⟩
    apply (add_le_add (mul_le_mul_of_nonneg_left (hy j).2 hu)
      (mul_le_mul_of_nonneg_left (hw j).2 hv)).trans
    rw [← add_mul, hs, one_mul]
  · unfold cost
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · unfold util
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hm : u * min (y j) 1 + v * min (w j) 1 ≤ min (u * y j + v * w j) 1 := by
      refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)) ?_
      apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)).trans
      simpa using hs.le
    unfold value
    linarith only [mul_le_mul_of_nonneg_left hm (kink_nonneg G i j)]

private theorem bid_person (h : Approx G ε z p) (ha : Accurate V E ε) (i : Person V E) :
    ∃ t : ℝ, 0 < t ∧ ∀ y, box (money V E) y →
      budget i + t * (util G i y - util G i z) ≤ cost (p i) y + 2 * R * ε := by
  have hzero : ∃ y, box (money V E) y ∧ cost (p i) y < budget i := by
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, ?_⟩, ?_⟩
    · exact Finset.sum_nonneg (fun k _ => (budget_pos k).le)
    · simpa [cost] using budget_pos i
  obtain ⟨l, hl, hs⟩ := budget_support {y | box (money V E) y} (cost (p i))
    (util G i) (budget i) (util G i z + ε) hzero (bid_mix G i (p i)) (h.demand i)
  -- Raising one uncapped project by a unit costs at most one extra dollar.
  obtain ⟨j, hj, hk⟩ := full_slope G i
  obtain ⟨x, hx, hdu, hdc⟩ := bid_shift h i j (z j + 1)
    (add_nonneg (h.feasible j).1 zero_le_one) (h.room ha j)
  simp [value, hk, mul_add] at hdu
  simp at hdc
  have hcost : cost (p i) x - budget i ≤ 1 := by
    linarith only [hdc, h.affordable i, h.price_le i j]
  have hlower : 1 / (2 * R) ≤ l := by
    have hsx := (hs x hx).trans (mul_le_mul_of_nonneg_left hcost hl)
    have he := ha.small G
    norm_num [R, err] at hj he ⊢
    linarith only [hj, he, hsx, hdu]
  have hlpos : 0 < l := lt_of_lt_of_le (by norm_num [R]) hlower
  have hrec : l⁻¹ ≤ 2 * R := by
    rw [← one_div, div_le_iff₀ hlpos]
    norm_num [R] at hlower ⊢
    linarith only [hlower]
  refine ⟨l⁻¹, inv_pos.mpr hlpos, ?_⟩
  intro y hy
  have hy' := mul_le_mul_of_nonneg_left (hs y hy) (inv_nonneg.mpr hl)
  rw [← mul_assoc, inv_mul_cancel₀ hlpos.ne', one_mul] at hy'
  linarith only [hy', mul_le_mul_of_nonneg_right hrec ha.1]

theorem Approx.bids (h : Approx G ε z p) (ha : Accurate V E ε) :
    ∃ t, Bids G ε z p t := by
  let t := fun i => Classical.choose (bid_person h ha i)
  have ht (i : Person V E) := Classical.choose_spec (bid_person h ha i)
  refine ⟨t, h, ha, fun i => (ht i).1, fun i => (ht i).2, ?_⟩
  intro i j u hu hu'
  obtain ⟨y, hy, hdu, hdc⟩ := bid_shift h i j u hu hu'
  have htest : budget i + t i * (util G i y - util G i z) ≤
      cost (p i) y + 2 * R * ε := (ht i).2 y hy
  rw [← hdu, ← hdc]
  linarith only [htest, h.affordable i]

end ThresholdMarket
end

/-! Single-project payment bounds from personal bid tests. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {ε : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}
    {t : Person V E → ℝ}

theorem Bids.margin (h : Bids G ε z p t) : 2 * R * ε ≤ leak := by
  exact (mul_le_mul_of_nonneg_left (h.acc.small G) (by norm_num [R] : 0 ≤ 2 * R)).trans
    (by norm_num [R, err, leak])

theorem Bids.total_margin (h : Bids G ε z p t) :
    (∑ _i : Person V E, 2 * R * ε) ≤ leak := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change population V E * (2 * R * ε) ≤ leak
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h.acc.2 (by norm_num [R] : 0 ≤ 2 * R)).trans
    (by norm_num [R, err, leak])

theorem Bids.single (h : Bids G ε z p t) (i : Person V E) (j : Good V E) :
    p i j * z j ≤ budget i := by
  exact (Finset.single_le_sum (f := fun k => p i k * z k)
    (fun k _ => mul_nonneg (h.approx.nonneg i k) (h.approx.feasible k).1)
    (Finset.mem_univ j)).trans (h.approx.affordable i)

theorem Bids.payment_upper (h : Bids G ε z p t) (i : Person V E) (j : Good V E) :
    p i j * z j ≤ t i * value G i j (z j) + 2 * R * ε := by
  have hj := h.approx.feasible j
  have hu := h.unit i j 0 le_rfl (hj.1.trans hj.2)
  have hz : value G i j 0 = 0 := by simp [value]
  rw [hz] at hu
  linarith only [hu]

theorem Bids.linear_lower (h : Bids G ε z p t) (i : Person V E) (j : Good V E)
    (hk : kink G i j = 0) : t i * line G i j - 2 * R * ε ≤ p i j := by
  have hu := h.unit i j (z j + 1) (add_nonneg (h.approx.feasible j).1 zero_le_one)
    (h.approx.room h.acc j)
  simp only [value, hk, zero_mul, add_zero] at hu
  linarith only [hu]

theorem Bids.at_one (h : Bids G ε z p t) (i : Person V E) (j : Good V E) :
    t i * (value G i j 1 - value G i j (z j)) - p i j * (1 - z j) ≤ 2 * R * ε := by
  exact h.unit i j 1 zero_le_one
    ((le_add_of_nonneg_left (h.approx.feasible j).1).trans (h.approx.room h.acc j))

theorem Bids.tail (h : Bids G ε z p t) (i : Person V E) (j : Good V E)
    (hx : 1 ≤ z j) : (p i j - t i * line G i j) * (z j - 1) ≤ 2 * R * ε := by
  have hu := h.at_one i j
  simp only [value, min_self, min_eq_right hx] at hu
  linarith only [hu]

end ThresholdMarket
end

/-! Each edge buyer spends nearly its entire budget on the projects it values. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {ε : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}
    {t : Person V E → ℝ}

private theorem Bids.row_bounds (h : Bids G ε z p t) (i : Person V E)
    (s : Finset (Good V E)) (hs : ∀ j, j ∉ s → line G i j = 0 ∧ kink G i j = 0) :
    budget i - 2 * R * ε ≤ ∑ j ∈ s, p i j * z j ∧
    (∑ j ∈ s, p i j * z j) ≤ budget i := by
  classical
  let y := fun j => if j ∈ s then z j else 0
  have hy : box (money V E) y := by
    intro j
    by_cases hj : j ∈ s
    · simpa [y, hj] using h.approx.feasible j
    · simp [y, hj, (h.approx.feasible j).1.trans (h.approx.feasible j).2]
  have hu : util G i y = util G i z := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ s
    · simp [y, hj]
    · simp [value, (hs j hj).1, (hs j hj).2]
  have hc : cost (p i) y = ∑ j ∈ s, p i j * z j := by
    unfold cost
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (f := fun j => p i j * y j) (by intro j _ hj; simp [y, hj])]
    exact Finset.sum_congr rfl (fun j hj => by simp [y, hj])
  constructor
  · have ht := h.test i y hy
    rw [hu, sub_self, mul_zero, add_zero, hc] at ht
    exact sub_le_iff_le_add.mpr ht
  · apply le_trans _ (h.approx.affordable i)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun j _ _ => mul_nonneg (h.approx.nonneg i j) (h.approx.feasible j).1)

theorem Bids.K_rows (h : Bids G ε z p t) (e : E) :
    let a := p (K e) (Q e) * z (Q e) + p (K e) (X (G.tail e)) * z (X (G.tail e))
    1 - c - 2 * R * ε ≤ a ∧ a ≤ 1 - c := by
  classical
  have hb := h.row_bounds (K e) {Q e, X (G.tail e)} (by
    rintro (v | v | f) hj
    · simp [Q, X] at hj
      simp [line, kink, Ne.symm hj]
    · simp [line, kink]
    · simp [Q, X] at hj
      simp [line, kink, hj])
  simpa [Q, X, K, budget] using hb

theorem Bids.H_rows (h : Bids G ε z p t) (e : E) :
    let a := p (H e) (Q e) * z (Q e) + p (H e) (U (G.head e)) * z (U (G.head e)) +
      p (H e) (X (G.head e)) * z (X (G.head e))
    4 * c - 2 * R * ε ≤ a ∧ a ≤ 4 * c := by
  classical
  have hb := h.row_bounds (H e) {Q e, U (G.head e), X (G.head e)} (by
    rintro (v | v | f) hj <;> simp [Q, U, X] at hj
    · simp [line, kink, Ne.symm hj]
    · simp [line, kink, Ne.symm hj]
    · simp [line, kink, hj])
  simpa [Q, U, X, H, budget, add_assoc] using hb

end ThresholdMarket
end

/-! The project budget bounds and the flat tails beyond a unit breakpoint. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {ε : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}
    {t : Person V E → ℝ}

theorem Bids.K_bound (h : Bids G ε z p t) (e : E) :
    0 < t (K e) ∧ t (K e) ≤ 1 + leak := by
  have hp := h.linear_lower (K e) (Q e) (by simp [kink])
  simp [line] at hp
  exact ⟨h.pos _, by linarith only [h.approx.price_le (K e) (Q e), hp, h.margin]⟩

private theorem Bids.above_unit (h : Bids G ε z p t) (j : Good V E)
    (hx : 1 + tol < z j) (m : Person V E → ℝ)
    (hm : (∑ i, m i) ≤ 1 - c)
    (hb : ∀ i, (p i j - m i) * (z j - 1) ≤ 2 * R * ε) : False := by
  have hd := sub_nonneg.mpr (h.approx.upper j)
  have he := h.acc.small G
  have hx' : 1 ≤ z j := by unfold tol at hx; linarith
  have hl : 1 - (∑ i, p i j) ≤ ε :=
    (le_mul_of_one_le_left hd hx').trans (h.approx.lower j)
  have hi : c / 2 ≤ ∑ i, (p i j - m i) := by
    rw [Finset.sum_sub_distrib]
    unfold err at he
    unfold c at hm ⊢
    linarith only [he, hm, hl]
  have hs := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans h.total_margin
  rw [← Finset.sum_mul] at hs
  have hc : (c / 2) * tol ≤ leak :=
    (mul_le_mul hi (by linarith only [hx] : tol ≤ z j - 1)
      (by norm_num [tol]) ((by norm_num [c] : 0 ≤ c / 2).trans hi)).trans hs
  norm_num [c, tol, leak] at hc

theorem Bids.X_box (h : Bids G ε z p t) (v : V) :
    0 ≤ z (X v) ∧ z (X v) ≤ 1 + tol := by
  refine ⟨(h.approx.feasible _).1, ?_⟩
  by_contra! hx
  have heq : (∑ i, t i * line G i (X v)) = ∑ e ∈ enter G.tail v, t (K e) * c := by
    simp [Fintype.sum_sum_type, line, X, K, enter, Finset.sum_filter, mul_ite]
  apply h.above_unit (X v) hx (fun i => t i * line G i (X v))
  · rw [heq]
    calc
      _ ≤ ∑ _e ∈ enter G.tail v, (1 + leak) * c :=
        Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_right (h.K_bound e).2 (by norm_num [c])
      _ = ((enter G.tail v).card : ℝ) * ((1 + leak) * c) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((1 + leak) * c) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast G.out_two v) (by norm_num [leak, c])
      _ ≤ _ := by norm_num [leak, c]
  · intro i
    exact h.tail i _ (by unfold tol at hx; linarith only [hx])

omit [Fintype V] in
private theorem other_flat (G : Graph V E) (e : E) (i : Person V E) (hi : i ≠ K e) :
    line G i (Q e) = 0 := by
  rcases i with v | f | f
  · rfl
  · have hef : e ≠ f := fun he => hi (by rw [he])
    simp [line, hef]
  · rfl

theorem Bids.Q_box (h : Bids G ε z p t) (e : E) :
    0 ≤ z (Q e) ∧ z (Q e) ≤ 1 + tol := by
  classical
  refine ⟨(h.approx.feasible _).1, ?_⟩
  by_contra! hx
  have hq : 1 ≤ z (Q e) := by unfold tol at hx; linarith only [hx]
  apply h.above_unit (Q e) hx (fun i => if i = K e then p i (Q e) else 0)
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (le_mul_of_one_le_right (h.approx.nonneg _ _) hq).trans (h.single _ _)
  · intro i
    split
    · simp only [sub_self, zero_mul]
      exact mul_nonneg (by norm_num [R]) h.acc.1
    · rename_i hi
      have ht := h.tail i _ hq
      rw [other_flat G e i hi, mul_zero] at ht
      exact ht

/-- Only K and H on the edge value Q. The sum of all other payments is tiny. -/
theorem Bids.Q_funding (h : Bids G ε z p t) (e : E) :
    let q := z (Q e)
    let a := p (K e) (Q e) * q + p (H e) (Q e) * q
    q - 2 * leak ≤ a ∧ a ≤ q := by
  classical
  let s : Finset (Person V E) := {K e, H e}
  let f := fun i => p i (Q e) * z (Q e)
  have hn : ∀ i, 0 ≤ f i := fun i =>
    mul_nonneg (h.approx.nonneg i _) (h.approx.feasible _).1
  have hs : (∑ i ∈ s, f i) = p (K e) (Q e) * z (Q e) + p (H e) (Q e) * z (Q e) := by
    simp [s, f, K, H]
  dsimp only
  rw [← hs]
  constructor
  · have hi : ∀ i, f i ≤ (if i ∈ s then f i else 0) + 2 * R * ε := by
      intro i
      split
      · exact le_add_of_nonneg_right (mul_nonneg (by norm_num [R]) h.acc.1)
      · rename_i hne
        have hk := other_flat G e i (fun he => hne (by simp [s, he]))
        have hl : kink G i (Q e) = 0 := by
          rcases i with v | f | f
          · rfl
          · rfl
          · have hef : e ≠ f := fun he => hne (by simp [s, he, H])
            simp [kink, hef]
        simpa only [f, value, hk, hl, zero_mul, add_zero, mul_zero, zero_add] using
          h.payment_upper i (Q e)
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at ht
    have hfs : Finset.univ.filter (fun i => i ∈ s) = s := by ext i; simp
    rw [hfs] at ht
    have he := h.acc.small G
    have hel : ε ≤ leak := he.trans (by norm_num [err, leak])
    have hpaid : z (Q e) - ε ≤ ∑ i, f i := by
      unfold f
      rw [← Finset.sum_mul]
      linarith only [h.approx.lower (Q e)]
    linarith only [hpaid, ht, h.total_margin, hel]
  · calc
      _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hn i)
      _ ≤ _ := by
        unfold f
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (h.approx.feasible _).1 (h.approx.upper _)

end ThresholdMarket
end

/-! Reservoir funding and its consequences for vertex and incoming edge bids. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {ε : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}
    {t : Person V E → ℝ}

/-- Apart from the vertex buyer, only incoming H buyers can fund the reservoir
beyond the total error allowance. -/
private theorem reservoir_payment (h : Bids G ε z p t) (v : V) :
    z (U v) ≤ p (P v) (U v) * z (U v) + 8 * c + 2 * leak := by
  let cap : Person V E → ℝ := Sum.elim
    (fun w => if w = v then p (P v) (U v) * z (U v) else 0)
    (Sum.elim (fun _ => 0) (fun e => if G.head e = v then 4 * c else 0))
  have hm : 0 ≤ 2 * R * ε := mul_nonneg (by norm_num [R]) h.acc.1
  have hs : (∑ i, (p i (U v) * z (U v) - 2 * R * ε)) ≤ ∑ i, cap i := by
    apply Finset.sum_le_sum
    intro i _
    have hu := h.payment_upper i (U v)
    rcases i with w | e | e
    · by_cases hw : w = v
      · subst w
        simpa [cap, P] using sub_le_self (p (P v) (U v) * z (U v)) hm
      · simp [value, line, kink, U, Ne.symm hw] at hu
        simpa [cap, hw] using sub_nonpos.mpr hu
    · simp [value, line, kink, U] at hu
      simpa [cap] using sub_nonpos.mpr hu
    · by_cases he : G.head e = v
      · simpa [cap, he, H, budget] using
          (sub_le_self _ hm).trans (h.single (H e) (U v))
      · simp [value, line, kink, U, he] at hu
        simpa [cap, he] using sub_nonpos.mpr hu
  have hcap : (∑ i, cap i) =
      p (P v) (U v) * z (U v) + ((enter G.head v).card : ℝ) * (4 * c) := by
    simp [cap, Fintype.sum_sum_type, ← Finset.sum_filter, enter]
  rw [hcap, Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  have hin : ((enter G.head v).card : ℝ) ≤ 2 := by exact_mod_cast G.in_two v
  have hb := mul_le_mul_of_nonneg_right hin (by norm_num [c] : 0 ≤ 4 * c)
  have he : ε ≤ leak := (h.acc.small G).trans (by norm_num [err, leak])
  linarith only [hs, hb, he, h.total_margin, h.approx.lower (U v)]

theorem Bids.reservoir (h : Bids G ε z p t) (v : V) :
    R - 3 ≤ z (U v) ∧ z (U v) ≤ R + 1 := by
  refine ⟨h.approx.funding_floor h.acc v, ?_⟩
  have hu : p (P v) (U v) * z (U v) ≤ R := h.single (P v) (U v)
  have he : 8 * c + 2 * leak ≤ 1 := by norm_num [c, leak]
  linarith only [reservoir_payment h v, hu, he]

theorem Bids.P_bound (h : Bids G ε z p t) (v : V) :
    |t (P v) - 1| ≤ 1 / 10^14 := by
  apply abs_le.mpr
  constructor
  · have hu := h.payment_upper (P v) (U v)
    simp [value, P, U, line, kink] at hu
    have hp : z (U v) ≤ t (P v) * z (U v) + 8 * c + 3 * leak := by
      linarith only [reservoir_payment h v, hu, h.margin]
    apply le_of_not_gt
    intro hlt
    have hm := mul_le_mul_of_nonneg_right hlt.le (h.approx.feasible (U v)).1
    have hr := (h.reservoir v).1
    norm_num [R, c, leak] at hr hp
    linarith only [hm, hr, hp]
  · have hl := h.linear_lower (P v) (U v) (by simp [kink])
    simp [P, U, line] at hl
    have he : leak ≤ 1 / 10^14 := by norm_num [leak]
    linarith only [hl, h.approx.price_le (P v) (U v), h.margin, he]

theorem Bids.H_bound (h : Bids G ε z p t) (e : E) :
    0 < t (H e) ∧ t (H e) ≤ 5*c := by
  refine ⟨h.pos _, ?_⟩
  have hl := h.linear_lower (H e) (U (G.head e)) (by simp [kink])
  rw [show line G (H e) (U (G.head e)) = 1 / R by simp [line]] at hl
  have ht : t (H e) * (1 / R) - leak ≤ p (H e) (U (G.head e)) := by
    linarith only [hl, h.margin]
  have hs : (t (H e) * (1 / R) - leak) * (R - 3) ≤ 4 * c :=
    (mul_le_mul_of_nonneg_right ht (by norm_num [R] : 0 ≤ R - 3)).trans
      ((mul_le_mul_of_nonneg_left (h.reservoir (G.head e)).1
        (h.approx.nonneg (H e) (U (G.head e)))).trans (h.single (H e) (U (G.head e))))
  norm_num [R, c, leak] at hs ⊢
  linarith only [hs]

end ThresholdMarket
end

#print axioms ThresholdMarket.budget_support
#print axioms ThresholdMarket.A_bound
#print axioms ThresholdMarket.budget_pos
#print axioms ThresholdMarket.kink_nonneg
#print axioms ThresholdMarket.full_slope
#print axioms ThresholdMarket.Accurate.small
#print axioms ThresholdMarket.Approx.price_le
#print axioms ThresholdMarket.Approx.funding_floor
#print axioms ThresholdMarket.Approx.room
#print axioms ThresholdMarket.legal
#print axioms ThresholdMarket.accuracy
#print axioms ThresholdMarket.Approx.bids
#print axioms ThresholdMarket.Bids.margin
#print axioms ThresholdMarket.Bids.total_margin
#print axioms ThresholdMarket.Bids.single
#print axioms ThresholdMarket.Bids.payment_upper
#print axioms ThresholdMarket.Bids.linear_lower
#print axioms ThresholdMarket.Bids.at_one
#print axioms ThresholdMarket.Bids.tail
#print axioms ThresholdMarket.Bids.K_rows
#print axioms ThresholdMarket.Bids.H_rows
#print axioms ThresholdMarket.Bids.K_bound
#print axioms ThresholdMarket.Bids.X_box
#print axioms ThresholdMarket.Bids.Q_box
#print axioms ThresholdMarket.Bids.Q_funding
#print axioms ThresholdMarket.Bids.reservoir
#print axioms ThresholdMarket.Bids.P_bound
#print axioms ThresholdMarket.Bids.H_bound
