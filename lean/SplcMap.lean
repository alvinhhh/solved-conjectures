import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Max

noncomputable section
namespace SplcMarket

variable {I : Type} [Fintype I]

/-- Transfer price mass from lower to higher values of Y. -/
def transfer (B : ℝ) (p Y : I → ℝ) (i : I) : ℝ :=
  p i + (∑ k, (p k * max (Y i - Y k) 0 - p i * max (Y k - Y i) 0)) /
    ((Fintype.card I : ℝ) * B)

variable [Nonempty I]

theorem transfer_simplex {B : ℝ} {p Y : I → ℝ} (hb : 0 < B)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hy : ∀ i, 0 ≤ Y i ∧ Y i ≤ B) :
    (∀ i, 0 ≤ transfer B p Y i) ∧ ∑ i, transfer B p Y i = 1 := by
  constructor
  · intro i
    have hd : 0 < (Fintype.card I : ℝ) * B := by positivity
    rw [transfer, add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ hd]
    calc
      -p i * ((Fintype.card I : ℝ) * B) = ∑ _k : I, -(p i * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k _
        have hmax : max (Y k - Y i) 0 ≤ B :=
          max_le ((sub_le_self _ (hy i).1).trans (hy k).2) hb.le
        simpa only [zero_sub] using sub_le_sub
          (mul_nonneg (hp k) (le_max_right (Y i - Y k) 0))
          (mul_le_mul_of_nonneg_left hmax (hp i))
  · have cancel : (∑ i, ∑ k, p k * max (Y i - Y k) 0) =
        ∑ i, ∑ k, p i * max (Y k - Y i) 0 := Finset.sum_comm
    simp only [transfer, div_eq_mul_inv]
    rw [Finset.sum_add_distrib, hs, ← Finset.sum_mul]
    simp only [Finset.sum_sub_distrib, cancel, sub_self, zero_mul, add_zero]

theorem transfer_gap {B ρ : ℝ} {p Y : I → ℝ} (hb : 0 < B)
    (hp : ∀ i, 0 ≤ p i) (he : ∀ i, |transfer B p Y i - p i| ≤ ρ)
    (u : I) (hu : ∀ i, Y i ≤ Y u) (i : I) :
    p i * (Y u - Y i) ≤ (Fintype.card I : ℝ) * B * ρ := by
  have hd : 0 < (Fintype.card I : ℝ) * B := by positivity
  have hout (k : I) : max (Y k - Y u) 0 = 0 := max_eq_right (sub_nonpos.mpr (hu k))
  have h := (abs_le.mp (he u)).2
  simp only [transfer, hout, mul_zero, sub_zero, add_sub_cancel_left] at h
  rw [div_le_iff₀ hd, mul_comm ρ] at h
  calc
    p i * (Y u - Y i) ≤ p i * max (Y u - Y i) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (hp i)
    _ ≤ ∑ k, p k * max (Y u - Y k) 0 :=
      Finset.single_le_sum (f := fun k => p k * max (Y u - Y k) 0)
        (fun k _ => mul_nonneg (hp k) (le_max_right _ _)) (Finset.mem_univ i)
    _ ≤ _ := h

end SplcMarket

end

namespace SplcMarket

noncomputable section

def clip (L x : ℝ) := max 0 (min x L)

theorem clip_range {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    0 ≤ clip L x ∧ clip L x ≤ L := by
  exact ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩

theorem clip_test {L x y g ρ : ℝ}
    (hx : 0 ≤ x ∧ x ≤ L) (hy : 0 ≤ y ∧ y ≤ L)
    (hr : |clip L (x + g) - x| ≤ ρ) :
    g * (y - x) ≤ ρ * (L + |g|) := by
  have hL : 0 ≤ L := le_trans hx.1 hx.2
  have hρ : 0 ≤ ρ := le_trans (abs_nonneg _) hr
  have hlast : ρ * L ≤ ρ * (L + |g|) := by
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg g)) hρ
  by_cases hlo : x + g ≤ 0
  · have hg : g ≤ 0 := by linarith [hx.1]
    have hc : clip L (x + g) = 0 := by
      unfold clip
      rw [min_eq_left (le_trans hlo hL), max_eq_left hlo]
    have hxr : x ≤ ρ := by
      simpa only [hc, zero_sub, abs_neg, abs_of_nonneg hx.1] using hr
    calc
      g * (y - x) ≤ (-g) * x := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hg hy.1]
      _ ≤ (-g) * ρ := mul_le_mul_of_nonneg_left hxr (neg_nonneg.mpr hg)
      _ ≤ ρ * (L + |g|) := by
        rw [abs_of_nonpos hg]
        nlinarith [mul_nonneg hρ hL]
  · by_cases hhi : L ≤ x + g
    · have hg : 0 ≤ g := by linarith [hx.2]
      have hc : clip L (x + g) = L := by
        unfold clip
        rw [min_eq_right hhi, max_eq_right hL]
      have hLxr : L - x ≤ ρ := by
        simpa only [hc, abs_of_nonneg (sub_nonneg.mpr hx.2)] using hr
      calc
        g * (y - x) ≤ g * (L - x) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 x) hg
        _ ≤ g * ρ := mul_le_mul_of_nonneg_left hLxr hg
        _ ≤ ρ * (L + |g|) := by
          rw [abs_of_nonneg hg]
          nlinarith [mul_nonneg hρ hL]
    · have hc : clip L (x + g) = x + g := by
        unfold clip
        rw [min_eq_left (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)]
      have hgr : |g| ≤ ρ := by
        simpa only [hc, add_sub_cancel_left] using hr
      have hdiff : |y - x| ≤ L := by
        apply abs_le.mpr
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      calc
        g * (y - x) ≤ |g * (y - x)| := le_abs_self _
        _ = |g| * |y - x| := abs_mul _ _
        _ ≤ |g| * L := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ ≤ ρ * L := mul_le_mul_of_nonneg_right hgr hL
        _ ≤ ρ * (L + |g|) := hlast

end

end SplcMarket

/-! A market with divisible segments. There is only one price for a buyer and
a project, however many segments its utility has. Zero lengths permit padding. -/
noncomputable section
namespace SplcMarket

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

structure Market (I J K : Type) [Fintype I] [Fintype K] where
  budget : I → ℝ
  len : J → K → ℝ
  slope : I → J → K → ℝ
  B : ℝ
  b : ℝ
  W : ℝ
  B_pos : 0 < B
  b_pos : 0 < b
  W_nonneg : 0 ≤ W
  total : (∑ i, budget i) = B
  lower : ∀ i, b ≤ budget i
  length_nonneg : ∀ j k, 0 ≤ len j k
  capacity : ∀ j, ∑ k, len j k = B
  rates : ∀ i j k, 0 ≤ slope i j k ∧ slope i j k ≤ W

def amount (a : J → K → ℝ) (j : J) := ∑ k, a j k

def charge (q x : J → ℝ) := ∑ j, q j * x j

structure State (I J K : Type) where
  y : I → J → K → ℝ
  l : I → ℝ
  p : I → J → ℝ

namespace Market

variable (M : Market I J K)

def U := (Fintype.card J : ℝ) * M.B * M.W
def L := 2 * (M.U + 1) / M.b
def D := (Fintype.card J : ℝ) + 2 / M.L
def loss := 2 + M.D * M.U / M.b
def scale (η : ℝ) := M.b / (M.b + M.D * η)

/-- Each of the three factors bounds the corresponding accumulated residual. -/
def demandFactor := ((Fintype.card J : ℝ) * Fintype.card K) * (M.B + M.W + M.L)
def budgetFactor := M.L + (Fintype.card J : ℝ) * M.B + M.B
def priceFactor := (Fintype.card I : ℝ) * M.B
def factor := M.demandFactor + M.budgetFactor + M.priceFactor

def fillable (a : J → K → ℝ) : Prop := ∀ j k, 0 ≤ a j k ∧ a j k ≤ M.len j k
def box (x : J → ℝ) : Prop := ∀ j, 0 ≤ x j ∧ x j ≤ M.B
def value (i : I) (a : J → K → ℝ) := ∑ j, ∑ k, M.slope i j k * a j k

/-- Fill any segments up to the given amount of each good. For decreasing
slopes this is the utility of filling each project from left to right. -/
def utility (i : I) (x : J → ℝ) :=
  sSup {w : ℝ | ∃ a, M.fillable a ∧ (∀ j, amount a j ≤ x j) ∧ w = M.value i a}

structure Domain (s : State I J K) : Prop where
  y : ∀ i, M.fillable (s.y i)
  l : ∀ i, 0 ≤ s.l i ∧ s.l i ≤ M.L
  p : ∀ i j, 0 ≤ s.p i j
  col : ∀ j, ∑ i, s.p i j = 1

def step (s : State I J K) : State I J K where
  y i j k := clip (M.len j k) (s.y i j k + (M.slope i j k - s.l i * s.p i j))
  l i := clip M.L (s.l i + (charge (s.p i) (amount (s.y i)) - M.budget i))
  p i j := transfer M.B (fun a => s.p a j) (fun a => amount (s.y a) j) i

structure Residual (s : State I J K) (ρ : ℝ) : Prop where
  mem : M.Domain s
  nonneg : 0 ≤ ρ
  y : ∀ i j k, |(M.step s).y i j k - s.y i j k| ≤ ρ
  l : ∀ i, |(M.step s).l i - s.l i| ≤ ρ
  p : ∀ i j, |(M.step s).p i j - s.p i j| ≤ ρ

structure Tests (s : State I J K) (η : ℝ) : Prop where
  mem : M.Domain s
  nonneg : 0 ≤ η
  demand : ∀ i a, M.fillable a →
    M.value i a - M.value i (s.y i) -
      s.l i * (charge (s.p i) (amount a) - charge (s.p i) (amount (s.y i))) ≤ η
  money : ∀ i μ, 0 ≤ μ → μ ≤ M.L →
    (charge (s.p i) (amount (s.y i)) - M.budget i) * (μ - s.l i) ≤ η
  price : ∀ i j u, (∀ k, amount (s.y k) j ≤ amount (s.y u) j) →
    s.p i j * (amount (s.y u) j - amount (s.y i) j) ≤ η

/-- A stronger output condition with exact cost recovery on every project. -/
structure Solution (ε : ℝ) (x : J → ℝ) (p : I → J → ℝ) : Prop where
  feasible : M.box x
  resources : (∑ j, x j) ≤ M.B
  nonneg : ∀ i j, 0 ≤ p i j
  clearing : ∀ j, ∑ i, p i j = 1
  affordable : ∀ i, charge (p i) x ≤ M.budget i
  demand : ∀ i y, M.box y → charge (p i) y ≤ M.budget i →
    M.utility i y ≤ M.utility i x + ε

omit [Fintype J] in
theorem budget_bounds (i : I) : 0 < M.budget i ∧ M.budget i ≤ M.B := by
  refine ⟨M.b_pos.trans_le (M.lower i), ?_⟩
  rw [← M.total]
  exact Finset.single_le_sum (f := M.budget)
    (fun a _ => M.b_pos.le.trans (M.lower a)) (Finset.mem_univ _)

theorem U_nonneg : 0 ≤ M.U :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) M.B_pos.le) M.W_nonneg

theorem L_pos : 0 < M.L :=
  div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos M.U_nonneg zero_lt_one)) M.b_pos

theorem D_pos : 0 < M.D :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (div_pos (by norm_num) M.L_pos)

omit [Fintype J] in
theorem amount_box {a : J → K → ℝ} (ha : M.fillable a) : M.box (amount a) := by
  intro j
  refine ⟨Finset.sum_nonneg (fun k _ => (ha j k).1), ?_⟩
  exact (Finset.sum_le_sum fun k _ => (ha j k).2).trans_eq (M.capacity j)

omit [Fintype J] in
theorem len_bound (j : J) (k : K) : M.len j k ≤ M.B := by
  rw [← M.capacity j]
  exact Finset.single_le_sum (f := M.len j) (fun t _ => M.length_nonneg j t)
    (Finset.mem_univ _)

theorem value_bound (i : I) {a : J → K → ℝ} (ha : M.fillable a) :
    M.value i a ≤ M.U := by
  calc
    _ ≤ ∑ _j : J, M.B * M.W := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ k, a j k * M.W :=
          Finset.sum_le_sum fun k _ => by
            rw [mul_comm (a j k)]
            exact mul_le_mul_of_nonneg_right (M.rates i j k).2 (ha j k).1
        _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right
                      ((M.amount_box ha j).2) M.W_nonneg
    _ = M.U := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]; rfl

end Market
end SplcMarket
end

namespace SplcMarket

noncomputable section

variable {K : Type} [Fintype K] [LinearOrder K]

def front (l : K → ℝ) (x : ℝ) (k : K) :=
  min (l k) (max (x - ∑ r ∈ Finset.univ.filter (fun r => r < k), l r) 0)

private theorem front_prefix {l : K → ℝ} {x : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hx : 0 ≤ x) (s : Finset K)
    (hdown : ∀ k ∈ s, ∀ r, r < k → r ∈ s) :
    ∑ k ∈ s, front l x k = min x (∑ k ∈ s, l k) := by
  induction s using Finset.induction_on_max with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, min_eq_right hx]
  | insert k s hlt ih =>
    have hk : k ∉ s := fun h => lt_irrefl k (hlt k h)
    have heq : Finset.univ.filter (fun r => r < k) = s := by
      ext r
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ r)]
      exact ⟨fun hr => (Finset.mem_insert.mp
        (hdown k (Finset.mem_insert_self k s) r hr)).resolve_left hr.ne, hlt r⟩
    have hsub : ∀ j ∈ s, ∀ r, r < j → r ∈ s := by
      intro j hj r hr
      rw [← heq, Finset.mem_filter]
      exact ⟨Finset.mem_univ r, hr.trans (hlt j hj)⟩
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ih hsub, front, heq]
    rcases le_total x (∑ r ∈ s, l r) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right (hl k), zero_add,
        min_eq_left h, min_eq_left (h.trans (le_add_of_nonneg_left (hl k)))]
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, ← min_add_add_right,
        sub_add_cancel, min_comm]

theorem front_bounds {l : K → ℝ} {x : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hx : 0 ≤ x) (hu : x ≤ ∑ k, l k) :
    (∀ k, 0 ≤ front l x k ∧ front l x k ≤ l k) ∧ ∑ k, front l x k = x := by
  refine ⟨fun k => ⟨le_min (hl k) (le_max_right _ _), min_le_left _ _⟩, ?_⟩
  rw [front_prefix hl hx Finset.univ (fun _ _ r _ => Finset.mem_univ r), min_eq_left hu]

private theorem front_later_zero {l : K → ℝ} {x : ℝ} {j k : K}
    (hl : ∀ i, 0 ≤ l i) (hj : front l x j < l j) (hjk : j < k) :
    front l x k = 0 := by
  let s := Finset.univ.filter (fun r => r < j)
  have hleft : x - ∑ r ∈ s, l r < l j := by
    apply lt_of_not_ge
    intro h
    exact hj.not_ge (le_min le_rfl (h.trans (le_max_left _ _)))
  have hsub : insert j s ⊆ Finset.univ.filter (fun r => r < k) := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | h
    · exact hjk
    · exact (Finset.mem_filter.mp h).2.trans hjk
  have hsum : x ≤ ∑ r ∈ Finset.univ.filter (fun r => r < k), l r := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hl r))
    rw [Finset.sum_insert (show j ∉ s by simp [s])]
    exact (sub_lt_iff_lt_add.mp hleft).le
  rw [front, max_eq_right (sub_nonpos.mpr hsum), min_eq_right (hl k)]

theorem front_optimal {l w a : K → ℝ} {x : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hx : 0 ≤ x) (hu : x ≤ ∑ k, l k)
    (hw : ∀ k, 0 ≤ w k) (ho : Antitone w)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ l k) (hs : ∑ k, a k ≤ x) :
    ∑ k, w k * a k ≤ ∑ k, w k * front l x k := by
  let s := Finset.univ.filter (fun k => front l x k < l k)
  have hfull (k : K) (hk : k ∉ s) : a k ≤ front l x k :=
    (ha k).2.trans (le_of_not_gt fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
  by_cases h : s.Nonempty
  · -- The first unfilled segment gives a common price for the change in total mass.
    let j := s.min' h
    have hj : front l x j < l j := (Finset.mem_filter.mp (s.min'_mem h)).2
    rw [← sub_nonpos, ← Finset.sum_sub_distrib]
    refine le_trans (b := ∑ k, w j * (a k - front l x k)) (Finset.sum_le_sum ?_) ?_
    · intro k _
      rw [← mul_sub]
      rcases lt_trichotomy k j with hk | hk | hk
      · have hn : k ∉ s := fun hm => hk.not_ge (s.min'_le k hm)
        exact mul_le_mul_of_nonpos_right (ho hk.le) (sub_nonpos.mpr (hfull k hn))
      · rw [hk]
      · rw [front_later_zero hl hj hk, sub_zero]
        exact mul_le_mul_of_nonneg_right (ho hk.le) (ha k).1
    · rw [← Finset.mul_sum, Finset.sum_sub_distrib, (front_bounds hl hx hu).2]
      exact mul_nonpos_of_nonneg_of_nonpos (hw j) (sub_nonpos.mpr hs)
  · exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hfull k fun hk => h ⟨k, hk⟩) (hw k)

end

end SplcMarket

namespace SplcMarket
namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder K]

/-- With decreasing slopes, filling each good in segment order attains the
supremum defining utility. -/
theorem prefix_utility (M : Market I J K) (i : I) (x : J → ℝ) (hx : M.box x)
    (ho : ∀ j, Antitone (M.slope i j)) :
    M.utility i x = ∑ j, ∑ k, M.slope i j k * front (M.len j) (x j) k := by
  have hu (j : J) : x j ≤ ∑ k, M.len j k := (hx j).2.trans_eq (M.capacity j).symm
  have hb (j : J) := front_bounds (M.length_nonneg j) (hx j).1 (hu j)
  unfold utility
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨fun j => front (M.len j) (x j), fun j => (hb j).1, fun j => (hb j).2.le, rfl⟩
  · rintro _ ⟨a, ha, hs, rfl⟩
    unfold value
    exact Finset.sum_le_sum fun j _ =>
      front_optimal (M.length_nonneg j) (hx j).1 (hu j)
        (fun k => (M.rates i j k).1) (ho j) (ha j) (hs j)

end Market
end SplcMarket

namespace SplcMarket
namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {M : Market I J K} {s : State I J K} {ρ : ℝ}

private theorem segment_test (h : M.Residual s ρ) (i : I) (a : J → K → ℝ)
    (ha : M.fillable a) (j : J) (k : K) :
    (M.slope i j k - s.l i * s.p i j) * (a j k - s.y i j k) ≤
      (M.B + M.W + M.L) * ρ := by
  have hp : s.p i j ≤ 1 := by
    rw [← h.mem.col j]
    exact Finset.single_le_sum (f := fun u => s.p u j)
      (fun u _ => h.mem.p u j) (Finset.mem_univ i)
  have hcost : s.l i * s.p i j ≤ M.L :=
    (mul_le_of_le_one_right (h.mem.l i).1 hp).trans (h.mem.l i).2
  have hgrad : |M.slope i j k - s.l i * s.p i j| ≤ M.W + M.L := by
    rw [abs_le]
    constructor
    · linarith only [(M.rates i j k).1, hcost, M.W_nonneg]
    · linarith only [(M.rates i j k).2, mul_nonneg (h.mem.l i).1 (h.mem.p i j), M.L_pos]
  rw [mul_comm _ ρ]
  refine (clip_test (g := M.slope i j k - s.l i * s.p i j)
    (h.mem.y i j k) (ha j k) (h.y i j k)).trans ?_
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  rw [add_assoc M.B]
  exact add_le_add (M.len_bound j k) hgrad

theorem Residual.demand_test (h : M.Residual s ρ) (i : I) (a : J → K → ℝ)
    (ha : M.fillable a) :
    M.value i a - M.value i (s.y i) -
      s.l i * (charge (s.p i) (amount a) - charge (s.p i) (amount (s.y i))) ≤
        M.demandFactor * ρ := by
  calc
    _ = ∑ j, ∑ k, (M.slope i j k - s.l i * s.p i j) * (a j k - s.y i j k) := by
      simp only [value, charge, amount, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [sub_mul, mul_assoc (s.l i), mul_sub (M.slope i j k), mul_sub (s.p i j)]
    _ ≤ ∑ _j : J, ∑ _k : K, (M.B + M.W + M.L) * ρ :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => segment_test h i a ha j k
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, demandFactor, mul_assoc]

end Market
end SplcMarket

namespace SplcMarket
namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (M : Market I J K) {η : ℝ}

theorem scale_bounds (he : 0 ≤ η) : 0 ≤ M.scale η ∧ M.scale η ≤ 1 := by
  have hd := mul_nonneg M.D_pos.le he
  have hden := add_pos_of_pos_of_nonneg M.b_pos hd
  exact ⟨div_nonneg M.b_pos.le hden.le, (div_le_one hden).2 (le_add_of_nonneg_right hd)⟩

theorem scale_charge (he : 0 ≤ η) (i : I) (w : ℝ)
    (hw : w ≤ M.budget i + M.D * η) : M.scale η * w ≤ M.budget i := by
  have hd := mul_nonneg M.D_pos.le he
  rw [scale, div_mul_eq_mul_div, div_le_iff₀ (add_pos_of_pos_of_nonneg M.b_pos hd)]
  linarith only [mul_le_mul_of_nonneg_left hw M.b_pos.le,
    mul_le_mul_of_nonneg_right (M.lower i) hd]

theorem scale_loss (he : 0 ≤ η) (v : ℝ) (hv : v ≤ M.U) :
    v + 2 * η ≤ M.scale η * v + M.loss * η := by
  have hd := mul_nonneg M.D_pos.le he
  have hs := (M.scale_bounds he).2
  have hgap : 1 - M.scale η ≤ M.D * η / M.b := by
    have hcancel : M.scale η * (M.b + M.D * η) = M.b :=
      div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg M.b_pos hd).ne'
    apply (le_div_iff₀ M.b_pos).2
    linarith only [hcancel, mul_le_of_le_one_left hd hs]
  have hvalue : (1 - M.scale η) * v ≤ M.D * M.U / M.b * η := by
    calc
      _ ≤ (1 - M.scale η) * M.U := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs)
      _ ≤ M.D * η / M.b * M.U := mul_le_mul_of_nonneg_right hgap M.U_nonneg
      _ = _ := by ring
  unfold loss
  linarith only [hvalue]

theorem loss_pos : 0 < M.loss :=
  add_pos_of_pos_of_nonneg (by norm_num)
    (div_nonneg (mul_nonneg M.D_pos.le M.U_nonneg) M.b_pos.le)

end Market
end SplcMarket

noncomputable section
namespace SplcMarket
namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {M : Market I J K} {s : State I J K} {η : ℝ}

/-- The demand and budget tests each contribute at most η to the utility gap. -/
theorem Tests.demand_bound (h : M.Tests s η) (i : I) (x : J → ℝ) (hx : M.box x)
    (hc : charge (s.p i) x ≤ M.budget i) :
    M.utility i x ≤ M.value i (s.y i) + 2 * η := by
  unfold utility
  apply csSup_le
  · refine ⟨M.value i (fun _ _ => 0), (fun _ _ => 0),
      fun j k => ⟨le_rfl, M.length_nonneg j k⟩, ?_, rfl⟩
    intro j
    simpa [amount] using (hx j).1
  · rintro _ ⟨a, ha, hax, rfl⟩
    have hcost : charge (s.p i) (amount a) ≤ M.budget i :=
      le_trans (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hax j) (h.mem.p i j)) hc
    have hprice := mul_le_mul_of_nonneg_left hcost (h.mem.l i).1
    linarith only [h.demand i a ha, h.money i 0 le_rfl M.L_pos.le, hprice]

/-- Scaling a feasible segment allocation gives a witness for the scaled utility. -/
theorem utility_scale (M : Market I J K) (i : I) (a : J → K → ℝ) (ha : M.fillable a)
    (z : J → ℝ) (hz : ∀ j, amount a j ≤ z j) (β : ℝ) (hb : 0 ≤ β ∧ β ≤ 1) :
    β * M.value i a ≤ M.utility i (fun j => β * z j) := by
  unfold utility
  apply le_csSup
  · refine ⟨M.U, ?_⟩
    rintro _ ⟨c, hc, _, rfl⟩
    exact M.value_bound i hc
  · refine ⟨fun j k => β * a j k, ?_, ?_, ?_⟩
    · intro j k
      exact ⟨mul_nonneg hb.1 (ha j k).1,
        (mul_le_of_le_one_left (ha j k).1 hb.2).trans (ha j k).2⟩
    · intro j
      unfold amount
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hz j) hb.1
    · simp only [value, Finset.mul_sum, mul_left_comm β]

end Market
end SplcMarket
end

namespace SplcMarket
namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {M : Market I J K} {s : State I J K} {η : ℝ}

/-- When spending exceeds the budget, testing demand at zero leaves at least
half the multiplier interval available for the money test. -/
private theorem Tests.overdraft_multiplier (h : M.Tests s η) (he : η ≤ 1) (i : I)
    (hover : M.budget i < charge (s.p i) (amount (s.y i))) :
    s.l i ≤ M.L / 2 := by
  have hz := h.demand i (fun _ _ => 0) (fun j k => ⟨le_rfl, M.length_nonneg j k⟩)
  have hv : M.value i (fun _ _ => 0) = 0 := by simp [value]
  have hc : charge (s.p i) (amount (fun (_ : J) (_ : K) => (0 : ℝ))) = 0 := by
    simp [charge, amount]
  rw [hv, hc] at hz
  have hl := mul_le_mul_of_nonneg_left ((M.lower i).trans hover.le) (h.mem.l i).1
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), L, le_div_iff₀ M.b_pos]
  linarith only [hl, hz, M.value_bound i (h.mem.y i), he]

theorem Tests.cost_bound (h : M.Tests s η) (he : η ≤ 1) (i : I) :
    charge (s.p i) (amount (s.y i)) ≤ M.budget i + 2 / M.L * η := by
  rcases le_or_gt (charge (s.p i) (amount (s.y i))) (M.budget i) with hle | hover
  · exact hle.trans (le_add_of_nonneg_right
      (mul_nonneg (div_pos (by norm_num) M.L_pos).le h.nonneg))
  have hl := h.overdraft_multiplier he i hover
  have hm := h.money i M.L M.L_pos.le le_rfl
  have hhalf : M.L / 2 ≤ M.L - s.l i := by linarith only [hl]
  have hcost := (mul_le_mul_of_nonneg_left hhalf (sub_nonneg.mpr hover.le)).trans hm
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ M.L_pos]
  linarith only [hcost]

theorem Tests.envelope_bound (h : M.Tests s η) (he : η ≤ 1) (u : J → I)
    (hu : ∀ i j, amount (s.y i) j ≤ amount (s.y (u j)) j) (i : I) :
    charge (s.p i) (fun j => amount (s.y (u j)) j) ≤ M.budget i + M.D * η := by
  have hsum : charge (s.p i) (fun j => amount (s.y (u j)) j) -
      charge (s.p i) (amount (s.y i)) ≤ (Fintype.card J : ℝ) * η := by
    unfold charge
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _j : J, η := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub]
        exact h.price i j (u j) (fun k => hu k j)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [D, add_mul]
  linarith only [hsum, h.cost_bound he i]

end Market
end SplcMarket

/-! The simultaneous update preserves the product of intervals and price
simplices. Its budget and price tests only use the one-step residual. -/
noncomputable section
namespace SplcMarket
namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {M : Market I J K} {s : State I J K} {ρ : ℝ}

theorem Domain.price_le (h : M.Domain s) (i : I) (j : J) : s.p i j ≤ 1 :=
  (Finset.single_le_sum (f := fun k => s.p k j) (fun k _ => h.p k j)
    (Finset.mem_univ i)).trans_eq (h.col j)

theorem Domain.step_mem [Nonempty I] (h : M.Domain s) : M.Domain (M.step s) := by
  have hp (j : J) := transfer_simplex M.B_pos (fun i => h.p i j) (h.col j)
    (Y := fun i => amount (s.y i) j) (fun i => M.amount_box (h.y i) j)
  exact ⟨fun _ j k => clip_range (M.length_nonneg j k) _,
    fun _ => clip_range M.L_pos.le _, fun i j => (hp j).1 i, fun j => (hp j).2⟩

theorem Residual.money_test (h : M.Residual s ρ) (i : I) (μ : ℝ)
    (hl : 0 ≤ μ) (hu : μ ≤ M.L) :
    (charge (s.p i) (amount (s.y i)) - M.budget i) * (μ - s.l i) ≤ M.budgetFactor * ρ := by
  have he := clip_test (h.mem.l i) ⟨hl, hu⟩
    (g := charge (s.p i) (amount (s.y i)) - M.budget i) (h.l i)
  have hn : 0 ≤ charge (s.p i) (amount (s.y i)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (h.mem.p i j) (M.amount_box (h.mem.y i) j).1
  have hc : charge (s.p i) (amount (s.y i)) ≤ (Fintype.card J : ℝ) * M.B := by
    calc
      _ ≤ ∑ _j : J, M.B := Finset.sum_le_sum fun j _ =>
        (mul_le_of_le_one_left (M.amount_box (h.mem.y i) j).1
          (h.mem.price_le i j)).trans (M.amount_box (h.mem.y i) j).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) M.B_pos.le
  have ha : |charge (s.p i) (amount (s.y i)) - M.budget i| ≤
      (Fintype.card J : ℝ) * M.B + M.B := by
    rw [abs_le]
    constructor <;> linarith only [hp, hc, hn, (M.budget_bounds i).1, (M.budget_bounds i).2]
  apply he.trans
  rw [mul_comm ρ, budgetFactor, add_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add_right ha _) h.nonneg

theorem Residual.price_test [Nonempty I] (h : M.Residual s ρ) (i : I) (j : J) (u : I)
    (hu : ∀ k, amount (s.y k) j ≤ amount (s.y u) j) :
    s.p i j * (amount (s.y u) j - amount (s.y i) j) ≤ M.priceFactor * ρ :=
  transfer_gap (Y := fun k => amount (s.y k) j) M.B_pos (fun k => h.mem.p k j)
    (fun k => h.p k j) u hu i

theorem factors (M : Market I J K) :
    0 < M.factor ∧ M.demandFactor ≤ M.factor ∧ M.budgetFactor ≤ M.factor ∧
    M.priceFactor ≤ M.factor := by
  have hd : 0 ≤ M.demandFactor := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (add_nonneg (add_nonneg M.B_pos.le M.W_nonneg) M.L_pos.le)
  have hb : 0 < M.budgetFactor := add_pos
    (add_pos_of_pos_of_nonneg M.L_pos (mul_nonneg (Nat.cast_nonneg _) M.B_pos.le)) M.B_pos
  have hp : 0 ≤ M.priceFactor := mul_nonneg (Nat.cast_nonneg _) M.B_pos.le
  unfold factor
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Market
end SplcMarket
end

/-! Reading a solution from an approximate fixed point. Output prices use a
single number for all the segments of the same project and buyer. -/
noncomputable section
namespace SplcMarket
namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {M : Market I J K} {s : State I J K} {ρ ε η : ℝ}

theorem Residual.tests [Nonempty I] (h : M.Residual s ρ) (he : M.factor * ρ ≤ η) :
    M.Tests s η := by
  obtain ⟨hf, hd, hb, hp⟩ := M.factors
  refine ⟨h.mem, (mul_nonneg hf.le h.nonneg).trans he, ?_, ?_, ?_⟩
  · intro i a ha
    exact (h.demand_test i a ha).trans ((mul_le_mul_of_nonneg_right hd h.nonneg).trans he)
  · intro i μ hμ hμ'
    exact (h.money_test i μ hμ hμ').trans ((mul_le_mul_of_nonneg_right hb h.nonneg).trans he)
  · intro i j u hu
    exact (h.price_test i j u hu).trans ((mul_le_mul_of_nonneg_right hp h.nonneg).trans he)

theorem Tests.readout (h : M.Tests s η) (he : η ≤ 1) (hl : M.loss * η ≤ ε)
    (u : J → I) (hu : ∀ i j, amount (s.y i) j ≤ amount (s.y (u j)) j) :
    M.Solution ε (fun j => M.scale η * amount (s.y (u j)) j) s.p := by
  let z := fun j => amount (s.y (u j)) j
  have hz : M.box z := fun j => M.amount_box (h.mem.y (u j)) j
  have hs := M.scale_bounds h.nonneg
  have ha (i : I) : charge (s.p i) (fun j => M.scale η * z j) ≤ M.budget i := by
    have hc := M.scale_charge h.nonneg i _ (h.envelope_bound he u hu i)
    change M.scale η * charge (s.p i) z ≤ M.budget i at hc
    unfold charge at hc ⊢
    rw [Finset.mul_sum] at hc
    simpa only [mul_left_comm (M.scale η)] using hc
  refine ⟨?_, ?_, h.mem.p, h.mem.col, ha, ?_⟩
  · intro j
    exact ⟨mul_nonneg hs.1 (hz j).1, (mul_le_of_le_one_left (hz j).1 hs.2).trans (hz j).2⟩
  · have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
    unfold charge at ht
    rw [M.total, Finset.sum_comm] at ht
    simpa only [← Finset.sum_mul, h.mem.col, one_mul] using ht
  · intro i y hy hcost
    have hup := (h.demand_bound i y hy hcost).trans
      (M.scale_loss h.nonneg _ (M.value_bound i (h.mem.y i)))
    have hlow := M.utility_scale i (s.y i) (h.mem.y i) z (hu i) (M.scale η) hs
    exact hup.trans (add_le_add hlow hl)

variable [Nonempty I]

omit [Fintype J] in
private theorem has_maximizer (s : State I J K) (j : J) :
    ∃ u : I, ∀ i, amount (s.y i) j ≤ amount (s.y u) j := by
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ
    (fun i => amount (s.y i) j) Finset.univ_nonempty
  exact ⟨u, fun i => hu i (Finset.mem_univ _)⟩

def largest (s : State I J K) (j : J) := Classical.choose (has_maximizer s j)

def allocation (M : Market I J K) (s : State I J K) (η : ℝ) (j : J) :=
  M.scale η * amount (s.y (largest s j)) j

def tolerance (M : Market I J K) (ε : ℝ) := min 1 (ε / M.loss)

/-- A continuous self-map in the paper is used only through its residual.
The tolerance and output scale are explicit in the input. -/
theorem approximation (M : Market I J K) (ε : ℝ) (he : 0 < ε) :
    0 < M.tolerance ε / M.factor ∧
    (∀ s, M.Domain s → M.Domain (M.step s)) ∧
    ∀ s, M.Residual s (M.tolerance ε / M.factor) →
      M.Solution ε (M.allocation s (M.tolerance ε)) s.p := by
  have ht : 0 < M.tolerance ε := lt_min zero_lt_one (div_pos he M.loss_pos)
  refine ⟨div_pos ht M.factors.1, fun _ h => h.step_mem, ?_⟩
  intro s h
  have hh : M.factor * (M.tolerance ε / M.factor) ≤ M.tolerance ε := by
    rw [mul_comm, div_mul_cancel₀ _ M.factors.1.ne']
  have hl : M.loss * M.tolerance ε ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ M.loss_pos).mp (min_le_right _ _)
  exact (h.tests hh).readout (min_le_left _ _) hl (largest s)
    (fun i j => Classical.choose_spec (has_maximizer s j) i)

/-- With a zero residual no rescaling is required. -/
theorem exact_solution (h : M.Residual s 0) :
    M.Solution 0 (fun j => amount (s.y (largest s j)) j) s.p := by
  have h₀ := h.tests (η := 0) (by rw [mul_zero])
  have hs : M.scale 0 = 1 := by simp [scale, M.b_pos.ne']
  simpa only [hs, one_mul] using h₀.readout zero_le_one
    (ε := 0) (by rw [mul_zero]) (largest s) (fun i j => Classical.choose_spec (has_maximizer s j) i)

end Market
end SplcMarket
end

namespace SplcMarket

variable {I : Type} [Fintype I] [Nonempty I]

theorem transfer_lip {B d k : ℝ} {p q X Y : I → ℝ}
    (hb : 0 < B) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hx : ∀ i, 0 ≤ X i ∧ X i ≤ B) (hy : ∀ i, 0 ≤ Y i ∧ Y i ≤ B)
    (ep : ∀ i, |p i - q i| ≤ d) (ex : ∀ i, |X i - Y i| ≤ k * d) (i : I) :
    |transfer B p X i - transfer B q Y i| ≤ (3 + 4 * k / B) * d := by
  have hdiff (a b : I) :
      |max (X a - X b) 0 - max (Y a - Y b) 0| ≤ 2 * k * d := by
    obtain ⟨ha, ha'⟩ := abs_le.mp (ex a)
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp (ex b)
    have hkd := mul_nonneg hk hd
    apply abs_le.mpr
    constructor
    · rw [le_sub_comm]
      apply max_le
      · linarith [le_max_left (X a - X b) 0]
      · linarith [le_max_right (X a - X b) 0]
    · rw [sub_le_iff_le_add]
      apply max_le
      · linarith [le_max_left (Y a - Y b) 0]
      · linarith [le_max_right (Y a - Y b) 0]
  have hprod (u v x y : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (hxx : 0 ≤ x ∧ x ≤ B)
      (huv : |u - v| ≤ d) (hxy : |x - y| ≤ 2 * k * d) :
      |u * x - v * y| ≤ (B + 2 * k) * d := by
    calc
      |u * x - v * y| = |(u - v) * x + v * (x - y)| := by congr 1; ring
      _ ≤ |(u - v) * x| + |v * (x - y)| := abs_add_le _ _
      _ ≤ d * B + 1 * (2 * k * d) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hxx.1, abs_of_nonneg hv.1]
        exact add_le_add (mul_le_mul huv hxx.2 hxx.1 hd)
          (mul_le_mul hv.2 hxy (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hden : 0 < (Fintype.card I : ℝ) * B := by positivity
  unfold transfer
  rw [add_sub_add_comm, ← sub_div, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ d + (2 + 4 * k / B) * d := by
      refine add_le_add (ep i) ?_
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j : I, ((B + 2 * k) * d + (B + 2 * k) * d) := by
          apply Finset.sum_le_sum
          intro j _
          rw [show ∀ a b c e : ℝ, a - b - (c - e) = (a - c) + (e - b) by
                intros; ring]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · exact hprod _ _ _ _ (hq j)
              ⟨le_max_right _ _, max_le ((sub_le_self _ (hx j).1).trans (hx i).2) hb.le⟩
              (ep j) (hdiff i j)
          · exact hprod _ _ _ _ (hp i)
              ⟨le_max_right _ _, max_le ((sub_le_self _ (hy i).1).trans (hy j).2) hb.le⟩
              (by rw [abs_sub_comm]; exact ep i) (by rw [abs_sub_comm]; exact hdiff j i)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          calc
            _ = (Fintype.card I : ℝ) * (2 * B + 4 * k / B * B) * d := by
              rw [div_mul_cancel₀ _ hb.ne']
              ring
            _ = _ := by ring
    _ = _ := by ring

end SplcMarket

namespace SplcMarket
namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {M : Market I J K} {s r : State I J K} {d : ℝ}

structure Near (s r : State I J K) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  y : ∀ i j k, |s.y i j k - r.y i j k| ≤ d
  l : ∀ i, |s.l i - r.l i| ≤ d
  p : ∀ i j, |s.p i j - r.p i j| ≤ d

private theorem clip_sub_bound {L x y a : ℝ} (ha : 0 ≤ a) (h : x - y ≤ a) :
    clip L x - clip L y ≤ a := by
  apply sub_le_iff_le_add.mpr
  unfold clip
  refine max_le (add_nonneg ha (le_max_left _ _)) ?_
  apply le_trans _ (add_le_add_right (le_max_right _ _) a)
  rcases le_total y L with hy | hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans (sub_le_iff_le_add.mp h)
  · rw [min_eq_right hy]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left ha)

private theorem clip_gap (L x y : ℝ) : |clip L x - clip L y| ≤ |x - y| := by
  have h₁ := clip_sub_bound (L := L) (abs_nonneg _) (le_abs_self (x - y))
  have h₂ := clip_sub_bound (L := L) (abs_nonneg _) (le_abs_self (y - x))
  rw [abs_sub_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

private theorem sum_gap {T : Type} [Fintype T] {u v : T → ℝ} {a : ℝ}
    (h : ∀ t, |u t - v t| ≤ a) :
    |(∑ t, u t) - ∑ t, v t| ≤ (Fintype.card T : ℝ) * a := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t, |u t - v t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : T, a := Finset.sum_le_sum fun t _ => h t
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem product_gap {p q a b A e : ℝ}
    (hp : |p - q| ≤ d) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ A) (hab : |a - b| ≤ e) :
    |p * a - q * b| ≤ A * d + e := by
  rw [show p * a - q * b = a * (p - q) + q * (a - b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg ha.1]
    exact mul_le_mul ha.2 hp (abs_nonneg _) (ha.1.trans ha.2)
  · rw [abs_mul, abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans hab

omit [Fintype I] [Fintype J] in
theorem Near.amount_gap (h : Near s r d) (i : I) (j : J) :
    |amount (s.y i) j - amount (r.y i) j| ≤ (Fintype.card K : ℝ) * d :=
  sum_gap (h.y i j)

theorem Near.y_gap (h : Near s r d) (hs : M.Domain s) (hr : M.Domain r)
    (i : I) (j : J) (k : K) :
    |(M.step s).y i j k - (M.step r).y i j k| ≤ (2 + M.L) * d := by
  have hp := product_gap (h.p i j) ⟨hr.p i j, hr.price_le i j⟩ (hs.l i) (h.l i)
  rw [mul_comm (s.p i j), mul_comm (r.p i j)] at hp
  simp only [step]
  refine (clip_gap _ _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h.y i j k), abs_le.mp hp]

theorem Near.l_gap (h : Near s r d) (hs : M.Domain s) (hr : M.Domain r) (i : I) :
    |(M.step s).l i - (M.step r).l i| ≤
      (1 + (Fintype.card J : ℝ) * (M.B + Fintype.card K)) * d := by
  have hc : |charge (s.p i) (amount (s.y i)) - charge (r.p i) (amount (r.y i))| ≤
      (Fintype.card J : ℝ) * (M.B * d + Fintype.card K * d) := by
    unfold charge
    apply sum_gap
    exact fun j => product_gap (h.p i j) ⟨hr.p i j, hr.price_le i j⟩
      (M.amount_box (hs.y i) j) (h.amount_gap i j)
  simp only [step]
  refine (clip_gap _ _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h.l i), abs_le.mp hc]

end Market
end SplcMarket

/-! A uniform sup-norm bound in the original, unscaled market coordinates. -/
noncomputable section
namespace SplcMarket
namespace Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {M : Market I J K} {s r : State I J K} {d : ℝ}

def modulus (M : Market I J K) :=
  max (2 + M.L) (max (1 + (Fintype.card J : ℝ) * (M.B + Fintype.card K))
    (3 + 4 * (Fintype.card K : ℝ) / M.B))

theorem modulus_pos (M : Market I J K) : 0 < M.modulus :=
  (add_pos (by norm_num) M.L_pos).trans_le (le_max_left _ _)

variable [Nonempty I]

theorem step_bound (hs : M.Domain s) (hr : M.Domain r) (h : Near s r d) :
    Near (M.step s) (M.step r) (M.modulus * d) := by
  refine ⟨mul_nonneg M.modulus_pos.le h.nonneg, ?_, ?_, ?_⟩
  · intro i j k
    exact (h.y_gap hs hr i j k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h.nonneg)
  · intro i
    exact (h.l_gap hs hr i).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h.nonneg)
  · intro i j
    have ht := transfer_lip (X := fun a => amount (s.y a) j)
      (Y := fun a => amount (r.y a) j) (p := fun a => s.p a j) (q := fun a => r.p a j)
      M.B_pos h.nonneg (Nat.cast_nonneg (Fintype.card K))
      (fun a => ⟨hs.p a j, hs.price_le a j⟩) (fun a => ⟨hr.p a j, hr.price_le a j⟩)
      (fun a => M.amount_box (hs.y a) j) (fun a => M.amount_box (hr.y a) j)
      (fun a => h.p a j) (fun a => h.amount_gap a j) i
    exact ht.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) h.nonneg)

/-- Stability of a residual after any feasible perturbation. -/
theorem Residual.move {ρ : ℝ} (he : M.Residual s ρ) (hr : M.Domain r) (h : Near s r d) :
    M.Residual r (ρ + (1 + M.modulus) * d) := by
  have hp := step_bound he.mem hr h
  have tri (a b c e : ℝ) (hab : |a - b| ≤ M.modulus * d) (hac : |a - c| ≤ ρ)
      (hce : |c - e| ≤ d) : |b - e| ≤ ρ + (1 + M.modulus) * d := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hab, abs_le.mp hac, abs_le.mp hce]
  refine ⟨hr, add_nonneg he.nonneg (mul_nonneg
    (add_nonneg zero_le_one M.modulus_pos.le) h.nonneg), ?_, ?_, ?_⟩
  · exact fun i j k => tri _ _ _ _ (hp.y i j k) (he.y i j k) (h.y i j k)
  · exact fun i => tri _ _ _ _ (hp.l i) (he.l i) (h.l i)
  · exact fun i j => tri _ _ _ _ (hp.p i j) (he.p i j) (h.p i j)

end Market
end SplcMarket
end

#print axioms SplcMarket.transfer_simplex
#print axioms SplcMarket.transfer_gap
#print axioms SplcMarket.clip_range
#print axioms SplcMarket.clip_test
#print axioms SplcMarket.Market.budget_bounds
#print axioms SplcMarket.Market.U_nonneg
#print axioms SplcMarket.Market.L_pos
#print axioms SplcMarket.Market.D_pos
#print axioms SplcMarket.Market.amount_box
#print axioms SplcMarket.Market.len_bound
#print axioms SplcMarket.Market.value_bound
#print axioms SplcMarket.front_bounds
#print axioms SplcMarket.front_optimal
#print axioms SplcMarket.Market.prefix_utility
#print axioms SplcMarket.Market.Residual.demand_test
#print axioms SplcMarket.Market.scale_bounds
#print axioms SplcMarket.Market.scale_charge
#print axioms SplcMarket.Market.scale_loss
#print axioms SplcMarket.Market.loss_pos
#print axioms SplcMarket.Market.Tests.demand_bound
#print axioms SplcMarket.Market.utility_scale
#print axioms SplcMarket.Market.Tests.cost_bound
#print axioms SplcMarket.Market.Tests.envelope_bound
#print axioms SplcMarket.Market.Domain.price_le
#print axioms SplcMarket.Market.Domain.step_mem
#print axioms SplcMarket.Market.Residual.money_test
#print axioms SplcMarket.Market.Residual.price_test
#print axioms SplcMarket.Market.factors
#print axioms SplcMarket.Market.Residual.tests
#print axioms SplcMarket.Market.Tests.readout
#print axioms SplcMarket.Market.approximation
#print axioms SplcMarket.Market.exact_solution
#print axioms SplcMarket.transfer_lip
#print axioms SplcMarket.Market.Near.amount_gap
#print axioms SplcMarket.Market.Near.y_gap
#print axioms SplcMarket.Market.Near.l_gap
#print axioms SplcMarket.Market.modulus_pos
#print axioms SplcMarket.Market.step_bound
#print axioms SplcMarket.Market.Residual.move
