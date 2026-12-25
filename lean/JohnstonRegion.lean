import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace JohnstonRegion

/-!
A rational certificate for the Johnston four-score comparison.
All differences have the orientation lower-weight minus higher-weight.
No representation of games or claimed extraction of data from games is used.
-/

/-- The price of one extension at witness size k. -/
def charge (u p v k : ℚ) : ℚ :=
  max 0 (p + v / (k + 1) - u / (k * (k + 1)))

/-- The amount subtracted at every witness, including a nonminimal one. -/
def debit (b u p v k : ℚ) : ℚ :=
  2 * b + 2 * u / k + p + v / k

/-- Inequality (1), with r available extensions. -/
def test (b u p v k r : ℚ) : Prop :=
  (r - 1) * p + (r / (k + 1) - 1 / k) * v ≤
    2 * b + (2 / k + r / (k * (k + 1))) * u

private theorem charge_nonneg (u p v k : ℚ) : 0 ≤ charge u p v k :=
  le_max_left _ _

private theorem raw_le_charge (u p v k : ℚ) :
    p + v / (k + 1) - u / (k * (k + 1)) ≤ charge u p v k :=
  le_max_right _ _

/-- The Johnston difference for the two adjacent critical counts. -/
theorem adjacent {k : ℚ} (hk : 0 < k) (u : ℚ) :
    u / k - u / (k + 1) = u / (k * (k + 1)) := by
  field_simp
  ring

/-- Each extension with the exact sharp critical counts, plus the one minimal
witness, gives the full four-score difference in (5). -/
theorem sharp_identity {k : ℚ} (hk : 0 < k) (b u p v r : ℚ) :
    (-2 * b - u / k - u / k - p - v / k) +
      r * (p + v / (k + 1) + u / (k + 1) - u / k) =
    (r - 1) * p + (r / (k + 1) - 1 / k) * v -
      (2 * b + (2 / k + r / (k * (k + 1))) * u) := by
  field_simp
  ring

/-- Nonpositivity of the clipped summand in (3) is equivalent to (1). -/
theorem slot_iff {b u p v k r : ℚ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hk : 0 < k) (hr : 0 ≤ r) :
    r * charge u p v k - debit b u p v k ≤ 0 ↔ test b u p v k r := by
  have raw : r * (p + v / (k + 1) - u / (k * (k + 1))) - debit b u p v k ≤ 0 ↔
      test b u p v k r := by
    unfold test debit
    simp only [div_eq_mul_inv]
    constructor <;> intro h <;> linarith only [h]
  rw [← raw]
  constructor
  · intro h
    exact (sub_le_sub (mul_le_mul_of_nonneg_left (raw_le_charge u p v k) hr) le_rfl).trans h
  · intro h
    unfold charge
    rcases le_total 0 (p + v / (k + 1) - u / (k * (k + 1))) with he | he
    · rwa [max_eq_right he]
    · rw [max_eq_left he, mul_zero, sub_nonpos]
      unfold debit
      positivity

/-- Upper bound for a positive target. Its two critical counts are c and k+1. -/
theorem positive_target {u k c : ℚ} (hu : 0 ≤ u) (hc : 0 < c) (hck : c ≤ k)
    (p v : ℚ) :
    p + v / (k + 1) + u / (k + 1) - u / c ≤ charge u p v k := by
  have hk := hc.trans_le hck
  apply le_trans _ (raw_le_charge u p v k)
  rw [← adjacent hk u]
  linarith only [div_le_div_of_nonneg_left hu hc hck]

/-- A nonminimal witness of size k+1 can use one edge from size k.
The first critical count is at most k, the second at most k+1. -/
theorem nonminimal_target {u k c d : ℚ} (hu : 0 ≤ u) (hc : 0 < c) (hck : c ≤ k)
    (hd : 0 < d) (hdk : d ≤ k + 1) (b p v : ℚ) :
    (-2 * b - u / c - u / d) + debit b u p v (k + 1) ≤ charge u p v k := by
  have hk := hc.trans_le hck
  apply le_trans _ (raw_le_charge u p v k)
  rw [← adjacent hk u]
  unfold debit
  have h1 := div_le_div_of_nonneg_left hu hc hck
  have h2 := div_le_div_of_nonneg_left hu hd hdk
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1, h2]

/-- A minimal witness pays the debit without using an incoming edge. -/
theorem minimal_witness {u k c d : ℚ} (hu : 0 ≤ u) (hc : 0 < c) (hck : c ≤ k)
    (hd : 0 < d) (hdk : d ≤ k) (b p v : ℚ) :
    (-2 * b - u / c - u / d - p - v / k) + debit b u p v k ≤ 0 := by
  unfold debit
  have h1 := div_le_div_of_nonneg_left hu hc hck
  have h2 := div_le_div_of_nonneg_left hu hd hdk
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1, h2]

/-- Total slot budget for a single joint injection. Unused slots have
nonnegative prices and may therefore be added. -/
private theorem edge_budget {W T : Type*} [Fintype W] [Fintype T]
    (slots : W → ℕ) (assign : T ↪ (Σ w, Fin (slots w)))
    (price : W → ℚ) (fee : T → ℚ) (hprice : ∀ w, 0 ≤ price w)
    (hfee : ∀ t, fee t ≤ price (assign t).1) :
    ∑ t, fee t ≤ ∑ w, (slots w : ℚ) * price w := by
  classical
  calc
    _ ≤ ∑ e : (Σ w, Fin (slots w)), price e.1 := by
      apply Finset.sum_le_sum_of_injOn assign assign.injective.injOn
      · exact Finset.subset_univ _
      · exact fun t _ => hfee t
      · exact fun e _ _ => hprice e.1
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The sum inequality (3). M and D are the minimal and nonminimal parts of
the witness family. A is the family with a possible positive contribution.
The two choices of predecessor are required to form a single embedding.
The group hypotheses give upper bounds using actual critical counts.
The hypotheses do not assume that the charges already cover these groups. -/
theorem charging_bound {M D A : Type*} [Fintype M] [Fintype D] [Fintype A]
    {b u p v : ℚ} (hu : 0 ≤ u)
    (k slots : M ⊕ D → ℕ) (size : A → ℕ)
    (assign : (A ⊕ D) ↪ (Σ w, Fin (slots w)))
    (hA : ∀ a, size a = k (assign (.inl a)).1 + 1)
    (hD : ∀ d, k (.inr d) = k (assign (.inr d)).1 + 1)
    (group : M ⊕ D → ℚ) (bonus : A → ℚ)
    (hmin : ∀ m, ∃ c d : ℚ, 0 < c ∧ c ≤ k (.inl m) ∧ 0 < d ∧ d ≤ k (.inl m) ∧
      group (.inl m) ≤ -2 * b - u / c - u / d - p - v / k (.inl m))
    (hnon : ∀ x, ∃ c d : ℚ, 0 < c ∧ c + 1 ≤ k (.inr x) ∧ 0 < d ∧ d ≤ k (.inr x) ∧
      group (.inr x) ≤ -2 * b - u / c - u / d)
    (hpos : ∀ a, ∃ c : ℚ, 0 < c ∧ c + 1 ≤ size a ∧
      bonus a ≤ p + v / size a + u / size a - u / c) :
    (∑ w, group w) + (∑ a, bonus a) ≤
      ∑ w, ((slots w : ℚ) * charge u p v (k w) - debit b u p v (k w)) := by
  let adjusted (w : M ⊕ D) := group w + debit b u p v (k w)
  have hm : (∑ m : M, adjusted (.inl m)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro m _
    obtain ⟨c, d, hc, hck, hd, hdk, h⟩ := hmin m
    exact (add_le_add_left h _).trans (minimal_witness hu hc hck hd hdk b p v)
  have used := edge_budget slots assign (fun w => charge u p v (k w))
    (Sum.elim bonus (fun x => adjusted (.inr x))) (fun _ => charge_nonneg _ _ _ _) (by
      rintro (a | x)
      · obtain ⟨c, hc, hck, h⟩ := hpos a
        rw [hA, Nat.cast_add, Nat.cast_one] at hck h
        exact h.trans (positive_target hu hc (le_of_add_le_add_right hck) p v)
      · obtain ⟨c, d, hc, hck, hd, hdk, h⟩ := hnon x
        rw [hD, Nat.cast_add, Nat.cast_one] at hck hdk
        change group (.inr x) + debit b u p v (k (.inr x)) ≤ _
        rw [hD, Nat.cast_add, Nat.cast_one]
        exact (add_le_add_left h _).trans
          (nonminimal_target hu hc (le_of_add_le_add_right hck) hd hdk b p v))
  rw [Fintype.sum_sum_type] at used
  change (∑ a, bonus a) + (∑ x, adjusted (.inr x)) ≤ _ at used
  have total : (∑ w, adjusted w) + (∑ a, bonus a) ≤
      ∑ w, (slots w : ℚ) * charge u p v (k w) := by
    rw [Fintype.sum_sum_type]
    linarith only [hm, used]
  dsimp only [adjusted] at total
  rw [Finset.sum_add_distrib] at total
  rw [Finset.sum_sub_distrib]
  linarith only [total]

/-- Take lo = 1 for the unrestricted range or lo = 2 for the proper range. -/
def region (lo n : ℕ) (b u p v : ℚ) : Prop :=
  ∀ k ∈ Finset.Ico lo n, test b u p v k ((n : ℚ) - k - 1)

/-- The bound applies with any number of available slots up to n-k-1. -/
theorem region_bound {W : Type*} [Fintype W] {lo n : ℕ} {b u p v : ℚ}
    (hlo : 0 < lo) (hb : 0 ≤ b) (hu : 0 ≤ u) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hreg : region lo n b u p v) (k slots : W → ℕ)
    (hsize : ∀ w, lo ≤ k w ∧ k w + slots w < n) :
    (∑ w, ((slots w : ℚ) * charge u p v (k w) - debit b u p v (k w))) ≤ 0 := by
  apply Finset.sum_nonpos
  intro w _
  obtain ⟨hl, hs⟩ := hsize w
  have hkn : k w < n := lt_of_le_of_lt (Nat.le_add_right _ _) hs
  have hk : (0 : ℚ) < k w := Nat.cast_pos.mpr (hlo.trans_le hl)
  have hcap : ((k w + slots w + 1 : ℕ) : ℚ) ≤ n := Nat.cast_le.mpr hs
  simp only [Nat.cast_add, Nat.cast_one] at hcap
  have hslots : (slots w : ℚ) ≤ (n : ℚ) - k w - 1 := by linarith only [hcap]
  have hr := (Nat.cast_nonneg (α := ℚ) (slots w)).trans hslots
  have h := (slot_iff hb hu hp hv hk hr).mpr (hreg _ (Finset.mem_Ico.mpr ⟨hl, hkn⟩))
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hslots (charge_nonneg _ _ _ _)) le_rfl).trans h

/-- The abstract upper bound. The residual groups enter via hgap. The
predecessors and groupwise critical-count bounds are inputs from the game. -/
theorem dominance {M D A : Type*} [Fintype M] [Fintype D] [Fintype A]
    {lo n : ℕ} {b u p v : ℚ}
    (hlo : 0 < lo) (hb : 0 ≤ b) (hu : 0 ≤ u) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hreg : region lo n b u p v)
    (k slots : M ⊕ D → ℕ) (size : A → ℕ)
    (hsize : ∀ w, lo ≤ k w ∧ k w + slots w < n)
    (assign : (A ⊕ D) ↪ (Σ w, Fin (slots w)))
    (hA : ∀ a, size a = k (assign (.inl a)).1 + 1)
    (hD : ∀ d, k (.inr d) = k (assign (.inr d)).1 + 1)
    (group : M ⊕ D → ℚ) (bonus : A → ℚ)
    (hmin : ∀ m, ∃ c d : ℚ, 0 < c ∧ c ≤ k (.inl m) ∧ 0 < d ∧ d ≤ k (.inl m) ∧
      group (.inl m) ≤ -2 * b - u / c - u / d - p - v / k (.inl m))
    (hnon : ∀ x, ∃ c d : ℚ, 0 < c ∧ c + 1 ≤ k (.inr x) ∧ 0 < d ∧ d ≤ k (.inr x) ∧
      group (.inr x) ≤ -2 * b - u / c - u / d)
    (hpos : ∀ a, ∃ c : ℚ, 0 < c ∧ c + 1 ≤ size a ∧
      bonus a ≤ p + v / size a + u / size a - u / c)
    {gap : ℚ} (hgap : gap ≤ (∑ w, group w) + (∑ a, bonus a)) :
    gap ≤ 0 :=
  hgap.trans ((charging_bound hu k slots size assign hA hD group bonus hmin hnon hpos).trans
    (region_bound hlo hb hu hp hv hreg k slots hsize))

/-- The sharp score comparisons force precisely the inequalities in region. -/
theorem sharp_iff {lo n : ℕ} (hlo : 0 < lo) (b u p v : ℚ) :
    region lo n b u p v ↔
      ∀ k ∈ Finset.Ico lo n, (-2 * b - u / k - u / k - p - v / k) +
        ((n : ℚ) - k - 1) * (p + v / ((k : ℚ) + 1) + u / ((k : ℚ) + 1) - u / k) ≤ 0 := by
  unfold region
  refine forall_congr' (fun k => forall_congr' (fun h => ?_))
  have hk : (0 : ℚ) < k := Nat.cast_pos.mpr (hlo.trans_le (Finset.mem_Ico.mp h).1)
  rw [sharp_identity hk, sub_nonpos]
  rfl

/-- The rational threshold f_n(k). -/
def threshold (n k : ℚ) : ℚ :=
  1 - (n + k + 1) / ((k + 1) * (n - k))

/-- Specialization to a Johnston share a and a Deegan–Packel share 1-a. -/
theorem threshold_iff {n k : ℚ} (hk : 0 < k) (hkn : k < n) (a : ℚ) :
    test 0 a 0 (1 - a) k (n - k - 1) ↔ threshold n k ≤ a := by
  have hnk : 0 < n - k := sub_pos.mpr hkn
  unfold test threshold
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith only [h]

/-- The maximum always includes zero, even for an empty range of sizes. -/
def cost (lo n : ℕ) : ℚ :=
  (insert 0 ((Finset.Ico lo n).image (fun k : ℕ => threshold n k)) : Finset ℚ).max'
    (Finset.insert_nonempty _ _)

theorem cost_le_iff (lo n : ℕ) (a : ℚ) :
    cost lo n ≤ a ↔ 0 ≤ a ∧ ∀ k ∈ Finset.Ico lo n, threshold n k ≤ a := by
  unfold cost
  simp only [Finset.max'_le_iff, Finset.forall_mem_insert, Finset.forall_mem_image]

/-- The two-score region with a nonnegative share is exactly a closed ray. -/
theorem cost_iff {lo n : ℕ} (hlo : 0 < lo) (a : ℚ) :
    cost lo n ≤ a ↔ 0 ≤ a ∧ region lo n 0 a 0 (1 - a) := by
  rw [cost_le_iff]
  unfold region
  refine and_congr_right (fun _ => forall_congr' (fun k => forall_congr' (fun h => ?_)))
  obtain ⟨hl, hkn⟩ := Finset.mem_Ico.mp h
  exact (threshold_iff (Nat.cast_pos.mpr (hlo.trans_le hl)) (Nat.cast_lt.mpr hkn) a).symm

theorem cost_mem (lo n : ℕ) : cost lo n ∈ Set.Icc (0 : ℚ) 1 := by
  refine ⟨((cost_le_iff lo n _).mp le_rfl).1, (cost_le_iff lo n _).mpr ⟨zero_le_one, ?_⟩⟩
  intro k h
  have hkn : (k : ℚ) < n := Nat.cast_lt.mpr (Finset.mem_Ico.mp h).2
  unfold threshold
  apply sub_le_self
  have hnk := sub_pos.mpr hkn
  positivity

/-- Least share guaranteeing the region for *every* higher admissible share. -/
theorem cost_isLeast {lo n : ℕ} (hlo : 0 < lo) :
    IsLeast {β : ℚ | β ∈ Set.Icc (0 : ℚ) 1 ∧
      ∀ a ∈ Set.Icc β (1 : ℚ), region lo n 0 a 0 (1 - a)} (cost lo n) := by
  refine ⟨⟨cost_mem lo n, fun a ha => ((cost_iff hlo a).mp ha.1).2⟩, ?_⟩
  intro β hβ
  exact (cost_iff hlo β).mpr ⟨hβ.1.1, hβ.2 β ⟨le_rfl, hβ.1.2⟩⟩

/-- Arithmetic of (4). Here h and l count the heavy and light voters present.
No coalition structure is assumed. -/
theorem sharp_quota {k h l : ℕ} (hh : h ≤ k) :
    k * (k + 1) ≤ h * (k + 1) + l * k ↔ h = k ∨ k + 1 ≤ h + l := by
  rw [show h * (k + 1) + l * k = (h + l) * k + h by ring,
    show k * (k + 1) = k * k + k by ring]
  constructor
  · intro hw
    by_cases eq : h = k
    · exact Or.inl eq
    right
    by_contra he
    have := Nat.mul_le_mul_right k (show h + l ≤ k by omega)
    omega
  · rintro (rfl | hs)
    · have := Nat.mul_le_mul_right h (Nat.le_add_right h l)
      omega
    · have := Nat.mul_le_mul_right k hs
      rw [Nat.add_mul, one_mul] at this
      omega

/-- Arithmetic for the proper example. The counts h, i, l represent the
veto players, the distinguished weight-two player, and the light players. -/
theorem proper_quota {n k h i l : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hh : h ≤ k - 1) (hi : i ≤ 1) (hl : l ≤ n - k) :
    (k - 1) * n + 2 ≤ h * n + 2 * i + l ↔ h = k - 1 ∧ (i = 1 ∨ 2 ≤ l) := by
  constructor
  · intro hw
    have he : h = k - 1 := by
      by_contra hne
      have := Nat.mul_le_mul_right n (show h + 1 ≤ k - 1 by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    rw [he] at hw
    exact ⟨he, by omega⟩
  · rintro ⟨rfl, ht⟩
    omega

/-- Summing the r equal replacement groups plus the sole minimal witness
recovers the sharp gap, with r obtained from the cardinality of a finite type. -/
theorem sharp_sum {n k : ℕ} (hk : 0 < k) (hkn : k < n) (b u p v : ℚ) :
    (-2 * b - u / k - u / k - p - v / k) +
      (∑ _ : Fin (n - k - 1), (p + v / ((k : ℚ) + 1) + u / ((k : ℚ) + 1) - u / k)) =
    ((n : ℚ) - k - 1 - 1) * p + (((n : ℚ) - k - 1) / (k + 1 : ℚ) - 1 / k) * v -
      (2 * b + (2 / k + ((n : ℚ) - k - 1) / ((k : ℚ) * (k + 1 : ℚ))) * u) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ n - k by omega), Nat.cast_sub hkn.le, Nat.cast_one]
  exact sharp_identity (Nat.cast_pos.mpr hk) b u p v _

/-- Outside the two charged families, a replacement with no larger
critical count for the dominant player has a nonpositive Johnston gap.
The other terms here represent the identical awards to the two players. -/
theorem neutral_replacement {u c d : ℚ} (hu : 0 ≤ u) (hc : 0 < c)
    (hcd : c ≤ d) (common : ℚ) :
    (common + u / d) - (common + u / c) ≤ 0 := by
  exact sub_nonpos.mpr (add_le_add_right (div_le_div_of_nonneg_left hu hc hcd) _)

/-- The sharp two-level family has at least twice the quota in total weight
throughout the reflected range. -/
theorem strong_weight {n k : ℕ} (h : 2 * k + 1 ≤ n) :
    2 * (k * (k + 1)) ≤ k * (k + 1) + (n - k) * k := by
  have ht := Nat.mul_le_mul_left k (show k + 1 ≤ n - k by omega)
  rw [Nat.mul_comm k (n - k)] at ht
  omega

/-- Indices above the halfway point never raise the nonnegative maximum. -/
theorem strong_cost_iff (n : ℕ) (a : ℚ) :
    cost 1 n ≤ a ↔ 0 ≤ a ∧
      ∀ k ∈ Finset.Ico 1 n, 2 * k + 1 ≤ n → threshold n k ≤ a := by
  rw [cost_le_iff]
  constructor
  · exact fun h => ⟨h.1, fun k hk _ => h.2 k hk⟩
  rintro ⟨ha, h⟩
  refine ⟨ha, ?_⟩
  intro k hk
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
  by_cases hhalf : 2 * k + 1 ≤ n
  · exact h k hk hhalf
  by_cases hend : n = k + 1
  · subst n
    apply le_trans _ ha
    unfold threshold
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one, sub_nonpos,
      le_div_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℚ) k]
  let j := n - k - 1
  have he : k + j + 1 = n := by dsimp [j]; omega
  have hj : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by omega)
  apply le_trans _ (h j hj (by omega))
  have heq : (k : ℚ) + j + 1 = n := by exact_mod_cast he
  have hden : ((j : ℚ) + 1) * ((n : ℚ) - j) = ((k : ℚ) + 1) * ((n : ℚ) - k) := by
    rw [← heq]
    ring
  have hjk : (j : ℚ) ≤ k := Nat.cast_le.mpr (by omega)
  have hnk : 0 < (n : ℚ) - k := sub_pos.mpr (Nat.cast_lt.mpr hu)
  unfold threshold
  rw [hden]
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right (by linarith only [hjk]) (by positivity))

private theorem proper_le (n : ℕ) : cost 2 n ≤ cost 1 n := by
  obtain ⟨h0, hall⟩ := (cost_le_iff 1 n _).mp le_rfl
  apply (cost_le_iff 2 n _).mpr
  refine ⟨h0, fun k hk => hall k ?_⟩
  rw [Finset.mem_Ico] at hk ⊢
  omega

private theorem first_le_second {n : ℚ} (hn : 6 ≤ n) :
    threshold n 1 ≤ threshold n 2 := by
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n - 2 := by linarith
  have hs := mul_nonneg (show 0 ≤ n - 6 by linarith) (show 0 ≤ n + 2 by linarith)
  unfold threshold
  field_simp
  linarith only [hs]

/-- Omitting the first index makes no difference except at n = 5. -/
theorem proper_eq {n : ℕ} (hne : n ≠ 5) : cost 2 n = cost 1 n := by
  apply le_antisymm (proper_le n)
  obtain ⟨h0, hall⟩ := (cost_le_iff 2 n _).mp le_rfl
  refine (cost_le_iff 1 n _).mpr ⟨h0, ?_⟩
  intro k hk
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
  by_cases h : 2 ≤ k
  · exact hall k (Finset.mem_Ico.mpr ⟨h, hu⟩)
  have he : k = 1 := by omega
  subst k
  by_cases h6 : 6 ≤ n
  · have hn : (6 : ℚ) ≤ n := by exact_mod_cast h6
    rw [Nat.cast_one]
    apply le_trans (first_le_second hn)
    simpa only [Nat.cast_ofNat] using hall 2 (Finset.mem_Ico.mpr (by omega))
  apply le_trans _ h0
  have he : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases he with rfl | rfl | rfl <;> norm_num [threshold]

theorem five_costs : cost 1 5 = 1 / 8 ∧ cost 2 5 = 1 / 9 := by
  constructor
  · apply le_antisymm
    · refine (cost_le_iff 1 5 _).mpr ⟨by norm_num, ?_⟩
      intro k hk
      rw [Finset.mem_Ico] at hk
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num [threshold]
    · have h := ((cost_le_iff 1 5 _).mp le_rfl).2 1 (Finset.mem_Ico.mpr (by omega))
      norm_num [threshold] at h
      exact h
  · apply le_antisymm
    · refine (cost_le_iff 2 5 _).mpr ⟨by norm_num, ?_⟩
      intro k hk
      rw [Finset.mem_Ico] at hk
      have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num [threshold]
    · have h := ((cost_le_iff 2 5 _).mp le_rfl).2 2 (Finset.mem_Ico.mpr (by omega))
      norm_num [threshold] at h
      exact h

/-- The abstract comparison property quantified over all finite data.
It only refers to group contributions, critical counts and the embedding.
In particular it contains no hypothesis about the region or slot prices. -/
def universal (lo n : ℕ) (b u p v : ℚ) : Prop :=
  ∀ (M D A : Type) [Fintype M] [Fintype D] [Fintype A]
    (k slots : M ⊕ D → ℕ) (size : A → ℕ),
    (∀ w, lo ≤ k w ∧ k w + slots w < n) →
    ∀ (assign : (A ⊕ D) ↪ (Σ w, Fin (slots w))),
    (∀ a, size a = k (assign (.inl a)).1 + 1) →
    (∀ d, k (.inr d) = k (assign (.inr d)).1 + 1) →
    ∀ (group : M ⊕ D → ℚ) (bonus : A → ℚ),
    (∀ m, ∃ c d : ℚ, 0 < c ∧ c ≤ k (.inl m) ∧ 0 < d ∧ d ≤ k (.inl m) ∧
      group (.inl m) ≤ -2 * b - u / c - u / d - p - v / k (.inl m)) →
    (∀ x, ∃ c d : ℚ, 0 < c ∧ c + 1 ≤ k (.inr x) ∧ 0 < d ∧ d ≤ k (.inr x) ∧
      group (.inr x) ≤ -2 * b - u / c - u / d) →
    (∀ a, ∃ c : ℚ, 0 < c ∧ c + 1 ≤ size a ∧
      bonus a ≤ p + v / size a + u / size a - u / c) →
    (∑ w, group w) + (∑ a, bonus a) ≤ 0

/-- Every inequality is necessary even for one minimal witness, no nonminimal
witness, and one positive target per available slot. -/
theorem region_iff_universal {lo n : ℕ} {b u p v : ℚ} (hlo : 0 < lo)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hp : 0 ≤ p) (hv : 0 ≤ v) :
    region lo n b u p v ↔ universal lo n b u p v := by
  constructor
  · intro hreg M D A _ _ _ k slots size hsize assign hA hD group bonus hmin hnon hpos
    exact dominance hlo hb hu hp hv hreg k slots size hsize assign hA hD
      group bonus hmin hnon hpos le_rfl
  intro h
  apply (sharp_iff hlo b u p v).mpr
  intro k hk
  obtain ⟨hl, hkn⟩ := Finset.mem_Ico.mp hk
  have hkp : (0 : ℚ) < k := Nat.cast_pos.mpr (hlo.trans_le hl)
  let r := n - k - 1
  let slots : Unit ⊕ Empty → ℕ := fun _ => r
  let e : (Fin r ⊕ Empty) ↪ (Σ w, Fin (slots w)) :=
    { toFun := fun t => ⟨.inl (), Sum.elim id Empty.elim t⟩
      inj' := by
        rintro (a | x) (c | y) he
        · have heq : a = c :=
            congrArg (fun z : (Σ w, Fin (slots w)) => (show Fin r from z.2)) he
          exact congrArg Sum.inl heq
        · cases y
        · cases x
        · cases x }
  have cap : k + r < n := by unfold r; omega
  have hs := h Unit Empty (Fin r) (fun _ => k) slots (fun _ => k + 1)
    (fun _ => ⟨hl, cap⟩) e (fun _ => rfl) (fun x => x.elim)
    (fun _ => -2 * b - u / k - u / k - p - v / k)
    (fun _ => p + v / ((k : ℚ) + 1) + u / ((k : ℚ) + 1) - u / k)
    (fun _ => ⟨k, k, hkp, le_rfl, hkp, le_rfl, le_rfl⟩)
    (fun x => x.elim)
    (fun _ => ⟨k, hkp, by simp only [Nat.cast_add, Nat.cast_one, le_refl, and_self]⟩)
  have hr : (r : ℚ) = (n : ℚ) - k - 1 := by
    unfold r
    rw [Nat.cast_sub (show 1 ≤ n - k by omega), Nat.cast_sub hkn.le, Nat.cast_one]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_empty, Nat.add_zero, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul,
    hr] using hs

/-- Exact maximum for the abstract comparison property on admissible shares. -/
theorem cost_iff_universal {lo n : ℕ} (hlo : 0 < lo) {a : ℚ} (ha : a ∈ Set.Icc (0 : ℚ) 1) :
    cost lo n ≤ a ↔ universal lo n 0 a 0 (1 - a) := by
  rw [cost_iff hlo, and_iff_right ha.1]
  exact region_iff_universal hlo le_rfl ha.1 le_rfl (sub_nonneg.mpr ha.2)

/-- The least-share statement directly for all abstract comparisons. -/
theorem cost_isLeast_universal {lo n : ℕ} (hlo : 0 < lo) :
    IsLeast {β : ℚ | β ∈ Set.Icc (0 : ℚ) 1 ∧
      ∀ a ∈ Set.Icc β (1 : ℚ), universal lo n 0 a 0 (1 - a)} (cost lo n) := by
  have hc := cost_mem lo n
  refine ⟨⟨hc, fun a ha => ?_⟩, ?_⟩
  · exact (cost_iff_universal hlo ⟨hc.1.trans ha.1, ha.2⟩).mp ha.1
  · intro β hβ
    exact (cost_iff_universal hlo hβ.1).mpr (hβ.2 β ⟨le_rfl, hβ.1.2⟩)

/-- Both finite examples attain their maximum at k = 3. -/
theorem nine_ten_costs : cost 1 9 = 11 / 24 ∧ cost 1 10 = 1 / 2 := by
  constructor
  · apply le_antisymm
    · refine (strong_cost_iff 9 _).mpr ⟨by norm_num, ?_⟩
      intro k hk hhalf
      rw [Finset.mem_Ico] at hk
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num [threshold]
    · have h := ((cost_le_iff 1 9 _).mp le_rfl).2 3 (Finset.mem_Ico.mpr (by omega))
      norm_num [threshold] at h
      exact h
  · apply le_antisymm
    · refine (strong_cost_iff 10 _).mpr ⟨by norm_num, ?_⟩
      intro k hk hhalf
      rw [Finset.mem_Ico] at hk
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num [threshold]
    · have h := ((cost_le_iff 1 10 _).mp le_rfl).2 3 (Finset.mem_Ico.mpr (by omega))
      norm_num [threshold] at h
      exact h

#print axioms charge
#print axioms debit
#print axioms test
#print axioms adjacent
#print axioms sharp_identity
#print axioms slot_iff
#print axioms positive_target
#print axioms nonminimal_target
#print axioms minimal_witness
#print axioms charging_bound
#print axioms region
#print axioms region_bound
#print axioms dominance
#print axioms sharp_iff
#print axioms threshold
#print axioms threshold_iff
#print axioms cost
#print axioms cost_le_iff
#print axioms cost_iff
#print axioms cost_mem
#print axioms cost_isLeast
#print axioms sharp_quota
#print axioms proper_quota
#print axioms sharp_sum
#print axioms neutral_replacement
#print axioms strong_weight
#print axioms strong_cost_iff
#print axioms proper_eq
#print axioms five_costs
#print axioms universal
#print axioms region_iff_universal
#print axioms cost_iff_universal
#print axioms cost_isLeast_universal
#print axioms nine_ten_costs

end JohnstonRegion
