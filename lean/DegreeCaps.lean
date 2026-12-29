import BoundedMatching
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort

/-! Maximum offline appearances, with no advance notice of individual degrees. -/
namespace DegreeGap.Caps
open Finset
noncomputable section

def visits : History → ℕ → ℕ
  | [], _ => 0
  | U :: h, i => if i ∈ U then visits h i + 1 else visits h i

def Offline (k : ℕ) (h : History) : Prop := ∀ i, visits h i ≤ k

def Both (k d : ℕ) (V : Block) (h : History) : Prop := Legal d V h ∧ Offline k h

def Grant (k d : ℕ) (V : Block) (n : ℕ) (x : Load) (c : ℝ) : Prop :=
  ∀ h W, List.length h = n → Both k d V h → Matching h W → c * W.card ≤ mass x h V

def Frac (k d : ℕ) : Set ℝ := {c | ∀ V n, ∃ x, Feasible x ∧ Grant k d V n x c}

def Rand (k d : ℕ) : Set ℝ :=
  {c | ∀ V n, ∃ P : RandomPolicy V, Grant k d V n P.load c}

variable {k d : ℕ} {h : History} {V W U : Block}

theorem Offline.prev (hl : Offline k (U :: h)) : Offline k h := by
  intro i
  have he := hl i
  rw [visits] at he
  split at he <;> omega

theorem Both.prev (hl : Both k d V (U :: h)) : Both k d V h :=
  ⟨fun A ha => hl.1 A (List.mem_cons_of_mem U ha), hl.2.prev⟩

theorem Both.now (hl : Both k d V (U :: h)) : U ⊆ V := (hl.1 U (List.mem_cons_self ..)).1

theorem Rand.subset : Rand k d ⊆ Frac k d := by
  intro c hc V n
  obtain ⟨P, hp⟩ := hc V n
  exact ⟨P.load, P.feasible, hp⟩

/-- A prefix certificate. The online charge is the increment of total value
minus the increment of offline credits. -/
structure Ledger (k d : ℕ) (V : Block) (x a : Load) (c : ℝ) : Prop where
  init : ∀ i, a [] i = 0
  value : ∀ i, x [] i = 0
  rise : ∀ h U, Both k d V (U :: h) → ∀ i, a h i ≤ a (U :: h) i
  funded : ∀ h U, Both k d V (U :: h) →
    mass a (U :: h) V - mass a h V ≤ mass x (U :: h) V - mass x h V
  edge : ∀ h U, Both k d V (U :: h) → ∀ i ∈ U,
    c + (mass a (U :: h) V - mass a h V) ≤
      (mass x (U :: h) V - mass x h V) + a (U :: h) i

variable {x a : Load} {c : ℝ}

theorem Ledger.protect (L : Ledger k d V x a c) (hl : Both k d V h) (hm : Matching h W) :
    c * W.card + mass a h V ≤ mass x h V + mass a h W ∧
    W ⊆ V ∧ ∀ i, 0 ≤ a h i := by
  induction hm with
  | nil => simp [mass, L.init, L.value]
  | @skip h W U _ ih =>
    obtain ⟨hp, hw, hn⟩ := ih hl.prev
    have hr : mass a h W ≤ mass a (U :: h) W :=
      sum_le_sum fun i _ => L.rise h U hl i
    exact ⟨by linarith only [hp, hr, L.funded h U hl], hw,
      fun i => (hn i).trans (L.rise h U hl i)⟩
  | @edge h W U i _ hi hni ih =>
    obtain ⟨hp, hw, hn⟩ := ih hl.prev
    have hr : mass a h W ≤ mass a (U :: h) W :=
      sum_le_sum fun j _ => L.rise h U hl j
    have he : mass a (U :: h) (insert i W) =
        a (U :: h) i + mass a (U :: h) W := sum_insert hni
    refine ⟨?_, insert_subset (hl.now hi) hw, fun j => (hn j).trans (L.rise h U hl j)⟩
    rw [card_insert_of_notMem hni, Nat.cast_add, Nat.cast_one, he]
    linarith only [hp, hr, L.edge h U hl i hi]

theorem Ledger.guarantee (L : Ledger k d V x a c) (n : ℕ) : Grant k d V n x c := by
  intro h W _ hl hm
  obtain ⟨hp, hw, hn⟩ := L.protect hl hm
  have hi : mass a h W ≤ mass a h V :=
    sum_le_sum_of_subset_of_nonneg hw (fun i _ _ => hn i)
  linarith only [hp, hi]

/-- The running arithmetic mean bounds the product of the unspent factors
from above. The empty mean may be taken to be one. -/
def Reserve (n : ℕ) (base spent price : ℝ) : Prop :=
  ∃ z : ℝ, 0 < z ∧ spent + n * z = n ∧ base ≤ price * z ^ n

variable {n : ℕ} {b s p q f : ℝ}

private theorem mean_product {z u : ℝ} (hz : 0 < z) (hu : 0 < u) (n : ℕ) :
    ∃ y : ℝ, 0 < y ∧ (n + 1 : ℝ) * y = n * z + u ∧ z ^ n * u ≤ y ^ (n+1) := by
  let y := ((n : ℝ) * z + u) / (n + 1 : ℝ)
  have hy : 0 < y := by unfold y; positivity
  have he : (n + 1 : ℝ) * y = n * z + u := mul_div_cancel₀ _ (by positivity)
  refine ⟨y, hy, he, ?_⟩
  have hb := pow_add_mul_le_add_pow hz.le (show 0 ≤ 2*z + (y-z) by linarith) (n+1)
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, show z + (y-z) = y by ring, pow_succ] at hb
  have hv := congrArg (fun t : ℝ => z^n * t) he
  linarith only [hb, hv]

theorem Reserve.step (hR : Reserve n b s p) (hp : 0 < p) (hq : 0 < q)
    (he : q * (1-f) = p) : Reserve (n+1) b (s+f) q := by
  obtain ⟨z, hz, hs, hb⟩ := hR
  have hu : 0 < 1-f := pos_of_mul_pos_right (he.symm ▸ hp : 0 < q * (1-f)) hq.le
  obtain ⟨y, hy, heq, hmean⟩ := mean_product hz hu n
  refine ⟨y, hy, ?_, hb.trans ?_⟩
  · push_cast
    linarith only [hs, heq]
  · calc
      p * z^n = q * (z^n * (1-f)) := by rw [← he]; ring
      _ ≤ q * y^(n+1) := mul_le_mul_of_nonneg_left hmean hq.le

theorem Reserve.pad (hR : Reserve n b s p) (hp : 0 < p) (hn : n ≤ k) :
    Reserve k b s p := by
  induction k, hn using Nat.le_induction with
  | base => exact hR
  | succ k _ ih => simpa using ih.step hp hp (f := 0) (by ring)

theorem Reserve.safe (hk : 2 ≤ k) (hR : Reserve n (ratio k ^ k) s p)
    (hp : 0 < p) (hu : p ≤ 1) (hn : n ≤ k) : s ≤ 1 := by
  obtain ⟨z, hz, hsum, hprod⟩ := hR.pad hp hn
  have hr : ratio k ≤ z := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h hz.le (show k ≠ 0 by omega)
    exact hlt.not_ge (hprod.trans (mul_le_of_le_one_left (by positivity) hu))
  linarith only [hsum, ratio_mul hk, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg k)]

end
end DegreeGap.Caps

namespace DegreeGap.Caps
open Finset
noncomputable section

/-- At a threshold v, divide each price increase by v to find its allocation.
This differs from a unit budget for the price increases themselves. -/
private def bid (p : Amounts) (B : Block) : ℝ :=
  if 1 < B.card then (∑ i ∈ B, p i) / (B.card - 1 : ℝ) else 1

def threshold (p : Amounts) (U : Block) : ℝ :=
  let bids := U.powerset.image (bid p)
  (insert (1 : ℝ) bids).min' (insert_nonempty 1 _)

def liftPrice (p : Amounts) (U : Block) (i : ℕ) : ℝ :=
  if i ∈ U then max (p i) (threshold p U) else p i

def rise (p : Amounts) (U : Block) := ∑ i ∈ U, (liftPrice p U i - p i)

variable {p : Amounts} {U : Block}

theorem threshold_le (p : Amounts) (U : Block) : threshold p U ≤ 1 :=
  min'_le _ _ (mem_insert_self _ _)

theorem threshold_pos (hp : ∀ i, 0 < p i) (U : Block) : 0 < threshold p U := by
  have hm : threshold p U ∈ insert (1:ℝ) (U.powerset.image (bid p)) := min'_mem _ _
  rcases mem_insert.mp hm with he | he
  · rw [he]; exact one_pos
  obtain ⟨B, _, hB⟩ := mem_image.mp he
  rw [← hB, bid]
  split
  · rename_i hc
    have hn := card_pos.mp (show 0 < B.card by omega)
    exact div_pos (sum_pos (fun i _ => hp i) hn)
      (sub_pos.mpr (by exact_mod_cast hc))
  · exact one_pos

theorem price_rises (p : Amounts) (U : Block) (i : ℕ) : p i ≤ liftPrice p U i := by
  unfold liftPrice
  split
  · exact le_max_left _ _
  · exact le_rfl

private theorem cost_subset (hp : ∀ i, 0 < p i) {B : Block} (hB : B ⊆ U) :
    ∑ i ∈ B, (threshold p U - p i) ≤ threshold p U := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  by_cases hb : 1 < B.card
  · have he : threshold p U ≤ bid p B :=
      min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨B, mem_powerset.mpr hB, rfl⟩))
    rw [bid, ite_eq_left hb] at he
    have hpos : 0 < (B.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hb)
    linarith only [(le_div_iff₀ hpos).mp he]
  · have hsize : (B.card : ℝ) ≤ 1 := by exact_mod_cast (le_of_not_gt hb)
    exact (sub_le_self _ (sum_nonneg fun i _ => (hp i).le)).trans
      (mul_le_of_le_one_left (threshold_pos hp U).le hsize)

theorem rise_le (hp : ∀ i, 0 < p i) (U : Block) : rise p U ≤ threshold p U := by
  let B := U.filter (fun i => p i < threshold p U)
  have hB : B ⊆ U := filter_subset _ _
  calc
    _ = ∑ i ∈ B, (liftPrice p U i - p i) := by
      symm
      apply sum_subset hB
      intro i hi hn
      have he : threshold p U ≤ p i :=
        le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi, h⟩))
      simp [liftPrice, hi, max_eq_left he]
    _ = ∑ i ∈ B, (threshold p U - p i) := by
      apply sum_congr rfl
      intro i hi
      rw [liftPrice, ite_eq_left (hB hi), max_eq_right (mem_filter.mp hi).2.le]
    _ ≤ threshold p U := cost_subset hp hB

theorem rise_full (hp : ∀ i, 0 < p i) (ht : threshold p U < 1) :
    rise p U = threshold p U := by
  have hm : threshold p U ∈ insert (1:ℝ) (U.powerset.image (bid p)) := min'_mem _ _
  obtain ⟨B, hb, heq⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left ht.ne)
  have hB := mem_powerset.mp hb
  have hbig : 1 < B.card := by
    by_contra hn
    rw [bid, ite_eq_right hn] at heq
    exact ht.ne heq.symm
  rw [bid, ite_eq_left hbig] at heq
  have hpos : 0 < (B.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hbig)
  have hh := (div_eq_iff hpos.ne').mp heq
  refine le_antisymm (rise_le hp U) ?_
  calc
    _ = ∑ i ∈ B, (threshold p U - p i) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      linarith only [hh]
    _ ≤ ∑ i ∈ B, (liftPrice p U i - p i) := by
      apply sum_le_sum
      intro i hi
      rw [liftPrice, ite_eq_left (hB hi)]
      exact sub_le_sub (le_max_right _ _) le_rfl
    _ ≤ rise p U := sum_le_sum_of_subset_of_nonneg hB
      (fun i _ _ => sub_nonneg.mpr (price_rises p U i))

def tag (k : ℕ) : Load
  | [], _ => ratio k ^ k
  | U :: h, i => liftPrice (tag k h) U i

def spend (k : ℕ) : Load
  | [], _ => 0
  | U :: h, i => spend k h i + (tag k (U :: h) i - tag k h i) / threshold (tag k h) U

variable {k d : ℕ} {h : History}

theorem tag_pos (hk : 2 ≤ k) (h : History) (i : ℕ) : 0 < tag k h i := by
  induction h with
  | nil => exact pow_pos (ratio_pos hk) _
  | cons U h ih => exact ih.trans_le (price_rises (tag k h) U i)

theorem tag_le (hk : 2 ≤ k) (h : History) (i : ℕ) : tag k h i ≤ 1 := by
  induction h with
  | nil => exact pow_le_one₀ (ratio_pos hk).le (ratio_bounds hk).2.le
  | cons U h ih =>
    rw [tag, liftPrice]
    split
    · exact max_le ih (threshold_le _ _)
    · exact ih

theorem tag_up (k : ℕ) (h : History) (U : Block) (i : ℕ) :
    tag k h i ≤ tag k (U :: h) i := price_rises _ _ _

theorem tag_same (k : ℕ) (h : History) (U : Block) (i : ℕ) (hi : i ∉ U) :
    tag k (U :: h) i = tag k h i := by rw [tag, liftPrice, ite_eq_right hi]

theorem spend_same (k : ℕ) (h : History) (U : Block) (i : ℕ) (hi : i ∉ U) :
    spend k (U :: h) i = spend k h i := by simp [spend, tag_same k h U i hi]

theorem spend_up (hk : 2 ≤ k) (h : History) (U : Block) (i : ℕ) :
    spend k h i ≤ spend k (U :: h) i := by
  rw [spend]
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (tag_up k h U i))
    (threshold_pos (tag_pos hk h) U).le)

theorem spend_reserve (hk : 2 ≤ k) (h : History) (i : ℕ) :
    Reserve (visits h i) (ratio k ^ k) (spend k h i) (tag k h i) := by
  induction h with
  | nil => exact ⟨1, one_pos, by simp [visits, spend], by simp [tag, visits]⟩
  | cons U h ih =>
    by_cases hi : i ∈ U
    · rw [visits, ite_eq_left hi, spend]
      apply ih.step (tag_pos hk h i) (tag_pos hk (U :: h) i)
      rw [tag, liftPrice, ite_eq_left hi]
      rcases le_total (tag k h i) (threshold (tag k h) U) with he | he
      · rw [max_eq_right he, mul_sub, mul_one,
            mul_div_cancel₀ _ (threshold_pos (tag_pos hk h) U).ne']
        ring
      · rw [max_eq_left he]
        simp
    · rw [visits, ite_eq_right hi, spend_same k h U i hi, tag_same k h U i hi]
      exact ih

theorem spend_safe (hk : 2 ≤ k) (hl : Offline k h) (i : ℕ) : spend k h i ≤ 1 :=
  (spend_reserve hk h i).safe hk (tag_pos hk h i) (tag_le hk h i) (hl i)

theorem spend_gain (k : ℕ) (h : History) (U : Block) :
    gain (spend k) h U = rise (tag k h) U / threshold (tag k h) U := by
  rw [gain, mass, mass, ← sum_sub_distrib, rise, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [spend, add_sub_cancel_left, div_eq_mul_inv]
  rfl

/-- Extend the algorithm to unrestricted histories, as required by Feasible. -/
def cutSpend (k : ℕ) : Load := fun h i => min 1 (spend k h i)

theorem cut_feasible (hk : 2 ≤ k) : Feasible (cutSpend k) := by
  constructor
  · intro i; simp [cutSpend, spend]
  · intro h i
    have h0 : 0 ≤ spend k h i := by
      induction h with
      | nil => exact le_rfl
      | cons U h ih => exact ih.trans (spend_up hk h U i)
    exact le_min zero_le_one h0
  · intro h i; exact min_le_left _ _
  · intro h U i; exact min_le_min le_rfl (spend_up hk h U i)
  · intro h U i hi; simp only [cutSpend, spend_same k h U i hi]
  · intro h U
    have hg : gain (spend k) h U ≤ 1 := by
      rw [spend_gain, div_le_iff₀ (threshold_pos (tag_pos hk h) U), one_mul]
      exact rise_le (tag_pos hk h) U
    refine le_trans ?_ hg
    rw [gain, gain, mass, mass, mass, mass, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    change min 1 (spend k (U :: h) i) - min 1 (spend k h i) ≤ _
    rcases le_total 1 (spend k h i) with he | he
    · rw [min_eq_left he, min_eq_left (he.trans (spend_up hk h U i))]
      exact (sub_self _).le.trans (sub_nonneg.mpr (spend_up hk h U i))
    · rw [min_eq_right he]
      exact sub_le_sub (min_le_right _ _) le_rfl

end
end DegreeGap.Caps

namespace DegreeGap.Caps
open Finset
noncomputable section

def credit (k : ℕ) : Load := fun h i => tag k h i - ratio k ^ k

variable {k d : ℕ} {V U : Block} {h : History}

private theorem credit_total (k : ℕ) (h : History) (hu : U ⊆ V) :
    mass (credit k) (U :: h) V - mass (credit k) h V = rise (tag k h) U := by
  rw [mass_stay (x := credit k) (h := h) (H := U :: h) (S := U)
    (fun i hi => by rw [credit, credit, tag_same k h U i hi]) hu]
  rw [mass, mass, ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [credit, sub_sub_sub_cancel_right]
  rfl

theorem spend_identity (hk : 2 ≤ k) (h : History) (hu : U ⊆ V) :
    mass (spend k) (U :: h) V - mass (spend k) h V =
      mass (credit k) (U :: h) V - mass (credit k) h V + (1 - threshold (tag k h) U) := by
  rw [credit_total k h hu, mass_stay (spend_same k h U) hu]
  change gain (spend k) h U = _
  rw [spend_gain]
  rcases (threshold_le (tag k h) U).eq_or_lt with he | he
  · simp [he]
  · rw [rise_full (tag_pos hk h) he, div_self (threshold_pos (tag_pos hk h) U).ne']
    ring

theorem spend_ledger (hk : 2 ≤ k) (d : ℕ) (V : Block) :
    Ledger k d V (spend k) (credit k) (benchmark k) where
  init := fun _ => by simp [credit, tag]
  value := fun _ => rfl
  rise := fun h U _ i => sub_le_sub (tag_up k h U i) le_rfl
  funded := by
    intro h U hl
    rw [spend_identity hk h hl.now]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (threshold_le _ _))
  edge := by
    intro h U hl i hi
    have hu : threshold (tag k h) U ≤ tag k (U :: h) i := by
      rw [tag, liftPrice, ite_eq_left hi]
      exact le_max_right _ _
    rw [spend_identity hk h hl.now, benchmark, credit]
    linarith only [hu]

/-- No arriving-degree bound is needed in the algorithm. -/
theorem offline_lower (hk : 2 ≤ k) (d : ℕ) : benchmark k ∈ Frac k d := by
  intro V n
  refine ⟨cutSpend k, cut_feasible hk, ?_⟩
  intro h W hn hl hm
  have he : mass (cutSpend k) h V = mass (spend k) h V :=
    sum_congr rfl (fun i _ => min_eq_right (spend_safe hk hl.2 i))
  rw [he]
  exact (spend_ledger hk d V).guarantee n h W hn hl hm

theorem pair_lower (hk : 2 ≤ k) (hd : 2 ≤ d) : benchmark (min k d) ∈ Frac k d := by
  rcases le_total k d with he | he
  · rw [min_eq_left he]
    exact offline_lower hk d
  · rw [min_eq_right he]
    intro V n
    exact ⟨balance, balance_feasible, fun h W _ hl hm => fractional_guarantee hd V h W hl.1 hm⟩

end
end DegreeGap.Caps

/-! Compose one-row layers, keeping the number of visits to every label.
The prefix and its continuation are recovered from the play certificate. -/
namespace DegreeGap.Caps.Rows
open Finset

variable {x : Load} {d m n : ℕ} {h j k H : History} {S U A T : Block} {q : ℝ}

private theorem drop_play (p : Play d h S H) : H.drop S.card = h := by
  induction p with
  | done => simp
  | @step h S U i H _ hi hs _ ih =>
    rw [← card_erase_add_one (hs hi), ← List.drop_drop, ih]
    rfl

private theorem outside (p : Play d h S H) (i : ℕ) (hi : i ∉ S) :
    visits H i = visits h i := by
  induction p with
  | done => rfl
  | @step h S U a H _ _ hs _ ih =>
    rw [ih (fun he => hi (mem_erase.mp he).2), visits, ite_eq_right (fun he => hi (hs he))]

/-- A single row takes exactly one step. Only labels of that row can be visited. -/
private theorem one_visit (hd : 2 ≤ d) (hu : U.card = d) (r : Layer d x h U 1 q j A)
    (i : ℕ) : visits j i ≤ visits h i + if i ∈ U then 1 else 0 := by
  obtain ⟨H, p⟩ := finish_singles hd j A
  have p' := r.finish p
  by_cases hi : i ∈ U
  · have he : j.drop 1 = h := by
      rw [← drop_play p, List.drop_drop, show A.card + 1 = U.card by rw [r.size]; omega]
      exact drop_play p'
    rw [← he, ite_eq_left hi]
    cases j with
    | nil => simp
    | cons V l =>
      change visits (V :: l) i ≤ visits l i + 1
      rw [visits]
      split <;> omega
  · rw [ite_eq_right hi, ← outside p i (fun e => hi (r.sub e)), outside p' i hi, add_zero]

/-- In a batch every row uses a disjoint set of labels. -/
structure Batch (d : ℕ) (x : Load) (h : History) (S : Block) (m : ℕ) (q : ℝ)
    (k : History) (T : Block) : Prop extends Layer d x h S m q k T where
  stepCount : ∀ i, visits k i ≤ visits h i + if i ∈ S then 1 else 0

private theorem join (hd : 2 ≤ d) (hu : U.card = d) (hUS : U ⊆ S)
    (first : Layer d x h U 1 q j A) (rest : Batch d x j (S \ U) m 0 k T) :
    Batch d x h S (m+1) q k (T ∪ A) := by
  have hdU : Disjoint T U := disjoint_left.mpr
    (fun _ he => (mem_sdiff.mp (rest.sub he)).2)
  have same (V : Block) (hv : V ⊆ U) : mass x k V = mass x j V :=
    sum_congr rfl (fun i hi => rest.outside i (fun he => (mem_sdiff.mp he).2 (hv hi)))
  have before : mass x j (S \ U) = mass x h (S \ U) :=
    sum_congr rfl (fun i hi => first.outside i (mem_sdiff.mp hi).2)
  have part (g : History) : mass x g (S \ U) + mass x g U = mass x g S := by
    rw [← mass_union x g sdiff_disjoint, sdiff_union_of_subset hUS]
  have hdA := hdU.mono_right first.sub
  refine ⟨⟨union_subset (rest.sub.trans sdiff_subset) (first.sub.trans hUS),
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [card_union_of_disjoint hdA, rest.size, first.size, Nat.mul_one, Nat.mul_succ]
  · intro i hi
    exact (rest.outside i (fun e => hi (mem_sdiff.mp e).1)).trans
      (first.outside i (fun e => hi (hUS e)))
  · intro R hR H p
    have ds : Disjoint (S \ U) (A ∪ R) :=
      disjoint_union_right.mpr ⟨sdiff_disjoint.mono_right first.sub, hR.mono_left sdiff_subset⟩
    have du : Disjoint U ((S \ U) ∪ R) :=
      disjoint_union_right.mpr ⟨sdiff_disjoint.symm, hR.mono_left hUS⟩
    have htail := rest.extend _ ds H (by rw [← union_assoc]; exact p)
    rw [union_left_comm] at htail
    have hall := first.extend _ du H htail
    rwa [← union_assoc, union_comm U (S \ U), sdiff_union_of_subset hUS] at hall
  · push_cast
    have hf := first.total
    rw [Nat.cast_one] at hf
    linarith only [rest.total, hf, before, part h, part k, same U (Subset.refl _)]
  · rw [mass_union x k hdA, ← part k, mul_add, same U (Subset.refl _), same A first.sub]
    exact add_le_add rest.retained first.retained
  · intro i
    have ha := one_visit hd hu first i
    have hb := rest.stepCount i
    by_cases hi : i ∈ U
    · simp only [mem_sdiff, hi, hUS hi, not_true_eq_false, and_false, ite_false,
        ite_true, Nat.add_zero] at ha hb ⊢
      exact hb.trans ha
    · simpa [hi] using hb.trans (Nat.add_le_add_right ha _)

private theorem batch (hd : 2 ≤ d) (hx : Feasible x) (h : History)
    (hs : S.card = d * m) : ∃ k T, Batch d x h S m 0 k T := by
  induction m generalizing h S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    exact ⟨h, ∅, ⟨Subset.refl _, by simp, fun _ _ => rfl, fun _ _ _ hp => hp,
      by simp, by simp [mass]⟩, by simp⟩
  | succ m ih =>
    rw [Nat.mul_succ] at hs
    obtain ⟨U, hu, hc⟩ := exists_subset_card_eq (show d ≤ S.card by omega)
    obtain ⟨j, A, r⟩ := form_layer hd hx h (S := U) (m := 1) (by simpa using hc)
    obtain ⟨k, T, z⟩ := ih j (S := S \ U) (by rw [card_sdiff_of_subset hu]; omega)
    exact ⟨k, _, join hd hc hu r z⟩

private theorem prescribed (hd : 2 ≤ d) (hx : Feasible x)
    (hs : S.card = d * m) (hu : U ⊆ S) (hc : U.card = d)
    (hq : gain x h U ≤ 1 - q) : ∃ k T, Batch d x h S m q k T := by
  cases m with
  | zero => have := card_le_card hu; rw [Nat.mul_zero] at hs; omega
  | succ m =>
    rw [Nat.mul_succ] at hs
    obtain ⟨j, A, r⟩ := prescribed_layer hd hx (S := U) (m := 1)
      (by simpa using hc) (Subset.refl U) hc hq
    obtain ⟨k, T, z⟩ := batch hd hx j (S := S \ U) (m := m)
      (by rw [card_sdiff_of_subset hu]; omega)
    exact ⟨k, _, join hd hc hu r z⟩

private theorem singles (hd : 2 ≤ d) (h : History) (S : Block) :
    ∃ H, Play d h S H ∧ ∀ i, visits H i = visits h i + if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on generalizing h with
  | empty => exact ⟨h, .done _, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨H, p, hv⟩ := ih ({i} :: h)
    refine ⟨H, .step (U := {i}) (i := i) (by simp; omega) (by simp) (by simp) ?_, ?_⟩
    · simpa [hi] using p
    · intro j
      rw [hv]
      by_cases he : j = i
      · subst j; simp [visits, hi]
      · simp [visits, he]

end DegreeGap.Caps.Rows

namespace DegreeGap.Caps.Rows
open Finset
noncomputable section

variable {x : Load} {d m n t b N : ℕ} {h k H : History} {S T : Block} {q : ℝ}

private theorem row_size (hs : S.card = d ^ (t+1) * b) :
    S.card = d * (d ^ t * b) := by rw [hs, pow_succ', mul_assoc]

private theorem left_size (l : Batch d x h S (d ^ t * b) q k T) :
    T.card = d ^ t * ((d-1) * b) := by rw [l.size]; ring

private theorem Batch.tally (l : Batch d x h S m q k T)
    (hn : ∀ i, visits H i ≤ visits k i + n) :
    ∀ i, visits H i ≤ visits h i + (n+1) := by
  intro i
  have h1 := l.stepCount i
  have h2 := hn i
  split at h1 <;> omega

/-- The loss already obtained on future rows is carried unchanged.
An additional expected shortfall q in this batch costs at least q/d. -/
private theorem Batch.deduct (hd : 2 ≤ d) (hx : Feasible x) (hs : S.card = d * m)
    (l : Batch d x h S m q k T) (p : Play d k T H) (hq : 0 ≤ q) {e : ℝ}
    (next : mass x H T - mass x k T ≤ future d t T.card (mass x k T) - e) :
    mass x H S - mass x h S ≤ future d (t+1) S.card (mass x h S) - e - q / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsm : (S.card : ℝ) / d = m := by
    rw [hs, Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ hd0.ne']
  have ht : (T.card : ℝ) = ratio d * S.card := by
    rw [hs, Nat.cast_mul, ← mul_assoc, ratio_mul hd, l.size, Nat.cast_mul, Nat.cast_sub (by omega)]
    simp
  have htm : (T.card : ℝ) / d = ratio d * m := by rw [ht, mul_div_assoc, hsm]
  have hts : (T.card : ℝ) = S.card - m := by
    rw [ht, hs, Nat.cast_mul, ← mul_assoc, ratio_mul hd]
    ring
  have hr := mul_le_mul_of_nonneg_left l.retained (pow_nonneg (ratio_pos hd).le t)
  have h1 : ratio d ^ t ≤ 1 := pow_le_one₀ (ratio_pos hd).le (ratio_bounds hd).2.le
  have hl : 1 / (d : ℝ) ≤ 1 - ratio d ^ t * ratio d := by
    have hi : 1 / (d : ℝ) = 1 - ratio d :=
      (div_eq_iff hd0.ne').mpr (by linarith only [ratio_mul hd])
    linarith only [hi, mul_le_mul_of_nonneg_right h1 (ratio_pos hd).le]
  have hg := mul_le_mul_of_nonneg_left l.total ((by positivity : (0:ℝ) ≤ 1 / d).trans hl)
  have hq' := mul_le_mul_of_nonneg_right hl hq
  rw [div_mul_eq_mul_div, one_mul] at hq'
  have tr := mass_stay (p.outside hx) l.sub
  rw [future, htm, hts] at next
  rw [future, pow_succ, hsm, Nat.cast_add, Nat.cast_one]
  linarith only [tr, hg, hr, next, hq']

theorem retirement_play (hd : 2 ≤ d) (hx : Feasible x) (h : History)
    (hs : S.card = d ^ t * b) :
    ∃ H, Play d h S H ∧ (∀ i, visits H i ≤ visits h i + (t+1)) ∧
      mass x H S - mass x h S ≤ future d t S.card (mass x h S) := by
  induction t generalizing h S b with
  | zero =>
    obtain ⟨H, hp, hv⟩ := singles hd h S
    refine ⟨H, hp, fun i => ?_, ?_⟩
    · rw [hv]
      split <;> omega
    · simp only [future, pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul]
      linarith only [mass_le hx H S]
  | succ t ih =>
    obtain ⟨k, T, l⟩ := batch hd hx h (row_size hs)
    obtain ⟨H, p, hv, hnext⟩ := ih k (left_size l)
    refine ⟨H, l.finish p, l.tally hv, ?_⟩
    simpa using l.bound hd hx (row_size hs) p hnext

private theorem force (hd : 2 ≤ d) (hx : Feasible x) (coll : Collision x d N)
    (hs : S.card = d ^ (t+1) * b) (hn : S.card ≤ N) (hz : (d : ℝ) ≤ mass x h S) :
    ∃ H, Play d h S H ∧ (∀ i, visits H i ≤ visits h i + (t+1+1)) ∧
      mass x H S - mass x h S ≤ future d (t+1) S.card (mass x h S) - amplitude N / d := by
  obtain ⟨U, hu, hc, hq⟩ := coll h S hn hz
  obtain ⟨k, T, l⟩ := prescribed hd hx (row_size hs) hu hc hq
  obtain ⟨H, hp, hv, hb⟩ := retirement_play hd hx k (left_size l)
  refine ⟨H, l.finish hp, l.tally hv, ?_⟩
  simpa using l.deduct hd hx (row_size hs) hp (amplitude_pos N).le
    (t := t) (e := 0) (by simpa using hb)

theorem strict_play (hd : 2 ≤ d) (hx : Feasible x) (coll : Collision x d N)
    (hs : S.card = d ^ (t+1+1) * b) (hn : S.card = N)
    (hm : 4 * d ≤ d ^ (t+1) * b) (hz : mass x h S = 0) :
    ∃ H, Play d h S H ∧ (∀ i, visits H i ≤ visits h i + (t+1+1+1)) ∧
      mass x H S ≤ future d (t+1+1) S.card 0 - amplitude N / d := by
  obtain ⟨k, T, l⟩ := batch hd hx h (row_size hs)
  have hsmall := card_le_card l.sub
  have side : T.card ≤ N := by omega
  by_cases hlarge : (d : ℝ) ≤ mass x k T
  · obtain ⟨H, p, hv, hb⟩ := force hd hx coll (left_size l) side hlarge
    refine ⟨H, l.finish p, l.tally hv, ?_⟩
    simpa [hz] using l.deduct hd hx (row_size hs) p le_rfl hb
  · have hm' : (4:ℝ)*d ≤ ↑(d ^ (t+1) * b) := by exact_mod_cast hm
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hn0 : 0 ≤ mass x k S := sum_nonneg fun i _ => hx.lo k i
    have hab : (1/2:ℝ) * mass x k S ≤ mass x k T :=
      (mul_le_mul_of_nonneg_right (ratio_bounds hd).1 hn0).trans l.retained
    have l' : Batch d x h S (d ^ (t+1) * b) (amplitude N) k T :=
      { l with total := by linarith only [hab, hm', hd', hlarge, hz, amplitude_le_one N] }
    obtain ⟨H, p, hv, hb⟩ := retirement_play hd hx k (left_size l)
    refine ⟨H, l.finish p, l.tally hv, ?_⟩
    simpa [hz] using l'.deduct hd hx (row_size hs) p (amplitude_pos N).le
      (t := t+1) (e := 0) (by simpa using hb)

end
end DegreeGap.Caps.Rows

namespace DegreeGap.Caps
open Finset
noncomputable section

variable {r k d : ℕ} {V : Block} {h : History} {x : Load}

private theorem finish_play (hkd : r ≤ d) (hp : Play r [] V h) (ho : Offline k h) :
    h.length = V.card ∧ Both k d V h ∧ Matching h V := by
  have hl := hp.legal (Subset.refl _) (by simp [Legal])
  refine ⟨by simpa using hp.length, ⟨fun U hu => ⟨(hl U hu).1, (hl U hu).2.trans hkd⟩, ho⟩, ?_⟩
  simpa using hp.matched .nil (by simp)

private theorem short_size (hr : 2 ≤ r) : count r = r ^ (r-1) * (r*4) := by
  calc
    _ = r ^ (r-1+1) * 4 := by rw [count, show r-1+1 = r by omega]
    _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem short_value (hr : 2 ≤ r) (s : ℝ) :
    future r (r-1) s 0 = benchmark r * s := by
  have hp : ratio r ^ r = ratio r ^ (r-1) * ratio r := by
    rw [← pow_succ, show r - 1 + 1 = r by omega]
  rw [future, benchmark, hp, Nat.cast_sub (by omega), Nat.cast_one, ratio, div_eq_mul_inv,
    div_eq_mul_inv]
  ring

theorem pair_obstruction (hr : 2 ≤ r) (hk : r ≤ k) (hd : r ≤ d) (hx : Feasible x)
    (hv : V.card = count r) :
    ∃ h, h.length = V.card ∧ Both k d V h ∧ Matching h V ∧
      mass x h V ≤ benchmark r * V.card := by
  obtain ⟨H, p, hv', hb⟩ := Rows.retirement_play hr hx [] (hv.trans (short_size hr))
  have ho : Offline k H := by
    intro i
    have hi := hv' i
    rw [visits] at hi
    omega
  obtain ⟨hl, hl', hm⟩ := finish_play hd p ho
  rw [mass_start hx, sub_zero, short_value hr] at hb
  exact ⟨H, hl, hl', hm, hb⟩

private theorem layer_parameters (hr : 2 ≤ r) (hk : r ≤ k) (hk' : 3 ≤ k) :
    ∃ t b : ℕ, count r = r ^ (t+1+1) * b ∧ 4 * r ≤ r ^ (t+1) * b ∧ t+1+1+1 ≤ k ∧
      ∀ s, future r (t+1+1) s 0 = benchmark r * s := by
  by_cases he : r = 2
  · subst r
    refine ⟨0, 4, rfl, by decide, hk', ?_⟩
    intro s
    norm_num [future, benchmark, ratio]
    ring
  · have ht : r-3+1+1 = r-1 := by omega
    refine ⟨r-3, r*4, by rw [ht, short_size hr], ?_, by omega, ?_⟩
    · have hpow := Nat.one_le_pow (r-3+1) r (show 0 < r by omega)
      rw [Nat.mul_comm 4 r]
      exact le_mul_of_one_le_left (Nat.zero_le _) hpow
    · intro s
      rw [ht, short_value hr]

/-- Perfect witnesses with at most k appearances per label. The two-row
case r=2 uses three visits, whereas every r≥3 needs only r visits. -/
theorem pair_integral_obstruction (hr : 2 ≤ r) (hk : r ≤ k) (hk' : 3 ≤ k)
    (hd : r ≤ d) (hv : V.card = count r) (P : RandomPolicy V) :
    ∃ h, h.length = V.card ∧ Both k d V h ∧ Matching h V ∧
      mass P.load h V ≤ (benchmark r - gap r) * V.card := by
  obtain ⟨t, b, hs, hrows, hc, he⟩ := layer_parameters hr hk hk'
  have coll := P.collision hr
  rw [hv] at coll
  obtain ⟨H, p, hv', hb⟩ := Rows.strict_play hr P.feasible coll (hv.trans hs) hv hrows
    (mass_start P.feasible V)
  have ho : Offline k H := by
    intro i
    have hi := hv' i
    rw [visits] at hi
    omega
  obtain ⟨hl, hl', hm⟩ := finish_play hd p ho
  refine ⟨H, hl, hl', hm, ?_⟩
  have pos : (0 : ℝ) < count r := by exact_mod_cast count_pos hr
  rw [sub_mul, gap, hv, div_mul_cancel₀ _ pos.ne']
  rwa [he, hv] at hb

theorem pair_fractional_optimum (hk : 2 ≤ k) (hd : 2 ≤ d) :
    IsGreatest (Frac k d) (benchmark (min k d)) := by
  refine ⟨pair_lower hk hd, ?_⟩
  intro c hc
  have hr : 2 ≤ min k d := le_min hk hd
  let V := range (count (min k d))
  have hv : V.card = count (min k d) := card_range _
  obtain ⟨x, hx, ha⟩ := hc V V.card
  obtain ⟨h, hl, hl', hm, hb⟩ := pair_obstruction hr (min_le_left _ _) (min_le_right _ _) hx hv
  have pos : (0 : ℝ) < V.card := by rw [hv]; exact_mod_cast count_pos hr
  exact le_of_mul_le_mul_right ((ha h V hl hl' hm).trans hb) pos

theorem rand_upper (hk : 3 ≤ k) (hd : 2 ≤ d) :
    benchmark (min k d) - gap (min k d) ∈ upperBounds (Rand k d) := by
  intro c hc
  have hr : 2 ≤ min k d := le_min (by omega) hd
  let V := range (count (min k d))
  have hv : V.card = count (min k d) := card_range _
  obtain ⟨P, ha⟩ := hc V V.card
  obtain ⟨h, hl, hl', hm, hb⟩ := pair_integral_obstruction hr (min_le_left _ _) hk
    (min_le_right _ _) hv P
  have pos : (0 : ℝ) < V.card := by rw [hv]; exact_mod_cast count_pos hr
  exact le_of_mul_le_mul_right ((ha h V hl hl' hm).trans hb) pos

end
end DegreeGap.Caps

/-! A deterministic plan records its set of matched labels on each prefix.
Mixing plans once induces valid joint laws across every extension. -/
namespace DegreeGap.Caps
open Finset
noncomputable section

structure Plan (V : Block) where
  used : History → Block
  init : used [] = ∅
  inside : ∀ h, used h ⊆ V
  advance : ∀ h U, Allowed U (used h) (used (U :: h))

variable {V U B C : Block} {i : ℕ} {h : History}

def Plan.policy (D : Plan V) : RandomPolicy V where
  state h A := if A = D.used h then 1 else 0
  move h U A B := if A = D.used h ∧ B = D.used (U :: h) then 1 else 0
  initial := by intro A _; simp [D.init]
  nonneg := by intros; split <;> norm_num
  total := by intro h; simp [D.inside]
  joint := by intros; split <;> norm_num
  row := by
    intro h U A _
    by_cases he : A = D.used h <;> simp [he, D.inside]
  col := by
    intro h U A _
    by_cases he : A = D.used (U :: h) <;> simp [he, D.inside]
  valid := by
    intro h U A B _ _ hm
    split at hm
    · rename_i he
      rw [he.1, he.2]
      exact D.advance h U
    · simp at hm

theorem Plan.avg_eq (D : Plan V) (h : History) (f : Block → ℝ) :
    D.policy.avg h f = f (D.used h) := by
  simp [RandomPolicy.avg, policy, ite_mul, D.inside]

theorem Plan.load_eq (D : Plan V) (h : History) (i : ℕ) :
    D.policy.load h i = if i ∈ D.used h then 1 else 0 :=
  D.avg_eq h _

theorem Plan.mass_eq (D : Plan V) (h : History) (A : Block) :
    mass D.policy.load h A = ((A ∩ D.used h).card : ℝ) := by
  rw [D.policy.mass_eq, D.avg_eq]

def half (A B : RandomPolicy V) : RandomPolicy V where
  state h X := (A.state h X + B.state h X) / 2
  move h U X Y := (A.move h U X Y + B.move h U X Y) / 2
  initial := by
    intro X hx
    rw [A.initial X hx, B.initial X hx]
    ring
  nonneg := by
    intro h X hx
    exact div_nonneg (add_nonneg (A.nonneg h X hx) (B.nonneg h X hx)) (by norm_num)
  total := by
    intro h
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, A.total, B.total]
    norm_num
  joint := by
    intro h U X Y hx hy
    exact div_nonneg (add_nonneg (A.joint h U X Y hx hy) (B.joint h U X Y hx hy)) (by norm_num)
  row := by
    intro h U X hx
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, A.row h U X hx, B.row h U X hx]
  col := by
    intro h U Y hy
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, A.col h U Y hy, B.col h U Y hy]
  valid := by
    intro h U X Y hx hy hp
    by_cases ha : 0 < A.move h U X Y
    · exact A.valid h U X Y hx hy ha
    · exact B.valid h U X Y hx hy (by linarith only [ha, hp])

theorem half_avg (A B : RandomPolicy V) (h : History) (f : Block → ℝ) :
    (half A B).avg h f = (A.avg h f + B.avg h f) / 2 := by
  unfold RandomPolicy.avg
  simp only [half, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro X _
  ring

theorem half_mass (A B : RandomPolicy V) (h : History) (S : Block) :
    mass (half A B).load h S = (mass A.load h S + mass B.load h S) / 2 := by
  rw [(half A B).mass_eq, half_avg, A.mass_eq, B.mass_eq]

theorem half_load (A B : RandomPolicy V) (h : History) (i : ℕ) :
    (half A B).load h i = (A.load h i + B.load h i) / 2 :=
  half_avg A B h _

/-- The designated fresh label for column s, using the last label if
the list contains fewer than s+1 entries. -/
def nthChoice (F : Block) (s : ℕ) :=
  if hf : 0 < F.card then F.orderEmbOfFin rfl ⟨min s (F.card-1), by omega⟩ else 0

theorem nth_mem {F : Block} (hf : F.Nonempty) (s : ℕ) : nthChoice F s ∈ F := by
  rw [nthChoice, dite_eq_left (card_pos.mpr hf)]
  exact orderEmbOfFin_mem _ _ _

theorem nth_eq {F : Block} (hf : F.Nonempty) (s t : ℕ) :
    nthChoice F s = nthChoice F t ↔ min s (F.card-1) = min t (F.card-1) := by
  simp only [nthChoice, dite_eq_left (card_pos.mpr hf), (F.orderEmbOfFin rfl).injective.eq_iff,
    Fin.mk.injEq]

def fresh (h : History) (U : Block) : Block := U.filter (fun i => visits h i = 0)
def old (h : History) (U : Block) : Block := U.filter (fun i => 0 < visits h i)

def decideNext (s : ℕ) (h : History) (U B : Block) : Block :=
  if (old h U \ B).Nonempty then insert (nthChoice (old h U \ B) 0) B
  else if (fresh h U).Nonempty then insert (nthChoice (fresh h U) s) B
  else B

private theorem add_ok (B : Block) (hi : i ∈ U) : Allowed U B (insert i B) := by
  have he : insert i B \ B ⊆ {i} := by
    intro j hj
    obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
    exact mem_singleton.mpr ((mem_insert.mp hj).resolve_right hn)
  exact ⟨subset_insert _ _, he.trans (singleton_subset_iff.mpr hi),
    (card_le_card he).trans (by simp)⟩

theorem decideNext_ok (s : ℕ) (h : History) (U B : Block) :
    Allowed U B (decideNext s h U B) := by
  unfold decideNext
  split
  · rename_i ho
    exact add_ok B (filter_subset _ _ (mem_sdiff.mp (nth_mem ho _)).1)
  · split
    · rename_i hf
      exact add_ok B (filter_subset _ _ (nth_mem hf _))
    · simp [Allowed]

def run (V : Block) (s : ℕ) : History → Block
  | [] => ∅
  | U :: h => decideNext s h (U ∩ V) (run V s h)

def column (V : Block) (s : ℕ) : Plan V where
  used := run V s
  init := rfl
  inside := by
    intro h
    induction h with
    | nil => exact empty_subset _
    | cons U h ih =>
      intro i hi
      by_cases he : i ∈ run V s h
      · exact ih he
      · exact (mem_inter.mp ((decideNext_ok s h (U ∩ V) (run V s h)).2.1
          (mem_sdiff.mpr ⟨hi, he⟩))).2
  advance := by
    intro h U
    have h0 := decideNext_ok s h (U ∩ V) (run V s h)
    exact ⟨h0.1, h0.2.1.trans inter_subset_left, h0.2.2⟩

def lottery (V : Block) : RandomPolicy V :=
  half (column V 0).policy (half (column V 1).policy (column V 2).policy)

end
end DegreeGap.Caps

namespace DegreeGap.Caps
open Finset
noncomputable section

variable {V U S : Block} {h : History} {i j : ℕ}

/-- Before a label has appeared, no feasible policy can have touched it. -/
theorem untouched {x : Load} (hx : Feasible x) (he : visits h i = 0) : x h i = 0 := by
  induction h with
  | nil => exact hx.start i
  | cons U h ih =>
    by_cases hi : i ∈ U
    · simp [visits, hi] at he
    · rw [hx.stay h U i hi]
      exact ih (by simpa [visits, hi] using he)

theorem unused (V : Block) (s : ℕ) (he : visits h i = 0) : i ∉ run V s h := by
  have ha := untouched (column V s).policy.feasible he
  rw [Plan.load_eq] at ha
  change (if i ∈ run V s h then (1:ℝ) else 0) = 0 at ha
  exact fun hi => by simp [hi] at ha

private theorem full_gain (V : Block) (s : ℕ) (hj : j ∈ S)
    (hb : j ∉ run V s h) (hc : j ∈ run V s (U :: h)) :
    1 ≤ mass (column V s).policy.load (U :: h) S - mass (column V s).policy.load h S := by
  let x := (column V s).policy.load
  have hx := (column V s).policy.feasible
  have hl : (1 : ℝ) = x (U :: h) j - x h j := by
    simp [x, Plan.load_eq, column, hb, hc]
  rw [hl, mass, mass, ← sum_sub_distrib]
  exact single_le_sum (f := fun i => x (U :: h) i - x h i)
    (fun i _ => sub_nonneg.mpr (hx.mono h U i)) hj

private theorem served_old (s : ℕ) (hu : U ⊆ V)
    (he : (old h U \ run V s h).Nonempty) :
    ∃ j ∈ old h U, j ∉ run V s h ∧ j ∈ run V s (U :: h) := by
  obtain ⟨ho, hn⟩ := mem_sdiff.mp (nth_mem he 0)
  refine ⟨_, ho, hn, ?_⟩
  rw [run, inter_eq_left.mpr hu, decideNext, ite_eq_left he]
  exact mem_insert_self _ _

private theorem column_old (s : ℕ) (hu : U ⊆ V) (hi : i ∈ old h U) :
    1 - (column V s).policy.load h i ≤
      mass (column V s).policy.load (U :: h) (old h U) -
      mass (column V s).policy.load h (old h U) := by
  rw [Plan.load_eq]
  change 1 - (if i ∈ run V s h then (1:ℝ) else 0) ≤ _
  by_cases hb : i ∈ run V s h
  · rw [ite_eq_left hb, sub_self]
    exact sub_nonneg.mpr (sum_le_sum fun j _ => (column V s).policy.feasible.mono h U j)
  · rw [ite_eq_right hb, sub_zero]
    obtain ⟨j, hj, hn, hc⟩ := served_old s hu ⟨i, mem_sdiff.mpr ⟨hi, hb⟩⟩
    exact full_gain V s hj hn hc

private theorem column_fresh (s : ℕ) (hu : U ⊆ V) (hf : (fresh h U).Nonempty) :
    1 ≤ mass (column V s).policy.load (U :: h) V - mass (column V s).policy.load h V := by
  by_cases he : (old h U \ run V s h).Nonempty
  · obtain ⟨j, hj, hn, hc⟩ := served_old s hu he
    exact full_gain V s (hu (mem_filter.mp hj).1) hn hc
  · obtain ⟨hj, hn⟩ := mem_filter.mp (nth_mem hf s)
    apply full_gain V s (hu hj) (unused V s hn)
    rw [run, inter_eq_left.mpr hu, decideNext, ite_eq_right he, ite_eq_left hf]
    exact mem_insert_self _ _

/-- The old-label gain pays for the event that a particular old label is free. -/
theorem lottery_old (hu : U ⊆ V) (hi : i ∈ old h U) :
    1 - (lottery V).load h i ≤
      mass (lottery V).load (U :: h) (old h U) - mass (lottery V).load h (old h U) := by
  simp only [lottery, half_load, half_mass]
  linarith only [column_old 0 hu hi, column_old 1 hu hi, column_old 2 hu hi]

theorem lottery_fresh (hu : U ⊆ V) (hf : (fresh h U).Nonempty) :
    1 ≤ mass (lottery V).load (U :: h) V - mass (lottery V).load h V := by
  simp only [lottery, half_mass]
  linarith only [column_fresh 0 hu hf, column_fresh 1 hu hf, column_fresh 2 hu hf]

private theorem off_column (s : ℕ) (hu : U ⊆ V) (hi : i ∈ fresh h U)
    (hne : i ≠ nthChoice (fresh h U) s) :
    (column V s).policy.load (U :: h) i = 0 := by
  have hv := (mem_filter.mp hi).2
  have hn := unused V s hv
  rw [Plan.load_eq]
  change (if i ∈ run V s (U :: h) then (1:ℝ) else 0) = 0
  rw [run, inter_eq_left.mpr hu, decideNext]
  split
  · rename_i he
    have hm := (mem_filter.mp (mem_sdiff.mp (nth_mem he 0)).1).2
    have hx : i ≠ nthChoice (old h U \ run V s h) 0 := by
      intro h0
      rw [← h0, hv] at hm
      exact lt_irrefl _ hm
    simp [hn, hx]
  · rw [ite_eq_left (show (fresh h U).Nonempty from ⟨_, hi⟩)]
    simp [hn, hne]

/-- If there are at least two fresh labels, the load at each of them is at most one half. -/
theorem fresh_half (hu : U ⊆ V) (hi : i ∈ fresh h U) (hc : 2 ≤ (fresh h U).card) :
    (lottery V).load (U :: h) i ≤ 1 / 2 := by
  have hf : (fresh h U).Nonempty := ⟨_, hi⟩
  simp only [lottery, half_load]
  by_cases h0 : i = nthChoice (fresh h U) 0
  · have he (s : ℕ) (hs : 1 ≤ s) : i ≠ nthChoice (fresh h U) s := by
      rw [h0, ne_eq, nth_eq hf]
      omega
    rw [off_column 1 hu hi (he 1 le_rfl), off_column 2 hu hi (he 2 (by decide))]
    linarith only [(column V 0).policy.feasible.hi (U :: h) i]
  · rw [off_column 0 hu hi h0]
    linarith only [(column V 1).policy.feasible.hi (U :: h) i,
      (column V 2).policy.feasible.hi (U :: h) i]

/-- Only the first label may earn positive credit when there are at least three. -/
theorem fresh_quarter (hu : U ⊆ V) (hi : i ∈ fresh h U) (hc : 3 ≤ (fresh h U).card)
    (he : i ≠ nthChoice (fresh h U) 0) :
    (lottery V).load (U :: h) i ≤ 1 / 4 := by
  have hf : (fresh h U).Nonempty := ⟨_, hi⟩
  simp only [lottery, half_load, off_column 0 hu hi he]
  by_cases h1 : i = nthChoice (fresh h U) 1
  · have h2 : i ≠ nthChoice (fresh h U) 2 := by
      rw [h1, ne_eq, nth_eq hf]
      omega
    rw [off_column 2 hu hi h2]
    linarith only [(column V 1).policy.feasible.hi (U :: h) i]
  · rw [off_column 1 hu hi h1]
    linarith only [(column V 2).policy.feasible.hi (U :: h) i]

end
end DegreeGap.Caps

namespace DegreeGap.Caps
open Finset
noncomputable section

variable {x : Load} {V U W : Block} {h : History} {i d : ℕ}

/-- Once granted on a label's first visit, this credit never changes. -/
def firstCredit (x : Load) : Load
  | [], _ => 0
  | U :: h, i => if i ∈ fresh h U then max (x (U :: h) i - 1/4) 0 else firstCredit x h i

theorem credit_once (hx : Feasible x) (hv : visits h i ≤ 1) :
    firstCredit x h i = max (x h i - 1/4) 0 := by
  induction h with
  | nil => norm_num [firstCredit, hx.start]
  | cons U h ih =>
    by_cases hi : i ∈ U
    · rw [visits, ite_eq_left hi] at hv
      have hf : i ∈ fresh h U := mem_filter.mpr ⟨hi, by omega⟩
      rw [firstCredit, ite_eq_left hf]
    · rw [visits, ite_eq_right hi] at hv
      have hn : i ∉ fresh h U := fun he => hi (mem_filter.mp he).1
      rw [firstCredit, ite_eq_right hn, hx.stay h U i hi, ih hv]

private theorem credit_unused (hx : Feasible x) (hv : visits h i = 0) :
    firstCredit x h i = 0 := by
  rw [credit_once hx (by omega), untouched hx hv]
  norm_num

theorem credit_step (hx : Feasible x) (h : History) (U : Block) (i : ℕ) :
    0 ≤ firstCredit x (U :: h) i - firstCredit x h i ∧
      firstCredit x (U :: h) i - firstCredit x h i ≤ x (U :: h) i - x h i := by
  rw [firstCredit]
  split
  · rename_i hf
    have hv := (mem_filter.mp hf).2
    rw [credit_unused hx hv, untouched hx hv, sub_zero, sub_zero]
    exact ⟨le_max_right _ _, max_le (by linarith) (hx.lo _ _)⟩
  · rw [sub_self]
    exact ⟨le_rfl, sub_nonneg.mpr (hx.mono _ _ _)⟩

/-- The gain on any old subset remains after funding all new credits. -/
theorem after_credit (hx : Feasible x) (hw : W ⊆ V) (hh : ∀ i ∈ W, i ∉ fresh h U) :
    mass x (U :: h) W - mass x h W ≤ mass x (U :: h) V - mass x h V -
      (mass (firstCredit x) (U :: h) V - mass (firstCredit x) h V) := by
  let f := fun i => (x (U :: h) i - x h i) -
    (firstCredit x (U :: h) i - firstCredit x h i)
  have hf (i : ℕ) : 0 ≤ f i := sub_nonneg.mpr (credit_step hx h U i).2
  simp only [mass, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ W, f i := by
      apply sum_congr rfl
      intro i hi
      simp only [f, firstCredit, ite_eq_right (hh i hi), sub_self, sub_zero]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hw (fun i _ _ => hf i)

private theorem fresh_change (hx : Feasible x) (hu : U ⊆ V) :
    mass (firstCredit x) (U :: h) V - mass (firstCredit x) h V =
      mass (firstCredit x) (U :: h) (fresh h U) := by
  have stay (j : ℕ) (he : j ∉ fresh h U) :
      firstCredit x (U :: h) j = firstCredit x h j := by rw [firstCredit, ite_eq_right he]
  have z : mass (firstCredit x) h (fresh h U) = 0 :=
    sum_eq_zero fun _ hf => credit_unused hx (mem_filter.mp hf).2
  rw [mass_stay stay ((filter_subset _ _).trans hu), z, sub_zero]

private theorem fresh_cost (hu : U ⊆ V) (hi : i ∈ fresh h U) :
    mass (firstCredit (lottery V).load) (U :: h) (fresh h U) ≤
      firstCredit (lottery V).load (U :: h) i + 1 / 4 := by
  let F := fresh h U
  let a := firstCredit (lottery V).load (U :: h)
  have ha (j : ℕ) (hj : j ∈ F) : a j = max ((lottery V).load (U :: h) j - 1/4) 0 := by
    unfold a
    rw [firstCredit, ite_eq_left hj]
  have hsmall (hc : 2 ≤ F.card) (j : ℕ) (hj : j ∈ F) : a j ≤ 1/4 := by
    rw [ha j hj]
    exact max_le (by linarith only [fresh_half hu hj hc]) (by norm_num)
  change (∑ j ∈ F, a j) ≤ a i + 1/4
  by_cases hc : 3 ≤ F.card
  · have hp : F.Nonempty := ⟨_, hi⟩
    have h0 := nth_mem hp 0
    have he : (∑ j ∈ F, a j) = a (nthChoice F 0) := by
      apply sum_eq_single_of_mem _ h0
      intro j hj hn
      rw [ha j hj]
      exact max_eq_right (sub_nonpos.mpr (fresh_quarter hu hj hc hn))
    rw [he]
    have hn : 0 ≤ a i := (ha i hi).symm ▸ le_max_right _ _
    exact (hsmall (by omega) _ h0).trans (le_add_of_nonneg_left hn)
  · have hiF : i ∈ F := hi
    rw [← sum_erase_add _ a hiF, add_comm (a i)]
    apply add_le_add_left
    by_cases h2 : 2 ≤ F.card
    · have he := sum_le_sum (s := F.erase i) (fun j hj => hsmall h2 j (mem_erase.mp hj).2)
      rw [sum_const, card_erase_of_mem hiF, show F.card-1 = 1 by omega, one_nsmul] at he
      exact he
    · have he : F.erase i = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hiF]; omega)
      rw [he, sum_empty]
      norm_num

theorem lottery_ledger (d : ℕ) (V : Block) :
    Ledger 2 d V (lottery V).load (firstCredit (lottery V).load) (3/4) where
  init := fun _ => rfl
  value := (lottery V).feasible.start
  rise := fun h U _ i => sub_nonneg.mp (credit_step (lottery V).feasible h U i).1
  funded := by
    intro h U _
    have ha := after_credit (h := h) (U := U) (lottery V).feasible
      (empty_subset V) (by simp)
    simpa [mass, sub_nonneg] using ha
  edge := by
    intro h U hl i hi
    have hx := (lottery V).feasible
    by_cases hv : visits h i = 0
    · have hf : i ∈ fresh h U := mem_filter.mpr ⟨hi, hv⟩
      rw [fresh_change hx hl.now]
      linarith only [fresh_cost hl.now hf, lottery_fresh hl.now ⟨i,hf⟩]
    · have ho : i ∈ old h U := mem_filter.mpr ⟨hi, by omega⟩
      have hd (j : ℕ) (hj : j ∈ old h U) : j ∉ fresh h U := fun he =>
        (Nat.ne_of_gt (mem_filter.mp hj).2) (mem_filter.mp he).2
      have hb := hl.2 i
      rw [visits, ite_eq_left hi] at hb
      have ha := after_credit hx ((show old h U ⊆ U from filter_subset _ _).trans hl.now) hd
      have he : (lottery V).load h i - 1/4 ≤ firstCredit (lottery V).load (U :: h) i := by
        rw [firstCredit, ite_eq_right (hd i ho), credit_once hx (by omega)]
        exact le_max_left _ _
      linarith only [he, ha, lottery_old hl.now ho]

/-- A draw among three deterministic plans, with masses 1/2, 1/4, 1/4,
works simultaneously for every horizon and every arrival degree. -/
theorem lottery_guarantee (V : Block) (d n : ℕ) :
    Grant 2 d V n (lottery V).load (3/4) :=
  (lottery_ledger d V).guarantee n

end
end DegreeGap.Caps

namespace DegreeGap.Caps
open Finset
noncomputable section

variable {k d : ℕ} {V : Block} {h : History}

theorem lottery_single (V : Block) (d n : ℕ) :
    Grant 1 d V n (lottery V).load 1 := by
  have hx := (lottery V).feasible
  suffices L : Ledger 1 d V (lottery V).load (fun _ _ => 0) 1 from L.guarantee n
  refine ⟨fun _ => rfl, hx.start, fun _ _ _ _ => le_rfl, ?_, ?_⟩
  · intro h U _
    have he : mass (lottery V).load h V ≤ mass (lottery V).load (U :: h) V :=
      sum_le_sum fun i _ => hx.mono h U i
    simpa [mass, sub_nonneg] using he
  · intro h U hl i hi
    have he := hl.2 i
    rw [visits, ite_eq_left hi] at he
    have hf : (fresh h U).Nonempty := ⟨i, mem_filter.mpr ⟨hi, by omega⟩⟩
    simpa [mass] using lottery_fresh hl.now hf

theorem lottery_one (V : Block) (k n : ℕ) :
    Grant k 1 V n (lottery V).load 1 := by
  have hx := (lottery V).feasible
  suffices L : Ledger k 1 V (lottery V).load (lottery V).load 1 from L.guarantee n
  refine ⟨hx.start, hx.start, fun h U _ => hx.mono h U, fun _ _ _ => le_rfl, ?_⟩
  intro h U hl i hi
  have hs : U = {i} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
    (by rw [card_singleton]; exact (hl.1 U (List.mem_cons_self ..)).2) |>.symm
  subst U
  have h1 : 1 ≤ (lottery V).load ({i} :: h) i := by
    by_cases he : visits h i = 0
    · have hf : (fresh h {i}).Nonempty := ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
      have hb := lottery_fresh hl.now hf
      rw [gain_total hx h hl.now] at hb
      simpa [gain, mass, untouched hx he] using hb
    · have hp : 0 < visits h i := by omega
      have ho : i ∈ old h {i} := mem_filter.mpr ⟨hi, hp⟩
      have hold : old h {i} = {i} := by simp [old, hp]
      have hb := lottery_old hl.now ho
      rw [hold] at hb
      simpa [mass] using hb
  linarith only [h1]

theorem rand_nonempty (k d : ℕ) : (Rand k d).Nonempty := by
  refine ⟨0, fun V n => ⟨lottery V, ?_⟩⟩
  intro h W _ _ _
  rw [zero_mul]
  exact sum_nonneg (fun i _ => (lottery V).feasible.lo h i)

theorem at_most_one (hk : 1 ≤ k) (hd : 1 ≤ d) : 1 ∈ upperBounds (Frac k d) := by
  intro c hc
  let V : Block := {0}
  obtain ⟨x, hx, ha⟩ := hc V 1
  have hl : Both k d V [V] := by
    constructor
    · intro U hu
      have : U = V := by simpa using hu
      subst U
      exact ⟨Subset.refl _, by simpa [V] using hd⟩
    · intro i
      simp only [visits]
      split <;> omega
  have hm : Matching [V] V := .edge (i := 0) .nil (mem_singleton_self _) (by simp)
  simpa [V] using (ha [V] V rfl hl hm).trans (mass_le hx [V] V)

private theorem easy_case (hk : 1 ≤ k) (hd : 1 ≤ d) (he : k = 1 ∨ d = 1) :
    1 ∈ Rand k d := by
  intro V n
  refine ⟨lottery V, ?_⟩
  rcases he with he | he
  · subst k
    exact lottery_single V d n
  · subst d
    exact lottery_one V k n

theorem cap_fractional (hk : 1 ≤ k) (hd : 1 ≤ d) :
    IsGreatest (Frac k d) (benchmark (min k d)) := by
  by_cases he : k = 1 ∨ d = 1
  · rw [show min k d = 1 by omega, show benchmark 1 = 1 by norm_num [benchmark, ratio]]
    exact ⟨Rand.subset (easy_case hk hd he), at_most_one hk hd⟩
  · exact pair_fractional_optimum (by omega) (by omega)

theorem cap_integral (hk : 1 ≤ k) (hd : 1 ≤ d) (he : k ≤ 2 ∨ d = 1) :
    IsGreatest (Rand k d) (benchmark (min k d)) := by
  refine ⟨?_, fun _ hc => (cap_fractional hk hd).2 (Rand.subset hc)⟩
  by_cases ho : k = 1 ∨ d = 1
  · rw [show min k d = 1 by omega, show benchmark 1 = 1 by norm_num [benchmark, ratio]]
    exact easy_case hk hd ho
  have he' : k = 2 := by omega
  rw [show min k d = 2 by omega, show benchmark 2 = 3/4 by norm_num [benchmark, ratio], he']
  exact fun V n => ⟨lottery V, lottery_guarantee V d n⟩

theorem cap_integral_bound (hk : 3 ≤ k) (hd : 2 ≤ d) :
    sSup (Rand k d) ≤ benchmark (min k d) - gap (min k d) :=
  csSup_le (rand_nonempty k d) (fun _ hc => rand_upper hk hd hc)

/-- The optimal ratios for unweighted matching with independent maximum
degrees. The offline cap k is the number of appearances of any label. -/
theorem maximum_degrees (hk : 1 ≤ k) (hd : 1 ≤ d) :
    sSup (Frac k d) = benchmark (min k d) ∧
    (sSup (Rand k d) < sSup (Frac k d) ↔ 3 ≤ k ∧ 2 ≤ d) ∧
    (sSup (Rand k d) = sSup (Frac k d) ↔ k ≤ 2 ∨ d = 1) := by
  have hf := (cap_fractional hk hd).csSup_eq
  refine ⟨hf, ?_⟩
  rw [hf]
  by_cases he : k ≤ 2 ∨ d = 1
  · rw [(cap_integral hk hd he).csSup_eq]
    exact ⟨⟨fun h => (lt_irrefl _ h).elim, fun _ => by omega⟩, ⟨fun _ => he, fun _ => rfl⟩⟩
  · have hk' : 3 ≤ k := by omega
    have hd' : 2 ≤ d := by omega
    have hlt := (cap_integral_bound hk' hd').trans_lt
      (sub_lt_self _ (gap_pos (show 2 ≤ min k d by omega)))
    exact ⟨⟨fun _ => ⟨hk',hd'⟩, fun _ => hlt⟩,
      ⟨fun h => (hlt.ne h).elim, fun h => (he h).elim⟩⟩

end
end DegreeGap.Caps

namespace DegreeGap.Caps
open Finset
noncomputable section

variable {V : Block} {h : History} {d i : ℕ} {x : Load}

/-- Columns 1 and 2 behave identically on every prefix of arriving degree two. -/
theorem last_columns (hl : Legal 2 V h) : run V 1 h = run V 2 h := by
  induction h with
  | nil => rfl
  | cons U h ih =>
    obtain ⟨hu, hc⟩ := hl U (List.mem_cons_self ..)
    have hih := ih (fun A ha => hl A (List.mem_cons_of_mem U ha))
    rw [run, run, hih, inter_eq_left.mpr hu]
    have he : nthChoice (fresh h U) 1 = nthChoice (fresh h U) 2 := by
      by_cases hf : (fresh h U).Nonempty
      · have hs : (fresh h U).card ≤ U.card := card_le_card (filter_subset _ _)
        rw [nth_eq hf]
        omega
      · simp [not_nonempty_iff_eq_empty.mp hf, nthChoice]
    simp only [decideNext, he]

/-- With both caps two, a single initial fair coin is enough. -/
theorem pair_coin (V : Block) (n : ℕ) :
    Grant 2 2 V n (half (column V 0).policy (column V 1).policy).load (3/4) := by
  intro h W hn hl hm
  have he : (column V 1).policy.load h = (column V 2).policy.load h := by
    funext i
    simp only [Plan.load_eq, column, last_columns hl.1]
  have hmass : mass (lottery V).load h V =
      mass (half (column V 0).policy (column V 1).policy).load h V := by
    simp only [lottery, half_mass]
    simp only [mass, he]
    ring
  rw [← hmass]
  exact lottery_guarantee V 2 n h W hn hl hm

/-- Present all labels first. Matching every label except i to its own
later arrival leaves only the first decision available for i. -/
theorem first_probability (hd : 2 ≤ d) (hv : V.card ≤ d) (hi : i ∈ V)
    (hx : Feasible x) (ha : Grant 2 d V V.card x (3/4)) :
    1 - (V.card : ℝ) / 4 ≤ x [V] i := by
  obtain ⟨H, p, hn, _⟩ := Rows.retirement_play hd balance_feasible [V] (S := V.erase i)
    (t := 0) (b := (V.erase i).card) (by simp)
  have hlen : H.length = V.card := by
    have hl := p.length
    have he := card_erase_add_one hi
    simp only [List.length_cons, List.length_nil] at hl
    omega
  have hlegal : Both 2 d V H := by
    refine ⟨p.legal (erase_subset _ _) ?_, ?_⟩
    · intro A hA
      have he : A = V := by simpa using hA
      subst A
      exact ⟨Subset.refl _, hv⟩
    · intro j
      have h0 := hn j
      simp only [visits] at h0
      split at h0 <;> omega
  have hmatch : Matching H V := by
    have hi' : Matching [V] {i} := .edge .nil hi (by simp)
    have hm := p.matched hi' (by simp)
    simpa [union_comm, insert_erase hi] using hm
  have hsplit : mass x H (V.erase i) + x H i = mass x H V := sum_erase_add _ _ hi
  rw [p.outside hx i (notMem_erase _ _)] at hsplit
  have hcard : ((V.erase i).card : ℝ) + 1 = V.card := by exact_mod_cast card_erase_add_one hi
  linarith only [hsplit, hcard, mass_le hx H (V.erase i), ha H V hlen hlegal hmatch]

private theorem one_action (D : Plan V) : (D.used [V]).card ≤ 1 := by
  have he := (D.advance [] V).2.2
  simpa [D.init] using he

theorem fair_pair (hd : 2 ≤ d) (hv : V.card = 2) (hi : i ∈ V)
    (hx : Feasible x) (ha : Grant 2 d V V.card x (3/4)) :
    x [V] i = 1/2 := by
  have hp (j : ℕ) (hj : j ∈ V) : 1/2 ≤ x [V] j := by
    have he := first_probability hd (hv.le.trans hd) hj hx ha
    rw [hv] at he
    norm_num at he
    exact he
  have hb := hx.budget [] V
  rw [gain, mass_start hx, sub_zero] at hb
  have hr := sum_le_sum (s := V.erase i) (fun j hj => hp j (mem_erase.mp hj).2)
  rw [sum_const, card_erase_of_mem hi, hv, show (2:ℕ)-1 = 1 by decide, one_nsmul] at hr
  have he : (∑ j ∈ V.erase i, x [V] j) + x [V] i = mass x [V] V := sum_erase_add _ _ hi
  linarith only [he, hp i hi, hr, hb]

/-- Even a representation of just the first move by two deterministic
plans is impossible for the optimal guarantee on three labels. -/
theorem three_required (hd : 3 ≤ d) (hv : V.card = 3) (A B : Plan V) (w : ℝ)
    (hx : Feasible x) (ha : Grant 2 d V V.card x (3/4))
    (rep : ∀ i ∈ V, x [V] i = w * A.policy.load [V] i + (1-w) * B.policy.load [V] i) :
    False := by
  have hall : V ⊆ A.used [V] ∪ B.used [V] := by
    intro i hi
    by_contra he
    have h1 : i ∉ A.used [V] := fun hu => he (mem_union_left _ hu)
    have h2 : i ∉ B.used [V] := fun hu => he (mem_union_right _ hu)
    have hp := first_probability (by omega : 2 ≤ d) (hv.le.trans hd) hi hx ha
    rw [hv, rep _ hi, Plan.load_eq, Plan.load_eq, ite_eq_right h1, ite_eq_right h2] at hp
    norm_num at hp
  have he := (card_le_card hall).trans (card_union_le _ _)
  have h1 := one_action A
  have h2 := one_action B
  omega

end
end DegreeGap.Caps
