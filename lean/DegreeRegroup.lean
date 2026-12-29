import BoundedMatching
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! At online degree d ≥ 2 the optimal fractional and randomized integral
competitive ratios differ by at least 1/(119d). The hard input has a perfect
matching and offline degree at most 2d. The same ceiling holds with a fixed
additive allowance.

We charge d units for each unmatched label. A ticket gives a quadratic lower
bound on future loss as a function of the number of free labels in a row.
Before service, subtract one from the count even when the row has no free
label. The extrapolation is a lower bound in that case. -/

namespace DegreeGap.Flow
open Finset
noncomputable section

structure Ticket where
  offset : ℝ
  linear : ℝ
  curve : ℝ

def Ticket.cost (P : Ticket) (s : ℝ) : ℝ := P.offset + P.linear * s + P.curve * (s*(s+1))

def Ticket.ask (P : Ticket) (s : ℝ) : ℝ := P.offset + P.linear * (s-1) + P.curve * (s*(s-1))

def Ticket.good (P : Ticket) : Prop := 0 ≤ P.linear ∧ 0 ≤ P.curve

def damp (d : ℕ) : ℝ := 1 - 2 / (d : ℝ) - 2 / (d : ℝ)^2

def kick (d : ℕ) (b : ℝ) : ℝ :=
  4*b/d - 2 + 4/(d : ℝ) + 2/(d : ℝ)^2

def lower (d : ℕ) (b s : ℝ) : ℝ :=
  damp d * (s*(s+1)) + kick d b * s - 2*b^2/d

def PriceStep (d : ℕ) (P Q : Ticket) (b : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ d →
    Q.cost s ≤ s + ratio d * (P.offset + P.linear*(s-1) + P.curve * lower d b s)

inductive Prices (d : ℕ) : ℕ → Ticket → Prop where
  | zero : Prices d 0 ⟨0,0,0⟩
  | next {n P Q} {b : ℝ} : Prices d n P → Q.good → PriceStep d P Q b → Prices d (n+1) Q

variable {d n : ℕ} {P Q : Ticket}

theorem Prices.good (h : Prices d n P) : P.good := by
  cases h with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | next _ hg _ => exact hg

theorem Ticket.service (hp : P.good) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s ≤ t + 1) : P.ask s ≤ P.cost t := by
  have h₁ : s-1 ≤ t := by linarith
  have h₂ : s * (s-1) ≤ t*(t+1) := calc
    _ ≤ s*t := mul_le_mul_of_nonneg_left h₁ hs
    _ ≤ (t+1)*t := mul_le_mul_of_nonneg_right hst ht
    _ = _ := mul_comm _ _
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hp.1))
    (mul_le_mul_of_nonneg_left h₂ hp.2)

theorem damp_bounds (hd : 3 ≤ d) : 0 ≤ damp d ∧ damp d ≤ 1 := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  unfold damp
  constructor
  · field_simp
    nlinarith [(show 0 ≤ ((d : ℝ)-3)*(d+1) by
      exact mul_nonneg (by linarith) (by linarith))]
  · have : 0 ≤ 2/(d : ℝ)^2 := by positivity
    linarith [show (0:ℝ) ≤ 2/d by positivity]

def extend (d : ℕ) (P : Ticket) (b : ℝ) : Ticket :=
  ⟨ratio d*(P.offset-P.linear-P.curve*(2*b^2/d)),
    1+ratio d*(P.linear+P.curve*kick d b), ratio d*P.curve*damp d⟩

theorem extend_step (d : ℕ) (P : Ticket) (b : ℝ) : PriceStep d P (extend d P b) b := by
  intro s _ _
  unfold Ticket.cost extend lower
  exact le_of_eq (by ring)

theorem extend_at (hd : 3 ≤ d) (P : Ticket) (b : ℝ) :
    (extend d P b).cost b =
    b + ratio d * (P.cost (b-1)+P.curve*(2*b/d*(1-b/d))) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold extend Ticket.cost damp kick
  field_simp
  ring

end
end DegreeGap.Flow

namespace DegreeGap.Flow
open Finset
noncomputable section

variable {d : ℕ} [NeZero d]

def cnt (z : Fin d → Fin d → ℝ) (i : Fin d) : ℝ := ∑ j, z i j

def sent (z : Fin d → Fin d → ℝ) (k h l i : Fin d) : ℝ :=
  cnt z i - z i h + z k (i+l)

def prize (P : Ticket) (z : Fin d → Fin d → ℝ) (k h l : Fin d) : ℝ :=
  (d : ℝ) * (∑ i, cnt z i) +
    ∑ i ∈ univ.erase k, (P.ask (sent z k h l i) - (d : ℝ) * sent z k h l i)

private theorem shifted_row (z : Fin d → Fin d → ℝ) (k i : Fin d) :
    (∑ l, z k (i+l)) = cnt z k := by
  let e : Fin d ≃ Fin d :=
    ⟨fun l => i + l, fun j => -i + j, neg_add_cancel_left i, add_neg_cancel_left i⟩
  exact e.sum_comp (z k)

private theorem sent_sum (z : Fin d → Fin d → ℝ) (k i : Fin d) :
    (∑ h, ∑ l, sent z k h l i) =
      (d : ℝ)^2 * cnt z i + d * (cnt z k - cnt z i) := by
  simp only [sent, sum_add_distrib, sum_sub_distrib, shifted_row, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  unfold cnt
  ring

private theorem bit_expand (s u v : ℝ) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    (s-u+v) * (s-u+v-1) = s*(s-1) - 2*(s-1)*u + 2*(s-u)*v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> ring

private theorem sent_second (z : Fin d → Fin d → ℝ)
    (hz : ∀ i j, z i j = 0 ∨ z i j = 1) (k i : Fin d) :
    (∑ h, ∑ l, sent z k h l i * (sent z k h l i - 1)) =
      (d : ℝ) * ((d : ℝ)-2) * (cnt z i * (cnt z i-1)) +
        2 * ((d : ℝ)-1) * (cnt z k * cnt z i) := by
  have expand (h l : Fin d) :
      sent z k h l i * (sent z k h l i - 1) =
        cnt z i * (cnt z i-1) - 2*(cnt z i-1)*z i h + 2*(cnt z i-z i h)*z k (i+l) :=
    bit_expand (cnt z i) _ _ (hz i h) (hz k (i+l))
  simp only [expand, sum_add_distrib, sum_sub_distrib, shifted_row, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  unfold cnt
  ring

-- The diagonal term restores the missing products when the donor is excluded.
private def correction (D x y : ℝ) : ℝ := x*x + (D-1)*(y*x)

private theorem second_centered (d : ℕ) [NeZero d] (b s t : ℝ) :
    (d : ℝ) * ((d : ℝ)-2) * (s * (s-1)) + 2 * ((d : ℝ)-1) * (t*s) =
      (d : ℝ)^2 * lower d b s +
        2 * (((d : ℝ)-1)*b*(t-s) + correction d (s-b) (t-b)) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  unfold lower damp kick correction
  field_simp
  ring

private def quoteValue (d : ℕ) (P : Ticket) (b s : ℝ) : ℝ :=
  P.offset + P.linear*(s-1) + P.curve * lower d b s

private theorem pair_sum (P : Ticket) (b : ℝ) (z : Fin d → Fin d → ℝ)
    (hz : ∀ i j, z i j = 0 ∨ z i j = 1) (k i : Fin d) :
    (∑ h, ∑ l, (P.ask (sent z k h l i) - (d : ℝ) * sent z k h l i)) =
      (d : ℝ)^2 * (quoteValue d P b (cnt z i) - d * cnt z i) +
        (d * (P.linear-d) + 2 * P.curve * ((d : ℝ)-1) * b) * (cnt z k - cnt z i) +
        2 * P.curve * correction d (cnt z i-b) (cnt z k-b) := by
  simp only [Ticket.ask, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sent_sum, sent_second z hz]
  rw [second_centered d b]
  unfold quoteValue
  ring

omit [NeZero d] in
private theorem off_diagonal (f : Fin d → Fin d → ℝ) :
    (∑ k, ∑ i ∈ univ.erase k, f k i) =
      (∑ k, ∑ i, f k i) - ∑ k, f k k := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  exact eq_sub_of_add_eq (sum_erase_add univ (f k) (mem_univ k))

omit [NeZero d] in
private theorem combine_pairs (f s x : Fin d → ℝ) (c e : ℝ) :
    (∑ k, ∑ i ∈ univ.erase k,
      (f i + c * (s k - s i) + e * correction d (x i) (x k))) =
      ((d : ℝ)-1) * (∑ i, f i) + e * (((d : ℝ)-1) * (∑ i, x i)^2) := by
  rw [off_diagonal]
  simp only [correction, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

omit [NeZero d] in
private theorem collect_pairs (k : Fin d) (f : Fin d → Fin d → Fin d → ℝ) :
    (∑ h, ∑ l, ∑ i ∈ univ.erase k, f h l i) =
      ∑ i ∈ univ.erase k, ∑ h, ∑ l, f h l i := by
  calc
    _ = ∑ h, ∑ i ∈ univ.erase k, ∑ l, f h l i :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

private theorem prize_total (hd : 2 ≤ d) (P : Ticket) (b : ℝ)
    (z : Fin d → Fin d → ℝ) (hz : ∀ i j, z i j = 0 ∨ z i j = 1) :
    (∑ k, ∑ h, ∑ l, prize P z k h l) =
      (d : ℝ)^3 * (∑ i, (cnt z i + ratio d * quoteValue d P b (cnt z i))) +
        2 * P.curve * (((d : ℝ)-1) * (∑ i, (cnt z i-b))^2) := by
  have scale : (d : ℝ)^3 * ratio d = (d : ℝ)^2 * ((d : ℝ)-1) := by
    calc
      _ = (d : ℝ)^2 * (ratio d * (d : ℝ)) := by ring
      _ = _ := by rw [ratio_mul hd]
  simp only [prize, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, collect_pairs]
  simp only [pair_sum P b z hz]
  rw [combine_pairs (fun i => (d : ℝ)^2 * (quoteValue d P b (cnt z i) - d * cnt z i))
    (cnt z) (fun i => cnt z i-b)]
  rw [← add_assoc]
  congr 1
  simp only [sum_sub_distrib, ← mul_sum]
  rw [mul_add ((d : ℝ)^3), ← mul_assoc _ (ratio d), scale]
  ring

/-- Averaging over the donor, removed column and shift covers the current
score for every fixed matrix of free indicators. -/
theorem transfer_mean (hd : 2 ≤ d) {P Q : Ticket} {b : ℝ} (hp : P.good)
    (step : PriceStep d P Q b) (z : Fin d → Fin d → ℝ)
    (hz : ∀ i j, z i j = 0 ∨ z i j = 1) :
    (d : ℝ)^3 * (∑ i, Q.cost (cnt z i)) ≤ ∑ k, ∑ h, ∑ l, prize P z k h l := by
  rw [prize_total hd P b z hz]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg (by norm_num) hp.2)
    (mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg _)))
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  refine step (cnt z i) ?_ ?_
  · unfold cnt
    apply sum_nonneg
    intro j _
    rcases hz i j with h | h <;> norm_num [h]
  · calc
      cnt z i ≤ ∑ _j : Fin d, (1 : ℝ) := by
        unfold cnt
        refine sum_le_sum fun j _ => ?_
        rcases hz i j with h | h <;> norm_num [h]
      _ = (d : ℝ) := by simp

end
end DegreeGap.Flow

namespace DegreeGap.Flow
open Finset
noncomputable section

abbrev Family := Finset Block

def area (G : Family) : Block := G.biUnion id

structure Split (d : ℕ) (G : Family) : Prop where
  size : ∀ U ∈ G, U.card = d
  sep : ∀ U ∈ G, ∀ W ∈ G, U ≠ W → Disjoint U W

structure Routing (d : ℕ) (G J : Family) : Prop where
  valid : Split d J
  sub : area J ⊆ area G
  saved : ∀ U ∈ G, ∃ i ∈ U, i ∉ area J ∧ U.erase i ⊆ area J

def free (B U : Block) : ℝ := ((U \ B).card : ℝ)

def quota (f : ℝ → ℝ) (G : Family) (B : Block) := ∑ U ∈ G, f (free B U)

variable {G J K : Family} {d : ℕ} {U W : Block} {i : ℕ}

@[simp] theorem mem_area : i ∈ area G ↔ ∃ U ∈ G, i ∈ U := by simp [area]

theorem sub_area (h : U ∈ G) : U ⊆ area G :=
  fun _ hi => mem_area.mpr ⟨_, h, hi⟩

@[simp] theorem area_empty : area ∅ = ∅ := by ext; simp

theorem area_union (G J : Family) : area (G ∪ J) = area G ∪ area J := by
  ext
  simp [or_and_right, exists_or]

theorem area_insert (U : Block) (G : Family) : area (insert U G) = U ∪ area G := by
  ext
  simp [or_and_right, exists_or]

theorem Split.sub (h : Split d G) (hJ : J ⊆ G) : Split d J :=
  ⟨fun _ hu => h.size _ (hJ hu), fun _ hu _ hw => h.sep _ (hJ hu) _ (hJ hw)⟩

theorem Split.disjoint (h : Split d (G ∪ J)) (hd : Disjoint G J) :
    Disjoint (area G) (area J) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨U, hu, hu'⟩ := mem_area.mp hi
  obtain ⟨W, hw, hw'⟩ := mem_area.mp hj
  have hn : U ≠ W := by
    rintro rfl
    exact disjoint_left.mp hd hu hw
  exact disjoint_left.mp (h.sep U (mem_union_left _ hu) W (mem_union_right _ hw) hn) hu' hw'

theorem Split.area_card (h : Split d G) : (area G).card = G.card * d := by
  unfold area
  rw [card_biUnion (show (G : Set Block).PairwiseDisjoint id from
    fun U hu W hw hn => h.sep U hu W hw hn)]
  exact (sum_congr rfl fun U hu => h.size U hu).trans (by simp)

end
end DegreeGap.Flow

namespace DegreeGap.Flow
open Finset
noncomputable section

variable {G J K L : Family} {d : ℕ} {U W : Block}

theorem Split.merge (g : Split d G) (j : Split d J) (dis : Disjoint (area G) (area J)) :
    Split d (G ∪ J) := by
  constructor
  · intro U hu
    rcases mem_union.mp hu with h | h
    · exact g.size U h
    · exact j.size U h
  · intro U hu W hw ne
    rcases mem_union.mp hu with u | u <;> rcases mem_union.mp hw with w | w
    · exact g.sep _ u _ w ne
    · exact dis.mono (sub_area u) (sub_area w)
    · exact dis.symm.mono (sub_area u) (sub_area w)
    · exact j.sep _ u _ w ne

theorem Split.no_common (g : Split d G) (hd : 0 < d)
    (dis : Disjoint (area G) (area J)) : Disjoint G J := by
  refine disjoint_left.mpr ?_
  intro U hu hj
  obtain ⟨i, hi⟩ := card_pos.mp ((g.size U hu).symm ▸ hd : 0 < U.card)
  exact disjoint_left.mp dis (sub_area hu hi) (sub_area hj hi)

theorem Routing.merge (p : Routing d G K) (q : Routing d J L)
    (dis : Disjoint (area G) (area J)) : Routing d (G ∪ J) (K ∪ L) := by
  refine ⟨p.valid.merge q.valid (dis.mono p.sub q.sub), ?_, ?_⟩
  · rw [area_union, area_union]
    exact union_subset_union p.sub q.sub
  · intro U hu
    rw [area_union]
    rcases mem_union.mp hu with h | h
    · obtain ⟨i, hi, hn, hs⟩ := p.saved U h
      refine ⟨i, hi, ?_, fun _ hw => mem_union_left _ (hs hw)⟩
      exact fun hm => (mem_union.mp hm).elim hn
        (fun h' => disjoint_left.mp dis (sub_area h hi) (q.sub h'))
    · obtain ⟨i, hi, hn, hs⟩ := q.saved U h
      refine ⟨i, hi, ?_, fun _ hw => mem_union_right _ (hs hw)⟩
      exact fun hm => (mem_union.mp hm).elim
        (fun h' => disjoint_left.mp dis (p.sub h') (sub_area h hi)) hn

variable {ι : Type} {R : ι → Fin d → ℕ} {I : Finset ι}

def row (R : ι → Fin d → ℕ) (i : ι) : Block := univ.image (R i)

def rows (R : ι → Fin d → ℕ) (I : Finset ι) : Family := I.image (row R)

def Separate (R : ι → Fin d → ℕ) (I : Finset ι) : Prop :=
  ∀ i ∈ I, ∀ u ∈ I, ∀ j v, R i j = R u v → i = u ∧ j = v

theorem mem_row {i : ι} {x : ℕ} : x ∈ row R i ↔ ∃ j, R i j = x := by
  simp [row]

theorem cell {i : ι} (hi : i ∈ I) (j : Fin d) : R i j ∈ area (rows R I) :=
  sub_area (mem_image_of_mem (row R) hi) (mem_row.mpr ⟨j, rfl⟩)

theorem Separate.inj (h : Separate R I) {i : ι} (hi : i ∈ I) :
    Function.Injective (R i) := fun _ _ e => (h i hi i hi _ _ e).2

theorem Separate.injOn (h : Separate R I) (hd : 0 < d) : Set.InjOn (row R) I := by
  intro i hi u hu e
  let j : Fin d := ⟨0, hd⟩
  have hj : R i j ∈ row R u := e ▸ (mem_row.mpr ⟨j, rfl⟩ : R i j ∈ row R i)
  obtain ⟨v, hv⟩ := mem_row.mp hj
  exact (h i hi u hu j v hv.symm).1

theorem Separate.card (h : Separate R I) (hd : 0 < d) : (rows R I).card = I.card :=
  card_image_of_injOn (h.injOn hd)

theorem Separate.split (h : Separate R I) : Split d (rows R I) := by
  constructor
  · intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [row, card_image_of_injective _ (h.inj hi), card_univ, Fintype.card_fin]
  · intro U hu W hw hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨u,hj,rfl⟩ := mem_image.mp hw
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j, rfl⟩ := mem_row.mp hx
    obtain ⟨v,e⟩ := mem_row.mp hy
    exact hne (congrArg (row R) (h i hi u hj j v e.symm).1)

theorem initial_family {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ G : Family, Split d G ∧ G.card = m := by
  let e := Fintype.equivFin (Fin m × Fin d)
  let R : Fin m → Fin d → ℕ := fun i j => (e (i,j)).val
  have hs : Separate R univ := by
    intro i _ u _ j v he
    exact Prod.mk.inj (e.injective (Fin.ext he))
  exact ⟨_, hs.split, (hs.card (by omega)).trans (by simp)⟩

theorem index_rows (hg : Split d G) (hc : G.card = d) :
    ∃ R : Fin d → Fin d → ℕ, Separate R univ ∧ rows R univ = G := by
  let e : Fin d ≃ G := (equivFinOfCardEq hc).symm
  let f (i : Fin d) : Fin d ≃ (e i).val :=
    (equivFinOfCardEq (hg.size _ (e i).property)).symm
  let R : Fin d → Fin d → ℕ := fun i j => (f i j).val
  have hr (i) : row R i = (e i).val := by
    ext x
    rw [mem_row]
    constructor
    · rintro ⟨j, rfl⟩
      exact (f i j).property
    · intro hx
      obtain ⟨j, hj⟩ := (f i).surjective ⟨x, hx⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  refine ⟨R, ?_, ?_⟩
  · intro i _ u _ j v h
    have h' : i = u := by
      by_contra hn
      have neq : (e i).val ≠ (e u).val := fun he => hn (e.injective (Subtype.ext he))
      have hs := hg.sep _ (e i).property _ (e u).property neq
      have hi : R i j ∈ (e i).val := (f i j).property
      rw [h] at hi
      exact disjoint_left.mp hs hi (f u v).property
    subst u
    exact ⟨rfl, (f i).injective (Subtype.ext h)⟩
  · ext U
    constructor
    · intro hu
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      rw [hr]
      exact (e i).property
    · intro hu
      obtain ⟨i,hi⟩ := e.surjective ⟨U, hu⟩
      exact mem_image.mpr ⟨i, mem_univ _, (hr i).trans (congrArg Subtype.val hi)⟩

end
end DegreeGap.Flow

namespace DegreeGap.Flow
open Finset
noncomputable section

variable {d : ℕ} {V U S T : Block} {G : Family}

private theorem avg_move_le (A : RandomPolicy V) (h : History) (U : Block)
    (f g : Block → ℝ) (bound : ∀ B C, Allowed U B C → f B ≤ g C) :
    A.avg h f ≤ A.avg (U :: h) g := by
  calc
    _ = ∑ B ∈ V.powerset, ∑ C ∈ V.powerset, A.move h U B C * f B := by
      apply sum_congr rfl
      intro B hb
      rw [← sum_mul, A.row h U B hb]
    _ ≤ ∑ B ∈ V.powerset, ∑ C ∈ V.powerset, A.move h U B C * g C := by
      apply sum_le_sum
      intro B hb
      apply sum_le_sum
      intro C hc
      rcases (A.joint h U B C hb hc).eq_or_lt with he | hp
      · rw [← he, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (bound B C (A.valid h U B C hb hc hp)) hp.le
    _ = ∑ C ∈ V.powerset, ∑ B ∈ V.powerset, A.move h U B C * g C := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro C hc
      rw [← sum_mul, A.col h U C hc]

private def Outside (S : Block) (f : Block → ℝ) : Prop :=
  ∀ B C : Block, (∀ i : ℕ, i ∉ S → (i ∈ B ↔ i ∈ C)) → f B = f C

private theorem outside_sub {f : Block → ℝ} (hf : Outside T f) (hs : S ⊆ T) :
    Outside S f := by
  intro B C hBC
  exact hf B C fun i hi => hBC i fun e => hi (hs e)

private theorem outside_free (f : ℝ → ℝ) (hd : Disjoint U S) :
    Outside S (fun B => f (free B U)) := by
  intro B C hBC
  have he : U \ B = U \ C := by
    ext i
    by_cases hi : i ∈ U
    · simp only [mem_sdiff, hBC i (disjoint_left.mp hd hi)]
    · simp [hi]
  simp only [free, he]

private theorem avg_outside (A : RandomPolicy V) (h : History)
    (f : Block → ℝ) (hf : Outside U f) : A.avg h f = A.avg (U :: h) f := by
  have same : ∀ B C, Allowed U B C → f B = f C := by
    intro B C hm
    apply hf B C
    intro i hi
    refine ⟨fun hb => hm.1 hb, ?_⟩
    intro hc
    by_contra hb
    exact hi (hm.2.1 (mem_sdiff.mpr ⟨hc, hb⟩))
  refine le_antisymm (avg_move_le A h U f f fun B C hm => (same B C hm).le) ?_
  have hn := avg_move_le A h U (fun B => -f B) (fun C => -f C)
    (fun B C hm => (congrArg Neg.neg (same B C hm)).le)
  simpa only [RandomPolicy.avg, mul_neg, sum_neg_distrib, neg_le_neg_iff] using hn

private theorem avg_quota_insert (A : RandomPolicy V) (h : History)
    (f : ℝ → ℝ) (hu : U ∉ G) :
    A.avg h (quota f (insert U G)) =
      A.avg h (fun B => f (free B U)) + A.avg h (quota f G) := by
  simp only [RandomPolicy.avg, quota, sum_insert hu, mul_add, sum_add_distrib]

def Ticket.ready (P : Ticket) (d : ℕ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s ≤ d → t ≤ d → s ≤ t+1 → P.ask s ≤ P.cost t

theorem Ticket.ready_of_good {P : Ticket} (hp : P.good) (d : ℕ) : P.ready d :=
  fun s t hs ht _ _ he => Ticket.service hp s t hs ht he

private theorem serve_one (A : RandomPolicy V) (h : History) (U : Block) (hu : U.card = d)
    (P : Ticket) (hp : P.ready d) :
    A.avg h (fun B => P.ask (free B U)) ≤ A.avg (U :: h) (fun C => P.cost (free C U)) := by
  apply avg_move_le
  intro B C hm
  have hsub : U \ B ⊆ (U \ C) ∪ (C \ B) := by
    intro i hi
    obtain ⟨hu, hb⟩ := mem_sdiff.mp hi
    by_cases hc : i ∈ C
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hc, hb⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu, hc⟩)
  have hcard := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left hm.2.2 (U \ C).card))
  unfold free
  apply hp
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · exact_mod_cast (card_le_card (show U \ B ⊆ U from sdiff_subset)).trans_eq hu
  · exact_mod_cast (card_le_card (show U \ C ⊆ U from sdiff_subset)).trans_eq hu
  · exact_mod_cast hcard

private theorem erase_served (R : Block) (hd : Disjoint U (area G))
    {i : ℕ} (hi : i ∈ U) (hir : i ∉ R) (hs : U.erase i ⊆ R) :
    (area (insert U G) ∪ R).erase i = area G ∪ R := by
  rw [area_insert, Finset.union_assoc]
  ext j
  simp only [mem_erase, mem_union]
  constructor
  · rintro ⟨hne, hj | hj⟩
    · exact Or.inr (hs (mem_erase.mpr ⟨hne, hj⟩))
    · exact hj
  · intro hj
    refine ⟨?_, Or.inr hj⟩
    rintro rfl
    exact hj.elim (disjoint_left.mp hd hi) hir

/-- Number of arrivals with i among their neighbors. -/
def visits (i : ℕ) : History → ℕ
  | [] => 0
  | U :: h => visits i h + if i ∈ U then 1 else 0

private theorem visit_union {U S : Block} (hu : Disjoint U S) (i : ℕ) (h : History) :
    visits i (U :: h) + (if i ∈ S then 1 else 0) =
      visits i h + if i ∈ U ∪ S then 1 else 0 := by
  by_cases hi : i ∈ U
  · simp [visits, hi, disjoint_left.mp hu hi]
  · simp [visits, hi]

theorem finish_bounded (hd : 2 ≤ d) (h : History) (S : Block) :
    ∃ H, Play d h S H ∧
      ∀ i, visits i H = visits i h + if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on generalizing h with
  | empty => exact ⟨h, .done _, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨H, hp, hv⟩ := ih ({i} :: h)
    refine ⟨H, .step (U := {i}) (i := i) (by simp; omega) (by simp) (by simp) ?_, ?_⟩
    · simpa [hi] using hp
    · intro x
      rw [hv x, visit_union (by simp [hi])]
      simp

private theorem serve_family (A : RandomPolicy V) (h : History) (hg : Split d G)
    (P : Ticket) (hp : P.ready d) :
    ∃ h' : History, A.avg h (quota P.ask G) ≤ A.avg h' (quota P.cost G) ∧
      (∀ i, visits i h' = visits i h + if i ∈ area G then 1 else 0) ∧
      (∀ f : Block → ℝ, Outside (area G) f → A.avg h f = A.avg h' f) ∧
      ∀ R : Block, (∀ U ∈ G, ∃ i ∈ U, i ∉ R ∧ U.erase i ⊆ R) →
        ∀ H : History, Play d h' R H → Play d h (area G ∪ R) H := by
  induction G using Finset.induction_on generalizing h with
  | empty =>
    refine ⟨h, ?_, by simp, fun _ _ => rfl, ?_⟩
    · simp [RandomPolicy.avg, quota]
    · intro R _ H p
      simpa using p
  | @insert U G hu ih =>
    have hu' : U ∈ insert U G := mem_insert_self _ _
    have hsub : G ⊆ insert U G := subset_insert _ _
    have hd : Disjoint U (area G) := by
      refine disjoint_left.mpr ?_
      intro i hi hj
      obtain ⟨W, hw, hiw⟩ := mem_area.mp hj
      have hne : U ≠ W := by
        rintro rfl
        exact hu hw
      exact disjoint_left.mp (hg.sep U hu' W (hsub hw) hne) hi hiw
    obtain ⟨h', hscore, hv, hstay, hplay⟩ := ih (U :: h) (hg.sub hsub)
    refine ⟨h', ?_, ?_, ?_, ?_⟩
    · have htail : Outside U (quota P.ask G) := by
        intro B C hBC
        apply sum_congr rfl
        intro W hw
        exact outside_free P.ask (hd.symm.mono_left (sub_area hw)) B C hBC
      rw [avg_quota_insert A h P.ask hu, avg_quota_insert A h' P.cost hu,
        avg_outside A h _ htail, ← hstay _ (outside_free P.cost hd)]
      exact add_le_add (serve_one A h U (hg.size U hu') P hp) hscore
    · intro i
      rw [hv, area_insert, visit_union hd]
    · intro f hf
      rw [area_insert] at hf
      exact (avg_outside A h f (outside_sub hf subset_union_left)).trans
        (hstay f (outside_sub hf subset_union_right))
    · intro R saved H p
      obtain ⟨i, hi, hir, hs⟩ := saved U hu'
      refine Play.step (hg.size U hu').le hi
        (fun _ hj => mem_union_left _ (sub_area hu' hj)) ?_
      rw [erase_served R hd hi hir hs]
      exact hplay R (fun W hw => saved W (hsub hw)) H p

theorem serve {d : ℕ} {V : Block} {G : Family} (A : RandomPolicy V) (h : History)
    (hg : Split d G) (P : Ticket) (hp : P.ready d) :
    ∃ h' : History, A.avg h (quota P.ask G) ≤ A.avg h' (quota P.cost G) ∧
      (∀ i, visits i h' ≤ visits i h + 1) ∧
      ∀ (J : Family), Routing d G J → ∀ H : History, Play d h' (area J) H →
        Play d h (area G) H := by
  obtain ⟨h', hscore, hv, _, hplay⟩ := serve_family A h hg P hp
  refine ⟨h', hscore, ?_, ?_⟩
  · intro i
    rw [hv]
    split <;> omega
  intro J hj H p
  have hp' := hplay (area J) hj.saved H p
  rwa [Finset.union_eq_left.mpr hj.sub] at hp'

end
end DegreeGap.Flow

/-! Select one donor row. A common column retires from every other
row, and the donor fills these places according to a cyclic shift. -/

namespace DegreeGap.Flow
open Finset
noncomputable section
variable {d : ℕ} {R : Fin d → Fin d → ℕ}

def moved (R : Fin d → Fin d → ℕ) (k h l i j : Fin d) : ℕ :=
  if j = h then R k (i+l) else R i j

def output (R : Fin d → Fin d → ℕ) (k h l : Fin d) : Family :=
  rows (moved R k h l) (univ.erase k)

theorem moved_separate (hr : Separate R univ) (k h l : Fin d) :
    Separate (moved R k h l) (univ.erase k) := by
  intro i hi u hu j v e
  have hi' := (mem_erase.mp hi).1
  have hu' := (mem_erase.mp hu).1
  by_cases hj : j = h <;> by_cases hv : v = h <;> simp only [moved, hj, hv, ite_true, ite_false] at e
  · exact ⟨add_right_cancel (hr _ (mem_univ _) _ (mem_univ _) _ _ e).2, hj.trans hv.symm⟩
  · exact (hu' (hr _ (mem_univ _) _ (mem_univ _) _ _ e).1.symm).elim
  · exact (hi' (hr _ (mem_univ _) _ (mem_univ _) _ _ e).1).elim
  · exact hr _ (mem_univ _) _ (mem_univ _) _ _ e

theorem output_mem (R : Fin d → Fin d → ℕ) (k h l : Fin d) (x : ℕ) :
    x ∈ area (output R k h l) ↔ ∃ i, i ≠ k ∧ ∃ j, moved R k h l i j = x := by
  constructor
  · intro hx
    obtain ⟨U, hu, hx⟩ := mem_area.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact ⟨i, (mem_erase.mp hi).1, mem_row.mp hx⟩
  · rintro ⟨i, hi, j, rfl⟩
    exact cell (mem_erase.mpr ⟨hi, mem_univ _⟩) _

private theorem output_sub (R : Fin d → Fin d → ℕ) (k h l : Fin d) :
    area (output R k h l) ⊆ area (rows R univ) := by
  intro x hx
  obtain ⟨i, _, j, rfl⟩ := (output_mem _ _ _ _ _).mp hx
  unfold moved
  split <;> exact cell (mem_univ _) _

private theorem donor_out (hr : Separate R univ) (k h l : Fin d) :
    R k (k+l) ∉ area (output R k h l) := by
  intro hx
  obtain ⟨i, hi, j, e⟩ := (output_mem _ _ _ _ _).mp hx
  unfold moved at e
  split at e
  · exact hi (add_right_cancel (hr _ (mem_univ _) _ (mem_univ _) _ _ e).2)
  · exact hi (hr _ (mem_univ _) _ (mem_univ _) _ _ e).1

private theorem other_out (hr : Separate R univ) (k h l i : Fin d) (hi : i ≠ k) :
    R i h ∉ area (output R k h l) := by
  intro hx
  obtain ⟨u, _, j, e⟩ := (output_mem _ _ _ _ _).mp hx
  unfold moved at e
  split at e
  · exact hi (hr _ (mem_univ _) _ (mem_univ _) _ _ e).1.symm
  · rename_i hj
    exact hj (hr _ (mem_univ _) _ (mem_univ _) _ _ e).2

variable [NeZero d]

theorem output_routing (hr : Separate R univ) (k h l : Fin d) :
    Routing d (rows R univ) (output R k h l) := by
  refine ⟨(moved_separate hr k h l).split, output_sub R k h l, ?_⟩
  intro U hu
  obtain ⟨i, _, rfl⟩ := mem_image.mp hu
  by_cases hi : i = k
  · subst i
    refine ⟨R k (k+l), mem_row.mpr ⟨_,rfl⟩, donor_out hr k h l, ?_⟩
    intro x hx
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    obtain ⟨j,rfl⟩ := mem_row.mp hx'
    have hn : j-l ≠ k := by
      intro e
      exact hne (congrArg (R k) (show j = k+l by rw [← e, sub_add_cancel]))
    exact (output_mem _ _ _ _ _).mpr ⟨j-l, hn, h, by simp [moved]⟩
  · refine ⟨R i h, mem_row.mpr ⟨_,rfl⟩, other_out hr k h l i hi, ?_⟩
    intro x hx
    obtain ⟨hne,hx'⟩ := mem_erase.mp hx
    obtain ⟨j,rfl⟩ := mem_row.mp hx'
    have hn : j ≠ h := fun e => hne (congrArg (R i) e)
    exact (output_mem _ _ _ _ _).mpr ⟨i, hi, j, by simp [moved, hn]⟩

theorem output_card (hr : Separate R univ) (k h l : Fin d) :
    (output R k h l).card = d-1 := by
  rw [output, (moved_separate hr k h l).card (NeZero.pos _)]
  simp

end
end DegreeGap.Flow

namespace DegreeGap.Flow
open Finset
noncomputable section

variable {G J K L : Family} {d m : ℕ} {B V U W : Block}

private def bit (B : Block) (i : ℕ) : ℝ := if i ∈ B then 0 else 1

private theorem free_sum (B U : Block) : free B U = ∑ i ∈ U, bit B i := by
  have hf : U.filter (· ∉ B) = U \ B := by ext; simp
  have e (i) : bit B i = if i ∉ B then (1 : ℝ) else 0 := by simp [bit]
  simp only [e, ← sum_filter, hf, free, sum_const, nsmul_eq_mul, mul_one]

private theorem free_area (g : Split d G) (B : Block) :
    free B (area G) = ∑ U ∈ G, free B U := by
  simp only [free_sum]
  exact sum_biUnion (show (G : Set Block).PairwiseDisjoint id from
    fun U hu W hw hn => g.sep U hu W hw hn)

private theorem free_row {R : Fin d → Fin d → ℕ} {I : Finset (Fin d)}
    (hs : Separate R I) {i : Fin d} (hi : i ∈ I) (B : Block) :
    free B (row R i) = ∑ j, bit B (R i j) := by
  rw [free_sum, row, sum_image (hs.inj hi).injOn]

private def payoff (d : ℕ) (P : Ticket) (G J : Family) (B : Block) : ℝ :=
  (d : ℝ) * (free B (area G) - free B (area J)) + quota P.ask J B

section Matrix
variable {R : Fin d → Fin d → ℕ}

private def bits (R : Fin d → Fin d → ℕ) (B : Block) (i j : Fin d) : ℝ := bit B (R i j)

private theorem count_row (hr : Separate R univ) (B : Block) (i : Fin d) :
    free B (row R i) = cnt (bits R B) i := free_row hr (mem_univ i) B

private theorem count_moved (hr : Separate R univ) (B : Block) (k h l i : Fin d)
    (hi : i ∈ univ.erase k) :
    free B (row (moved R k h l) i) = sent (bits R B) k h l i := by
  rw [free_row (moved_separate hr k h l) hi B, sent, cnt]
  rw [← sum_erase_add univ (fun j => bit B (moved R k h l i j)) (mem_univ h),
      ← sum_erase_add univ (bits R B i) (mem_univ h), add_sub_cancel_right]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
  · intro j hj
    simp [bits, moved, (mem_erase.mp hj).1]
  · simp [bits, moved]

variable [NeZero d]

private theorem prize_payoff (hr : Separate R univ) (P : Ticket) (B : Block)
    (k h l : Fin d) :
    prize P (bits R B) k h l = payoff d P (rows R univ) (output R k h l) B := by
  have hm := moved_separate hr k h l
  unfold prize payoff quota output
  rw [free_area hr.split, free_area hm.split]
  unfold rows
  rw [sum_image (hr.injOn (NeZero.pos _)), sum_image (hm.injOn (NeZero.pos _)),
    sum_image (hm.injOn (NeZero.pos _))]
  have e (f : ℝ → ℝ) :
      (∑ i ∈ univ.erase k, f (free B (row (moved R k h l) i))) =
      ∑ i ∈ univ.erase k, f (sent (bits R B) k h l i) :=
    sum_congr rfl fun i hi => congrArg f (count_moved hr B k h l i hi)
  rw [e P.ask, show (∑ i ∈ univ.erase k, free B (row (moved R k h l) i)) =
    _ from e id]
  simp only [id_eq, count_row hr, sum_sub_distrib, ← mul_sum]
  ring

private theorem block_score (hd : 2 ≤ d) (hr : Separate R univ)
    {P Q : Ticket} {b : ℝ} (hp : P.good) (step : PriceStep d P Q b) (B : Block) :
    (d : ℝ)^3 * quota Q.cost (rows R univ) B ≤
      ∑ k, ∑ h, ∑ l, payoff d P (rows R univ) (output R k h l) B := by
  have hb (i j) : bits R B i j = 0 ∨ bits R B i j = 1 := by
    unfold bits bit
    split <;> simp
  have h := transfer_mean hd hp step (bits R B) hb
  rw [quota, rows, sum_image (hr.injOn (NeZero.pos _))]
  simp only [count_row hr]
  simpa only [prize_payoff hr, rows] using h

private theorem choose_matrix (hd : 2 ≤ d) (A : RandomPolicy V) (past : History)
    (hr : Separate R univ) {P Q : Ticket} {b : ℝ} (hp : P.good)
    (step : PriceStep d P Q b) :
    ∃ k h l, A.avg past (quota Q.cost (rows R univ)) ≤
      A.avg past (payoff d P (rows R univ) (output R k h l)) := by
  let F := fun k h l => payoff d P (rows R univ) (output R k h l)
  let q := quota Q.cost (rows R univ)
  have commute (f : Fin d → Block → ℝ) :
      (∑ i, A.avg past (f i)) = A.avg past (fun B => ∑ i, f i B) := by
    unfold RandomPolicy.avg
    simp only [mul_sum]
    exact sum_comm
  have ge : (d : ℝ)^3 * A.avg past q ≤ ∑ k, ∑ h, ∑ l, A.avg past (F k h l) := by
    simp_rw [commute]
    unfold RandomPolicy.avg
    rw [mul_sum]
    refine sum_le_sum fun B hB => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (block_score hd hr hp step B) (A.nonneg past B hB)
  by_contra! hbad
  have lt : (∑ k, ∑ h, ∑ l, A.avg past (F k h l)) <
      ∑ _k : Fin d, ∑ _h : Fin d, ∑ _l : Fin d, A.avg past q :=
    sum_lt_sum_of_nonempty univ_nonempty fun k _ =>
      sum_lt_sum_of_nonempty univ_nonempty fun h _ =>
        sum_lt_sum_of_nonempty univ_nonempty fun l _ => hbad k h l
  have ee : (∑ _k : Fin d, ∑ _h : Fin d, ∑ _l : Fin d, A.avg past q) =
      (d : ℝ)^3 * A.avg past q := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact (lt_irrefl _) (ge.trans_lt (lt.trans_eq ee))

end Matrix

private theorem free_join (dis : Disjoint U W) (B : Block) :
    free B (U ∪ W) = free B U + free B W := by
  simp only [free_sum, sum_union dis]

private theorem average_join (A : RandomPolicy V) (h : History) (f g : Block → ℝ) :
    A.avg h (fun B => f B + g B) = A.avg h f + A.avg h g := by
  simp only [RandomPolicy.avg, mul_add, sum_add_distrib]

private theorem add_quota (A : RandomPolicy V) (h : History)
    (f : ℝ → ℝ) (dis : Disjoint G J) :
    A.avg h (quota f (G ∪ J)) = A.avg h (quota f G) + A.avg h (quota f J) := by
  simp only [RandomPolicy.avg, quota, sum_union dis, mul_add, sum_add_distrib]

private theorem add_payoff (A : RandomPolicy V) (h : History)
    (P : Ticket) (d : ℕ) (dis : Disjoint (area G) (area J))
    (dis' : Disjoint (area K) (area L)) (dg : Disjoint K L) :
    A.avg h (payoff d P (G ∪ J) (K ∪ L)) =
      A.avg h (payoff d P G K) + A.avg h (payoff d P J L) := by
  rw [← average_join]
  congr 1
  funext B
  unfold payoff quota
  rw [area_union, area_union, free_join dis, free_join dis', sum_union dg]
  ring

private theorem blocks {P Q : Ticket} {b : ℝ}
    (hd : 2 ≤ d) (A : RandomPolicy V) (h : History) (hg : Split d G)
    (hc : G.card = d*m) (hp : P.good) (step : PriceStep d P Q b) :
    ∃ J : Family, Routing d G J ∧ J.card = (d-1)*m ∧
      A.avg h (quota Q.cost G) ≤ A.avg h (payoff d P G J) := by
  have : NeZero d := ⟨by omega⟩
  induction m generalizing G with
  | zero =>
    have he : G = ∅ := card_eq_zero.mp (by simpa using hc)
    subst G
    exact ⟨∅, ⟨hg, Subset.refl _, by simp⟩, by simp, by simp [quota, payoff, RandomPolicy.avg]⟩
  | succ m ih =>
    rw [Nat.mul_succ] at hc
    obtain ⟨I, hi, hi'⟩ := exists_subset_card_eq (show d ≤ G.card by omega)
    let H := G \ I
    have hu : I ∪ H = G := union_sdiff_of_subset hi
    have di : Disjoint I H := disjoint_sdiff
    have hg' : Split d (I ∪ H) := hu.symm ▸ hg
    have sep := hg'.disjoint di
    have hc' : H.card = d*m := by
      rw [show H = G \ I by rfl, card_sdiff_of_subset hi, hi', hc, Nat.add_sub_cancel]
    obtain ⟨J, hj, hj', hJ⟩ := ih (hg.sub sdiff_subset) hc'
    obtain ⟨R, hr, hiR⟩ := index_rows (hg.sub hi) hi'
    obtain ⟨k, u, l, hs⟩ := choose_matrix hd A h hr hp step
    let K := output R k u l
    have hk : Routing d I K := hiR ▸ output_routing hr k u l
    have hcK : K.card = d-1 := output_card hr k u l
    have d' := sep.mono hk.sub hj.sub
    have d'' := hk.valid.no_common (by omega) d'
    rw [hiR] at hs
    rw [← hu]
    refine ⟨K ∪ J, hk.merge hj sep, ?_, ?_⟩
    · rw [card_union_of_disjoint d'', hcK, hj', Nat.mul_succ, Nat.add_comm]
    · rw [add_quota A h _ di, add_payoff A h P d sep d' d'']
      exact add_le_add hs hJ

/-- Select a routing after averaging over the law at a fixed prefix. The same
routing is used for every realization of the random policy. -/
theorem regroup {d m : ℕ} {G : Family} {V : Block} {P Q : Ticket} {b : ℝ}
    (hd : 2 ≤ d) (A : RandomPolicy V) (h : History) (hg : Split d G)
    (hc : G.card = d*m) (hp : P.good) (step : PriceStep d P Q b) :
    ∃ J : Family, Routing d G J ∧ J.card = (d-1)*m ∧
      A.avg h (quota Q.cost G) ≤
        (d : ℝ)*(A.avg h (fun B => free B (area G)) - A.avg h (fun B => free B (area J))) +
          A.avg h (quota P.ask J) := by
  obtain ⟨J, hj, hj', hs⟩ := blocks hd A h hg hc hp step
  refine ⟨J, hj, hj', hs.trans (le_of_eq ?_)⟩
  unfold RandomPolicy.avg payoff
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  ring

end
end DegreeGap.Flow

namespace DegreeGap.Flow
noncomputable section

def slack (d : ℕ) : ℝ := 1 - (5 - 3 / (d : ℝ)) / ((d : ℝ) + 1)

-- Six times the first four terms of the binomial expansion.
private def cubic (x r : ℝ) : ℝ :=
  6 + x * r * (6 + (x - 1) * r * (3 + (x - 2) * r))

private theorem cubic_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    cubic n r ≤ 6 * (1 + r) ^ n := by
  induction n with
  | zero => simp [cubic]
  | succ n ih =>
    have hc : 0 ≤ (n : ℝ) * (n - 1) * (n - 2) := by
      by_cases hn : 2 ≤ n
      · have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
        exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
      · have h : n = 0 ∨ n = 1 := by omega
        rcases h with rfl | rfl <;> norm_num
    rw [Nat.cast_succ, pow_succ, ← mul_assoc]
    calc
      cubic ((n : ℝ) + 1) r = cubic n r * (1 + r) -
          (n : ℝ) * (n - 1) * (n - 2) * r ^ 4 := by unfold cubic; ring
      _ ≤ cubic n r * (1 + r) := sub_le_self _ (mul_nonneg hc (pow_nonneg hr 4))
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)

private theorem ratio_decay {d : ℕ} (hd : 3 ≤ d) : ratio d ^ d ≤ 3 / 8 := by
  have h₂ : 2 ≤ d := by omega
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  let r : ℝ := 1 / ((d : ℝ) - 1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_iff₀ hd1).2 (by linarith)
  have h₁ : ((d : ℝ) - 1) * r = 1 := by
    unfold r
    rw [one_div, mul_inv_cancel₀ hd1.ne']
  have h₀ : (d : ℝ) * r = 1 + r := by linarith only [h₁]
  have hm : ((d : ℝ) - 2) * r = 1 - r := by linarith only [h₁]
  have hc : 16 ≤ 6 * (1 + r) ^ d := by
    refine le_trans ?_ (cubic_le d hr)
    unfold cubic
    rw [h₀, h₁, hm]
    linarith only [mul_nonneg hr (show 0 ≤ 9 - r by linarith)]
  have he : (1 + r) * ratio d = 1 := by
    apply mul_right_cancel₀ hd0.ne'
    rw [mul_assoc, ratio_mul h₂]
    linarith only [h₁]
  have hp := mul_le_mul_of_nonneg_right hc (pow_nonneg (ratio_pos h₂).le d)
  rw [mul_assoc, ← mul_pow, he, one_pow, mul_one] at hp
  linarith only [hp]

theorem slack_bounds {d : ℕ} (hd : 3 ≤ d) :
    0 ≤ slack d ∧ slack d ≤ 1 ∧ slack d ^ d ≤ (3/8 : ℝ)^5 := by
  have h₂ : 2 ≤ d := by omega
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hr := (ratio_pos h₂).le
  have he : slack d = ratio d * (((d : ℝ) - 3) / (d + 1)) := by
    unfold slack ratio
    field_simp
    ring
  have hs : 0 ≤ slack d := by
    rw [he]
    exact mul_nonneg hr (div_nonneg (sub_nonneg.mpr h) (by positivity))
  have hb : slack d ≤ ratio d ^ 5 := by
    rw [he, pow_succ, mul_comm (ratio d ^ 4)]
    apply mul_le_mul_of_nonneg_left _ hr
    unfold ratio
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : 0 ≤ 2 * (d : ℝ)^3 + (d : ℝ) * (2 * (d : ℝ) - 3) + 1 :=
      add_nonneg (add_nonneg (by positivity) (mul_nonneg hd0.le (by linarith))) (by norm_num)
    linarith only [hp]
  refine ⟨hs, hb.trans (pow_le_one₀ hr (ratio_bounds h₂).2.le), ?_⟩
  calc
    slack d ^ d ≤ (ratio d ^ 5) ^ d := pow_le_pow_left₀ hs hb d
    _ = (ratio d ^ d) ^ 5 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hr d) (ratio_decay hd) 5

end
end DegreeGap.Flow

namespace DegreeGap.Flow
open Finset
noncomputable section
variable {d n : ℕ} {P : Ticket}

/-- The quadratic coefficient accumulated in the last n group layers. -/
def tailWeight (d n : ℕ) : ℝ :=
  (1 - slack d ^ n) / (5 - 3 / (d:ℝ))

def endPrice (d n : ℕ) : Ticket := ⟨0,0,tailWeight d n⟩

private theorem divisor (hd : 3 ≤ d) : 4 ≤ (5:ℝ)-3/d := by
  have hx : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hu : 3/(d:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

theorem weight_bounds (hd : 3 ≤ d) (n : ℕ) :
    0 ≤ tailWeight d n ∧ tailWeight d n ≤ 1/4 := by
  obtain ⟨hl, hr, _⟩ := slack_bounds hd
  have ht := divisor hd
  have hq : 0 < (5:ℝ)-3/d := by linarith
  unfold tailWeight
  refine ⟨div_nonneg (sub_nonneg.mpr (pow_le_one₀ hl hr)) hq.le, ?_⟩
  rw [div_le_iff₀ hq]
  linarith only [ht, pow_nonneg hl n]

theorem weight_lower (hd : 3 ≤ d) : 118/(119*5:ℝ) ≤ tailWeight d d := by
  have ht := divisor hd
  rw [tailWeight, le_div_iff₀ (by linarith)]
  linarith only [(slack_bounds hd).2.2, show (0:ℝ) ≤ 3/d by positivity]

private theorem weight_next (hd : 3 ≤ d) (n : ℕ) :
    tailWeight d (n+1) =
      tailWeight d n + (1-(5-3/(d:ℝ))*tailWeight d n)/((d:ℝ)+1) := by
  have ht : 0 < (5:ℝ)-3/d := by linarith only [divisor hd]
  let z := slack d ^ n
  rw [tailWeight, pow_succ, tailWeight]
  change (1-z*slack d)/(5-3/(d:ℝ)) =
    (1-z)/(5-3/(d:ℝ)) + (1-(5-3/(d:ℝ))*((1-z)/(5-3/(d:ℝ))))/((d:ℝ)+1)
  rw [mul_div_cancel₀ _ ht.ne', sub_sub_cancel]
  rw [slack]
  generalize 5 - 3/(d:ℝ) = v at ht ⊢
  field_simp
  ring

private theorem end_step (hd : 3 ≤ d) (n : ℕ) :
    PriceStep d (endPrice d n) (endPrice d (n+1)) 0 := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h₂ : 2 ≤ d := by omega
  let c := tailWeight d n
  let u := (1 - (5-3/(d:ℝ))*c)/((d:ℝ)+1)
  have pc : 0 ≤ c := (weight_bounds hd _).1
  have pu : 0 ≤ u := by
    have ht : 0 < (5:ℝ)-3/d := by linarith only [divisor hd]
    unfold u c tailWeight
    rw [mul_div_cancel₀ _ ht.ne', sub_sub_cancel]
    exact div_nonneg (pow_nonneg (slack_bounds hd).1 n) (by positivity)
  have ha := (ratio_pos h₂).le
  have hr := (mul_le_of_le_one_right ha (damp_bounds hd).2).trans (ratio_bounds h₂).2.le
  have hp : 0 ≤ c*(1-ratio d * damp d)+u :=
    add_nonneg (mul_nonneg pc (sub_nonneg.mpr hr)) pu
  have he : (1-ratio d * damp d)*((d:ℝ)+1)-ratio d*kick d 0 = 5-3/(d:ℝ) := by
    unfold damp ratio kick
    field_simp
    ring
  intro s hs hb
  have key : (c*(1-ratio d * damp d)+u)*(s+1) - ratio d*c*kick d 0 ≤ 1 := by
    calc
      _ ≤ (c*(1-ratio d * damp d)+u)*((d:ℝ)+1) - ratio d*c*kick d 0 :=
        sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) hp) le_rfl
      _ = c*(5-3/(d:ℝ)) + u*((d:ℝ)+1) := by rw [← he]; ring
      _ = 1 := by
        unfold u
        rw [div_mul_cancel₀ _ (by positivity)]
        ring
  unfold Ticket.cost endPrice lower
  simp only [zero_add, zero_mul, add_zero, show (0:ℝ)^2 = 0 by norm_num,
    mul_zero, zero_div, sub_zero, weight_next hd n]
  change (c+u)*(s*(s+1)) ≤ s + ratio d * (c*(damp d*(s*(s+1)) + kick d 0*s))
  linarith only [mul_le_mul_of_nonneg_right key hs]

theorem terminal_prices (hd : 3 ≤ d) (n : ℕ) : Prices d n (endPrice d n) := by
  induction n with
  | zero => simpa [endPrice, tailWeight] using (Prices.zero (d:=d))
  | succ n ih =>
    exact Prices.next ih ⟨le_rfl, (weight_bounds hd _).1⟩ (end_step hd n)

theorem extend_nonneg (hd : 3 ≤ d) (hp : P.good) (hc : P.curve ≤ 1/4)
    {b : ℝ} (hb : 0 ≤ b) : (extend d P b).good := by
  have h₂ : 2 ≤ d := by omega
  have h := ratio_pos h₂
  have hk : -(2:ℝ) ≤ kick d b := by
    unfold kick
    linarith [show (0:ℝ) ≤ 4*b/d by positivity,
      show (0:ℝ) ≤ 4/d by positivity,show (0:ℝ) ≤ 2/(d:ℝ)^2 by positivity]
  refine ⟨?_, mul_nonneg (mul_nonneg h.le hp.2) (damp_bounds hd).1⟩
  change 0 ≤ 1+ratio d*(P.linear+P.curve*kick d b)
  have g : -(1:ℝ)/2 ≤ P.linear+P.curve*kick d b := by
    linarith only [hp.1,hc,mul_le_mul_of_nonneg_left hk hp.2]
  linarith only [mul_le_mul_of_nonneg_left g h.le,(ratio_bounds h₂).2]

end
end DegreeGap.Flow

/-! Two geometric factors can be bounded by a common rational constant.
We use a polynomial upper barrier for a power, without a limiting argument. -/

namespace DegreeGap.Flow
open Finset
noncomputable section

private def barrier (x r : ℝ) : ℝ :=
  1 + x*r + x*(x-1)*r^2/2 + x*(x-1)*(x-2)*r^3/6 +
    x*(x-1)*(x-2)*(x-3)*r^4/18

private theorem barrier_step (k : ℕ) (r : ℝ) (h : ((k : ℝ)-3)*r ≤ 1) :
    barrier k r * (1+r) ≤ barrier ((k:ℝ)+1) r := by
  have iden : barrier ((k:ℝ)+1) r - barrier k r * (1+r) =
      (k : ℝ)*(k-1)*(k-2) * r^4/18 * (1-((k:ℝ)-3)*r) := by
    unfold barrier
    ring
  have hp : 0 ≤ (k:ℝ)*(k-1)*(k-2) := by
    by_cases hk : 2 ≤ k
    · have he : (2:ℝ) ≤ k := by exact_mod_cast hk
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> norm_num
  rw [← sub_nonneg, iden]
  exact mul_nonneg (div_nonneg (mul_nonneg hp (by positivity)) (by norm_num))
    (sub_nonneg.mpr h)

private theorem barrier_upper (x : ℝ) (hx : 3 ≤ x) :
    barrier x (2/(2*x-1)) ≤ 11/4 := by
  have hp : 0 < 2*x-1 := by linarith
  have he : 11/4 - barrier x (2/(2*x-1)) =
      (16*x^3*(x-3) + 8*x*(4*x-9) + 63) / (36*(2*x-1)^4) := by
    let t := 2*x-1
    have ht : 0 < t := hp
    change 11/4 - barrier x (2/t) =
       (16*x^3*(x-3) + 8*x*(4*x-9) + 63) / (36*t^4)
    have ex : x = (t+1)/2 := by unfold t; ring
    generalize t = z at ht ex ⊢
    rw [ex]
    unfold barrier
    field_simp
    ring
  have hx' : 0 < x := by linarith
  have ht : 0 ≤ 16*x^3*(x-3) := mul_nonneg (by positivity) (by linarith)
  have hu : 0 ≤ 8*x*(4*x-9) := mul_nonneg (by positivity) (by linarith)
  rw [← sub_nonneg, he]
  exact div_nonneg (by linarith only [ht, hu]) (by positivity)

private def halfRatio (n : ℕ) : ℝ := (2*(n:ℝ)-1)/(2*(n:ℝ)+1)

private theorem half_power {n : ℕ} (hn : 3 ≤ n) :
    (4:ℝ)/11 ≤ halfRatio n ^ n := by
  have hx : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 2*(n:ℝ)-1 := by linarith
  let r : ℝ := 2/(2*(n:ℝ)-1)
  have hr : 0 < r := by unfold r; positivity
  have hu (k : ℕ) (hk : k ≤ n) : (1+r)^k ≤ barrier k r := by
    induction k with
    | zero => simp [barrier]
    | succ k ih =>
      have he : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
      have h : ((k:ℝ)-3)*r ≤ 1 := by
        unfold r
        rw [← mul_div_assoc, div_le_iff₀ hp]
        linarith
      rw [pow_succ, Nat.cast_succ]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans
        (barrier_step k r h)
  have ha := (hu n le_rfl).trans (barrier_upper n hx)
  have he : halfRatio n * (1+r) = 1 := by
    unfold halfRatio r
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (show 0 < (1+r)^n by positivity)
  rw [← mul_pow, he, one_pow]
  linarith only [ha]

private def target (d : ℕ) : ℝ := 30*(d:ℝ)^2 / (118*((d:ℝ)^2-1))

variable {d : ℕ}

private theorem target_squared (hd : 3 ≤ d) :
    target d ^ 2 ≤ 4*(ratio d ^ (d-1))^2 * damp d ^ (d-2) := by
  by_cases h : 6 ≤ d
  swap
  · rcases (show d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl | rfl | rfl <;> norm_num [target, ratio, damp]
  have hx : (6:ℝ) ≤ d := by exact_mod_cast h
  have hp : (0:ℝ) < d := by linarith
  have hsq : (36:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  have hc : 0 < (d:ℝ)^2-1 := by linarith
  have ht : target d ≤ 32/121 := by
    rw [target, div_le_iff₀ (by positivity)]
    linarith
  have hp' : 0 < 2*(d:ℝ)-1 := by linarith
  have hp'' : 0 < 2*(d:ℝ)-3 := by linarith
  have ha : 4/11 ≤ ratio d ^ (d-1) := by
    have he : halfRatio (d-1) ≤ ratio d := by
      rw [halfRatio, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ratio,
        div_le_div_iff₀ (by linarith) hp]
      nlinarith
    have hn : 0 ≤ halfRatio (d-1) := by
      rw [halfRatio, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      exact div_nonneg (by linarith) (by linarith)
    exact (half_power (by omega : 3 ≤ d-1)).trans (pow_le_pow_left₀ hn he _)
  have hb : (4/11:ℝ)^2 ≤ damp d ^ (d-2) := by
    have e : halfRatio (d-2)^2 ≤ damp d := by
      rw [halfRatio, Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat, damp]
      have he : 0 < 2*((d:ℝ)-2)+1 := by linarith
      field_simp
      nlinarith
    have hpw := half_power (by omega : 3 ≤ d-2)
    calc
      _ ≤ (halfRatio (d-2)^(d-2))^2 := pow_le_pow_left₀ (by norm_num) hpw _
      _ = (halfRatio (d-2)^2)^(d-2) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) e _
  have hx' : 0 ≤ target d := by unfold target; positivity
  calc
    _ ≤ ((32:ℝ)/121)^2 := pow_le_pow_left₀ hx' ht _
    _ = 4*((4:ℝ)/11)^2 * ((4:ℝ)/11)^2 := by norm_num
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ha _) (by norm_num))
      hb (by norm_num) (by positivity)

theorem paired_power (hd : 3 ≤ d) {i j : ℕ} (he : i+j = d-2) :
    30*(d:ℝ)^2 / (118*((d:ℝ)^2-1)) ≤
      ratio d ^ (d-1) * (damp d ^ i + damp d ^ j) := by
  have hp := ratio_pos (d := d) (by omega)
  have hn := (damp_bounds hd).1
  have e : damp d ^ (d-2) = damp d ^ i * damp d ^ j := by rw [← he, pow_add]
  have hx := target_squared hd
  rw [e] at hx
  have ht : 0 ≤ ratio d ^ (d-1) * (damp d ^ i + damp d ^ j) := by positivity
  change target d ≤ _
  nlinarith only [ht, hx, sq_nonneg (ratio d ^ (d-1) * (damp d ^ i - damp d ^ j))]

end
end DegreeGap.Flow

namespace DegreeGap.Flow
open Finset
noncomputable section
variable {d : ℕ}

private def basePrice (D b y : ℝ) : ℝ := D * (b + 1 - D) + D^2 * y

private theorem base_zero (hd : 2 ≤ d) : basePrice d 0 (ratio d) = 0 := by
  unfold basePrice
  rw [pow_two, mul_assoc (d : ℝ) (d : ℝ), mul_comm (d : ℝ) (ratio d), ratio_mul hd]
  ring

private theorem base_succ (hd : 2 ≤ d) (b y : ℝ) :
    basePrice d (b + 1) (y * ratio d) = b + 1 + ratio d * basePrice d b y := by
  unfold basePrice
  rw [mul_add (ratio d), ← add_assoc (b + 1), ← mul_assoc (ratio d) (d : ℝ), ratio_mul hd]
  ring

private def weight (d i : ℕ) : ℝ := 2*((i:ℝ)+1)/d * (1-((i:ℝ)+1)/d)

private def bonus (d b : ℕ) : ℝ := ∑ i ∈ range b, damp d ^ i * weight d i

private theorem weight_sum (hd : 3 ≤ d) :
    (∑ i ∈ range (d-1), weight d i) = ((d:ℝ)^2-1)/(3*(d:ℝ)) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let f : ℝ → ℝ := fun x =>
    x*(x+1)/d - x*(x+1)*(2*x+1)/(3*(d:ℝ)^2)
  have h (n : ℕ) : ∑ i ∈ range n, weight d i = f n := by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      unfold weight f
      field_simp
      ring
  rw [h, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  unfold f
  field_simp
  ring

private theorem weight_flip (hd : 3 ≤ d) {i : ℕ} (hi : i < d-1) :
    weight d (d-1-1-i) = weight d i := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : ((d-1-1-i : ℕ):ℝ) + 1 = (d:ℝ)-((i:ℝ)+1) := by
    have eq : (d-1-1-i : ℕ) + 1 + (i+1) = d := by omega
    rw [eq_sub_iff_add_eq]
    exact_mod_cast eq
  rw [weight, weight, he]
  field_simp
  ring

private theorem bonus_bound (hd : 3 ≤ d) :
    (d:ℝ)/118 ≤ ratio d^(d-1)/5 * bonus d (d-1) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)^2-1 := by nlinarith
  let t : ℝ := 30*(d:ℝ)^2/(118*((d:ℝ)^2-1))
  have le : t*(∑ i ∈ range (d-1), weight d i) ≤
      ratio d^(d-1) * (bonus d (d-1) + bonus d (d-1)) := by
    have he : (∑ i ∈ range (d-1), damp d^(d-1-1-i)*weight d i) = bonus d (d-1) := by
      unfold bonus
      rw [← sum_range_reflect (fun i => damp d ^ i * weight d i) (d-1)]
      exact sum_congr rfl (fun i hi => by rw [weight_flip hd (mem_range.mp hi)])
    conv_rhs => rhs; rhs; rw [← he]
    rw [bonus, ← sum_add_distrib, mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hx : (i:ℝ) + 1 ≤ d := by exact_mod_cast (show i+1 ≤ d by omega)
    have hn : 0 ≤ weight d i := by
      unfold weight
      exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hx)))
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (paired_power hd (by omega)) hn
  have he : t*(∑ i ∈ range (d-1), weight d i) = 10*(d:ℝ)/118 := by
    rw [weight_sum hd]
    unfold t
    field_simp [hq.ne']
    norm_num
  rw [he] at le
  linarith only [le]

private theorem build_price (hd : 3 ≤ d) (b : ℕ) :
    ∃ P : Ticket, Prices d (d + b) P ∧
      P.curve = (ratio d * damp d) ^ b * tailWeight d d ∧
      P.cost b = basePrice d b (ratio d ^ (b+1)) + ratio d ^ b * tailWeight d d * bonus d b := by
  have h₂ : 2 ≤ d := by omega
  have hD : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  induction b with
  | zero =>
    refine ⟨endPrice d d, terminal_prices hd d, ?_, ?_⟩
    · simp [endPrice]
    · simp [bonus, Ticket.cost, endPrice, base_zero h₂]
  | succ b ih =>
    obtain ⟨P, hp, hc, hx⟩ := ih
    have hr := (ratio_pos h₂).le
    have ha := (mul_le_of_le_one_right hr (damp_bounds hd).2).trans (ratio_bounds h₂).2.le
    have hc₁ : P.curve ≤ 1/4 := by
      rw [hc]
      have hlt := pow_le_one₀ (mul_nonneg hr (damp_bounds hd).1) ha (n:=b)
      exact (mul_le_of_le_one_left (weight_bounds hd d).1 hlt).trans (weight_bounds hd d).2
    refine ⟨extend d P ((b:ℝ)+1), Prices.next hp
      (extend_nonneg hd hp.good hc₁ (by positivity)) (extend_step _ _ _), ?_, ?_⟩
    · change ratio d * P.curve * damp d = _
      rw [hc, pow_succ]
      ring
    · have he : bonus d (b+1) = bonus d b + damp d ^ b * weight d b := sum_range_succ _ _
      rw [Nat.cast_succ, extend_at hd, add_sub_cancel_right, hx, hc, pow_succ (ratio d) (b+1),
        base_succ h₂, he, mul_pow, pow_succ (ratio d) b]
      unfold weight
      ring

/-- The first d-1 layers and the last d layers together accumulate a linear
bonus over the fractional loss in each initial row, in units of the score. -/
theorem strong_price (hd : 3 ≤ d) :
    ∃ P : Ticket, Prices d (d + (d-1)) P ∧
      (d:ℝ)^2 * (ratio d ^ d + 1/(119*(d:ℝ))) ≤ P.cost ((d:ℝ)-1) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨P, hP, _, hx⟩ := build_price hd (d-1)
  have h₁ : 1 ≤ d := by omega
  rw [Nat.cast_sub h₁, Nat.cast_one, Nat.sub_add_cancel h₁] at hx
  refine ⟨P, hP, ?_⟩
  rw [hx]
  have he : (d:ℝ)^2 * (ratio d ^ d + 1/(119*(d:ℝ))) =
      basePrice d ((d:ℝ)-1) (ratio d^d) + (d:ℝ)/119 := by
    unfold basePrice
    field_simp
    ring
  rw [he]
  refine add_le_add le_rfl ?_
  have hx' := bonus_bound hd
  have hn : 0 ≤ ratio d^(d-1)/5 * bonus d (d-1) :=
    (show 0 ≤ (d:ℝ)/118 by positivity).trans hx'
  have gain := mul_le_mul hx' (weight_lower hd) (by norm_num) hn
  linarith only [gain]

end
end DegreeGap.Flow

namespace DegreeGap.Flow
open Finset

variable {d n : ℕ} {V : Block} {G : Family} {P : Ticket}

private theorem mean_free (A : RandomPolicy V) (h : History) (U : Block) :
    A.avg h (fun B => free B U) = (U.card : ℝ) - mass A.load h U := by
  rw [eq_sub_iff_add_eq, A.mass_eq]
  unfold RandomPolicy.avg
  rw [← sum_add_distrib]
  calc
    _ = ∑ B ∈ V.powerset, A.state h B * (U.card : ℝ) := by
      apply sum_congr rfl
      intro B _
      have hc : free B U + ((U ∩ B).card : ℝ) = U.card := by
        have hd : Disjoint (U \ B) (U ∩ B) :=
          disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
        have hu : (U \ B) ∪ (U ∩ B) = U := by
          ext i
          by_cases hi : i ∈ B <;> simp [hi]
        unfold free
        rw [← Nat.cast_add, ← card_union_of_disjoint hd, hu]
      rw [← mul_add, hc]
    _ = _ := by rw [← sum_mul, A.total, one_mul]

/-- A complete continuation leaves at least the initial quota divided by d
labels unmatched in expectation. -/
theorem play (hd : 2 ≤ d) (A : RandomPolicy V) (prices : Prices d n P)
    (hg : Split d G) (hc : d ^ n ∣ G.card) (h : History) :
    ∃ H : History, Play d h (area G) H ∧
      (∀ i, visits i H ≤ visits i h + (n+1)) ∧
      A.avg h (quota P.ask G) ≤ (d : ℝ) * ((area G).card - mass A.load H (area G)) := by
  induction prices generalizing G h with
  | zero =>
    obtain ⟨H, hp, hv⟩ := finish_bounded hd h (area G)
    refine ⟨H, hp, ?_, ?_⟩
    · intro i
      rw [hv]
      split <;> omega
    simpa [RandomPolicy.avg, quota, Ticket.ask] using
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr (mass_le A.feasible H (area G)))
  | @next n _ Q _ prev hQ step ih =>
    obtain ⟨k, hk⟩ := hc
    rw [pow_succ', mul_assoc] at hk
    obtain ⟨h', hs, hv, cont⟩ := serve A h hg Q (Ticket.ready_of_good hQ d)
    obtain ⟨J, route, hj, hr⟩ := regroup hd A h' hg hk prev.good step
    have hj' : d ^ n ∣ J.card := ⟨(d - 1) * k, hj.trans (mul_left_comm _ _ _)⟩
    obtain ⟨H, hp, ht, hb⟩ := ih (G := J) (h := h') route.valid hj'
    refine ⟨H, cont J route H hp, ?_, hs.trans (hr.trans ?_)⟩
    · intro i
      have v := hv i
      have t := ht i
      omega
    -- Only the labels routed into J can change load after h'.
    have stay := mass_stay (hp.outside A.feasible) route.sub
    rw [mean_free, mean_free]
    linarith only [hb, congrArg (fun x : ℝ => (d : ℝ) * x) stay]

private theorem initial_quota (A : RandomPolicy V) (hg : Split d G) (P : Ticket) :
    A.avg [] (quota P.ask G) = (G.card : ℝ) * P.cost ((d : ℝ) - 1) := by
  unfold RandomPolicy.avg
  have he : (∅ : Block) ∈ V.powerset := by simp
  rw [sum_eq_single_of_mem _ he]
  · rw [A.initial _ he, ite_eq_left rfl, one_mul]
    unfold quota
    calc
      _ = ∑ _U ∈ G, P.cost ((d : ℝ) - 1) := by
        apply sum_congr rfl
        intro U hu
        have hf : free ∅ U = (d : ℝ) := by simp [free, hg.size U hu]
        rw [hf, Ticket.ask, Ticket.cost]
        ring
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  · intro B hb hne
    rw [A.initial B hb, ite_eq_right hne, zero_mul]

noncomputable section

private def second : Ticket := ⟨0,0,1/3⟩

private theorem second_price : Prices 2 1 second := by
  refine Prices.next (b:=0) .zero ⟨le_rfl, by norm_num [second]⟩ ?_
  intro s hs ht
  norm_num [Ticket.cost,second] at ht ⊢
  nlinarith

private theorem first_ready : (extend 2 second 1).ready 2 := by
  intro s t _ _ hs ht h
  norm_num [Ticket.ask, Ticket.cost, extend, second, ratio, damp, kick] at hs ht ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 17 - (s+t) by linarith)]

private theorem first_bound :
    (2:ℝ)^2 * (ratio 2 ^ 2 + 1/(119*2)) ≤ (extend 2 second 1).cost ((2:ℝ)-1) := by
  norm_num [extend, second, Ticket.cost, ratio, damp, kick]

def steps (d : ℕ) := d + (d-1)

private theorem opening (hd : 2 ≤ d) (A : RandomPolicy V) (hg : Split d G)
    (hc : d ^ steps d ∣ G.card) :
    ∃ P : Ticket, (d:ℝ)^2 * (ratio d ^ d + 1/(119*(d:ℝ))) ≤ P.cost ((d:ℝ)-1) ∧
      ∃ H : History, Play d [] (area G) H ∧ (∀ i, visits i H ≤ 2*d) ∧
        A.avg [] (quota P.ask G) ≤ (d:ℝ) * ((area G).card - mass A.load H (area G)) := by
  by_cases h₂ : d = 2
  · subst d
    obtain ⟨k, hk⟩ := hc
    have hc' : G.card = 2*(4*k) := by
      rw [hk, show (2:ℕ)^steps 2 = 2*4 by decide, Nat.mul_assoc]
    refine ⟨extend 2 second 1, by simpa using first_bound, ?_⟩
    obtain ⟨h', hs, hv, cont⟩ := serve A [] hg _ first_ready
    obtain ⟨J, r, hj, hr⟩ := regroup hd A h' hg hc' second_price.good (extend_step 2 second 1)
    have hdv : 2 ^ 1 ∣ J.card := by rw [hj]; exact ⟨2*k, by omega⟩
    obtain ⟨H, hp, ht, hb⟩ := play hd A second_price r.valid hdv h'
    refine ⟨H, cont J r H hp, ?_, hs.trans (hr.trans ?_)⟩
    · intro i
      have v := hv i
      rw [visits] at v
      have t := ht i
      omega
    have stay := mass_stay (hp.outside A.feasible) r.sub
    rw [mean_free, mean_free]
    linarith only [hb, congrArg (fun x : ℝ => ((2:ℕ):ℝ) * x) stay]
  obtain ⟨P, prices, hprice⟩ := strong_price (d:=d) (by omega)
  obtain ⟨H, p, ht, hb⟩ := play hd A prices hg hc []
  refine ⟨P, hprice, H, p, ?_, hb⟩
  intro i
  have v := ht i
  rw [visits] at v
  omega

/-- Arbitrarily large inputs, without any independence between groups. -/
theorem obstruction_multiple (hd : 2 ≤ d) (k : ℕ) :
    ∃ V : Block, V.card = d ^ (2*d) * k ∧
      ∀ A : RandomPolicy V, ∃ H : History,
        H.length = V.card ∧ Legal d V H ∧ Matching H V ∧
        (∀ i, visits i H ≤ 2*d) ∧
        mass A.load H V ≤ (benchmark d - 1 / (119 * (d : ℝ))) * V.card := by
  obtain ⟨G, hg, hc⟩ := initial_family hd (d ^ (steps d) * k)
  refine ⟨area G, by
    rw [hg.area_card, hc, Nat.mul_right_comm, ← pow_succ, steps, show d+(d-1)+1 = 2*d by omega], ?_⟩
  intro A
  obtain ⟨P, hprice, H, hp, hv, hb⟩ := opening hd A hg ⟨k, hc⟩
  refine ⟨H, by simpa using hp.length, hp.legal (Subset.refl _) (by simp [Legal]),
    by simpa using hp.matched .nil (by simp), hv, ?_⟩
  rw [initial_quota A hg P] at hb
  have hle := (mul_le_mul_of_nonneg_left hprice (Nat.cast_nonneg (α := ℝ) G.card)).trans hb
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply le_of_mul_le_mul_left _ dp
  rw [hg.area_card, Nat.cast_mul] at hle ⊢
  unfold benchmark
  linarith only [hle]

/-- A single finite offline set and horizon suffice for all randomized policies. -/
theorem obstruction (hd : 2 ≤ d) :
    ∃ V : Block, V.card = d ^ (2*d) ∧
      ∀ A : RandomPolicy V, ∃ H : History,
        H.length = V.card ∧ Legal d V H ∧ Matching H V ∧
        (∀ i, visits i H ≤ 2*d) ∧
        mass A.load H V ≤ (benchmark d - 1 / (119 * (d : ℝ))) * V.card := by
  simpa only [Nat.mul_one] using obstruction_multiple hd 1

/-- Even with the two degree bounds and a perfect matching promised in advance,
a fixed additive allowance cannot raise the competitive ratio past this ceiling. -/
theorem additive_bound (hd : 2 ≤ d) {r C : ℝ}
    (grant : ∀ V : Block, ∃ A : RandomPolicy V, ∀ H : History,
      H.length = V.card → Legal d V H → Matching H V → (∀ i, visits i H ≤ 2*d) →
      r * V.card - C ≤ mass A.load H V) :
    r ≤ benchmark d - 1 / (119 * (d : ℝ)) := by
  by_contra! hp
  have dpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have pt := mul_pos (sub_pos.mpr hp) (pow_pos dpos (2*d))
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ((r - (benchmark d - 1 / (119 * (d:ℝ)))) * (d:ℝ)^(2*d)))
  rw [div_lt_iff₀ pt] at hk
  obtain ⟨V, hv, bad⟩ := obstruction_multiple hd k
  obtain ⟨A, ha⟩ := grant V
  obtain ⟨H, hl, legal, hm, visits_bound, hb⟩ := bad A
  have hle := (ha H hl legal hm visits_bound).trans hb
  rw [hv, Nat.cast_mul, Nat.cast_pow] at hle
  linarith only [hk, hle]

private theorem zero_guarantee (d : ℕ) : (Integral d).Nonempty := by
  refine ⟨0, ?_⟩
  intro V _
  let A : RandomPolicy V := {
    state := fun _ B => if B = ∅ then 1 else 0
    move := fun _ _ B C => if B = ∅ ∧ C = ∅ then 1 else 0
    initial := by intros; rfl
    nonneg := by intros; split <;> norm_num
    total := by intro h; simp
    joint := by intros; split <;> norm_num
    row := by
      intro h U B _
      by_cases he : B = ∅ <;> simp [he]
    col := by
      intro h U C _
      by_cases he : C = ∅ <;> simp [he]
    valid := by
      intro h U B C _ _ hm
      split at hm
      · rename_i he
        simp [Allowed, he.1, he.2]
      · simp at hm
  }
  refine ⟨A, ?_⟩
  intro h W _ _ _
  rw [zero_mul]
  exact sum_nonneg (fun i _ => A.feasible.lo h i)

/-- Compare both suprema, allowing the horizon to be known. -/
theorem degree_rate (d : ℕ) (hd : 2 ≤ d) :
    1 / (119 * (d : ℝ)) ≤ sSup (Fractional d) - sSup (Integral d) := by
  rw [(fractional_optimum hd).csSup_eq, le_sub_comm]
  obtain ⟨V, hv, bad⟩ := obstruction hd
  apply csSup_le (zero_guarantee d)
  intro c hc
  obtain ⟨A, ha⟩ := hc V V.card
  obtain ⟨H, hl, legal, hm, _, hb⟩ := bad A
  have pos : (0 : ℝ) < V.card := by
    have dp : 0 < d := by omega
    rw [hv]
    positivity
  exact le_of_mul_le_mul_right ((ha H V hl legal hm).trans hb) pos

end
end DegreeGap.Flow

/-! A layer can leave some rows idle. We interpolate the two tickets
before service, using the policy law to decide which rows to activate. -/

namespace DegreeGap.Flow.Small
open Finset
noncomputable section

def prob : ℝ := 1023/1024
def err : ℝ := 1/1024

private theorem prob_ok : 0 ≤ prob ∧ prob ≤ 1 := by norm_num [prob]
private theorem err_ok : 0 ≤ err ∧ err ≤ prob := by norm_num [err,prob]

def mix (P Q : Ticket) (t : ℝ) : Ticket :=
  ⟨(1-t)*P.offset+t*Q.offset, (1-t)*P.linear+t*Q.linear, (1-t)*P.curve+t*Q.curve⟩

theorem mix_cost (P Q : Ticket) (t s : ℝ) :
    (mix P Q t).cost s = (1-t)*P.cost s + t*Q.cost s := by
  unfold Ticket.cost mix
  ring

theorem mix_ask (P Q : Ticket) (t s : ℝ) :
    (mix P Q t).ask s = P.ask s + t*(Q.ask s-P.ask s) := by
  unfold Ticket.ask mix
  ring

theorem mix_good {P Q : Ticket} (hp : P.good) (hq : Q.good) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ prob) :
    (mix P Q t).good := by
  have ht' := sub_nonneg.mpr (hu.trans prob_ok.2)
  exact ⟨add_nonneg (mul_nonneg ht' hp.1) (mul_nonneg ht hq.1),
    add_nonneg (mul_nonneg ht' hp.2) (mul_nonneg ht hq.2)⟩

inductive Rounds (d : ℕ) : ℕ → Ticket → Prop where
  | zero : Rounds d 0 ⟨0,0,0⟩
  | skip {n : ℕ} {P Q : Ticket} {b t : ℝ} :
      Rounds d n P → Q.good → PriceStep d P Q b → 0 ≤ t → t ≤ prob →
      Rounds d (n+1) (mix P Q t)

variable {d n : ℕ} {P : Ticket}

theorem Rounds.good (h : Rounds d n P) : P.good := by
  induction h with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | skip _ hq _ ht hu ih => exact mix_good ih hq ht hu

private def reserve (d n : ℕ) : Ticket := ⟨0,0,(n:ℝ)/(7*d)⟩

private theorem last_step (hd : 3 ≤ d) (hn : n < d) (h : Rounds d n (reserve d n)) :
    Rounds d (n+1) (reserve d (n+1)) := by
  let c : ℝ := (n:ℝ)/(7*d)
  let u : ℝ := 1024/(1023*7*(d:ℝ))
  let Q : Ticket := ⟨0,0,c+u⟩
  have h₂ : 2 ≤ d := by omega
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have pc : 0 ≤ c := by unfold c; positivity
  have pu : 0 ≤ u := by unfold u; positivity
  have hm : mix (reserve d n) Q prob = reserve d (n+1) := by
    unfold mix reserve Q prob c u
    simp only [Nat.cast_succ, mul_zero, add_zero]
    congr 1
    field_simp
    ring
  rw [← hm]
  refine Rounds.skip (b:=0) h ⟨le_rfl,add_nonneg pc pu⟩ ?_ prob_ok.1 le_rfl
  have ht : c * (5-3/(d:ℝ)) + u*((d:ℝ)+1) ≤ 1 := by
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hn' : (n:ℝ) ≤ d := by exact_mod_cast hn.le
    calc
      _ ≤ c * 5 + u*((d:ℝ)+1) :=
        add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) pc) le_rfl
      _ ≤ 1 := by
        unfold c u
        field_simp
        linarith
  have ha := (ratio_pos h₂).le
  have hr := (mul_le_of_le_one_right ha (damp_bounds hd).2).trans (ratio_bounds h₂).2.le
  have ps : 0 ≤ c*(1-ratio d * damp d)+u :=
    add_nonneg (mul_nonneg pc (sub_nonneg.mpr hr)) pu
  have he : (1-ratio d * damp d)*((d:ℝ)+1)-ratio d*kick d 0 = 5-3/(d:ℝ) := by
    unfold damp ratio kick
    field_simp
    ring
  intro s hs hb
  have key : (c*(1-ratio d * damp d)+u)*(s+1) - ratio d*c*kick d 0 ≤ 1 := by
    calc
      _ ≤ (c*(1-ratio d * damp d)+u)*((d:ℝ)+1) - ratio d*c*kick d 0 :=
        sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) ps) le_rfl
      _ = c*(5-3/(d:ℝ)) + u*((d:ℝ)+1) := by rw [← he]; ring
      _ ≤ 1 := ht
  unfold Ticket.cost Q reserve lower
  simp only [zero_add, zero_mul, add_zero, show (0:ℝ)^2 = 0 by norm_num,
    mul_zero, zero_div, sub_zero]
  change (c+u)*(s*(s+1)) ≤ s + ratio d * (c*(damp d*(s*(s+1)) + kick d 0*s))
  linarith only [mul_le_mul_of_nonneg_right key hs]

theorem reserve_rounds (hd : 3 ≤ d) : Rounds d d ⟨0,0,1/7⟩ := by
  have aux (n : ℕ) (hn : n ≤ d) : Rounds d n (reserve d n) := by
    induction n with
    | zero => simpa [reserve] using (Rounds.zero (d:=d))
    | succ n ih => exact last_step hd hn (ih (by omega))
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h : (d:ℝ)/(7*d) = 1/7 := by field_simp
  simpa only [reserve,h] using aux d le_rfl

def paired (d : ℕ) (P : Ticket) (b : ℝ) : Ticket :=
  let J := mix P (extend d P (b-1)) err
  mix J (extend d J b) prob

private theorem mix_curve (hd : 3 ≤ d) (pc : 0 ≤ P.curve) (b : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : (mix P (extend d P b) t).curve ≤ P.curve := by
  have h₂ : 2 ≤ d := by omega
  have le := (mul_le_of_le_one_right (ratio_pos h₂).le (damp_bounds hd).2).trans (ratio_bounds h₂).2.le
  have lt := mul_le_mul_of_nonneg_right le pc
  change (1-t)*P.curve + t*(ratio d*P.curve*damp d) ≤ _
  linarith only [mul_le_mul_of_nonneg_left lt ht]

theorem paired_step (hd : 3 ≤ d) (hp : Rounds d n P) (pc : P.curve ≤ 1/7)
    {b : ℝ} (hb : 1 ≤ b) :
    Rounds d (n+2) (paired d P b) ∧
      (ratio d*damp d)*P.curve ≤ (paired d P b).curve ∧ (paired d P b).curve ≤ 1/7 := by
  have hg := extend_nonneg hd hp.good (by linarith) (sub_nonneg.mpr hb)
  have hx := Rounds.skip hp hg (extend_step _ _ _) err_ok.1 err_ok.2
  have hc := (mix_curve hd hp.good.2 (b-1) err_ok.1).trans pc
  have hy := extend_nonneg hd hx.good (by linarith) (show 0 ≤ b by linarith)
  refine ⟨Rounds.skip hx hy (extend_step _ _ _) prob_ok.1 le_rfl, ?_,
    (mix_curve hd hx.good.2 b prob_ok.1).trans hc⟩
  have hl := mul_nonneg (sq_nonneg (1-ratio d*damp d)) hp.good.2
  unfold paired mix extend prob err
  dsimp only
  linarith only [hl]

end
end DegreeGap.Flow.Small

namespace DegreeGap.Flow.Small
open Finset
noncomputable section

variable {d : ℕ} {P : Ticket} {b : ℝ}

def bump (d : ℕ) (b : ℝ) : ℝ := 2*b/d * (1-b/d)

theorem bump_nonneg (hd : 3 ≤ d) (hb : 0 ≤ b) (ht : b ≤ d) : 0 ≤ bump d b := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using ht)))

private theorem opposite (hd : 3 ≤ d) (pc : P.curve ≤ 1/7) (hp : P.good)
    (hb : 1 ≤ b) (ht : b ≤ d) :
    b + ratio d * P.cost (b-1) - 2 ≤ (extend d P (b-1)).cost b := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h₂ : 2 ≤ d := by omega
  have hx : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h : (extend d P (b-1)).cost b =
      b + ratio d * (P.cost (b-1) + P.curve*(bump d b - 2/d)) := by
    unfold Ticket.cost extend kick damp bump
    field_simp
    ring
  have hl : -(2:ℝ) ≤ P.curve*(bump d b - 2/d) := by
    have hh : (2:ℝ)/d ≤ 2 := (div_le_iff₀ dp).mpr (by linarith)
    have hh' : -(2:ℝ) ≤ bump d b - 2/d := by
      linarith only [hh, bump_nonneg hd (by linarith) ht]
    linarith only [mul_le_mul_of_nonneg_left hh' hp.2,pc]
  rw [h]
  linarith only [mul_le_mul_of_nonneg_left hl (ratio_pos h₂).le, (ratio_bounds h₂).2]

private theorem two_services (hd : 3 ≤ d) (hp : P.good)
    (hb : 1 ≤ b) (ht : b ≤ d) (hx : 0 ≤ P.cost (b-1)) :
    2*(b+ratio d*P.cost (b-1))-2 ≤
      P.cost b + b + ratio d*(extend d P (b-1)).cost (b-1) := by
  let a := ratio d
  have h₂ : 2 ≤ d := by omega
  have ha : 0 ≤ a := (ratio_pos h₂).le
  have ha' : a ≤ 1 := (ratio_bounds h₂).2.le
  have hm : (1-a)*b ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha')
    have he : a*d = (d:ℝ)-1 := ratio_mul h₂
    linarith only [he,h]
  have hs : P.cost (b-1) ≤ P.cost b := by
    unfold Ticket.cost
    linarith only [hp.1,mul_nonneg hp.2 (show 0 ≤ b by linarith)]
  have hv : 2*P.cost (b-1) ≤ P.cost b + P.cost (b-1-1) := by
    unfold Ticket.cost
    linarith only [hp.2]
  have hy : 0 ≤ P.curve * bump d (b-1) :=
    mul_nonneg hp.2 (bump_nonneg hd (by linarith) (by linarith))
  have hz : 0 ≤ 1 - a^2 := sub_nonneg.mpr (pow_le_one₀ ha ha')
  rw [extend_at hd]
  change 2*(b+a*P.cost (b-1))-2 ≤
    P.cost b + b + a*(b-1 + a*(P.cost (b-1-1)+P.curve * bump d (b-1)))
  linarith only [hm,ha',mul_le_mul_of_nonneg_left hv (sq_nonneg a),
    mul_le_mul_of_nonneg_left hs hz, mul_nonneg (sq_nonneg (1-a)) hx, mul_nonneg (sq_nonneg a) hy]

/-- Two opportunities restore the leading contribution of a compulsory service.
The error is bounded independently of the row size. -/
theorem paired_gain (hd : 3 ≤ d) (pc : P.curve ≤ 1/7) (hp : P.good)
    (hb : 1 ≤ b) (ht : b ≤ d) (hx : 0 ≤ P.cost (b-1)) :
    b + ratio d*P.cost (b-1) + prob^2 * ratio d * P.curve * bump d b - 2*err ≤
      (paired d P b).cost b := by
  have h₂ : 2 ≤ d := by omega
  let Q := extend d P (b-1)
  let J := mix P Q err
  have hQ : Q.good := extend_nonneg hd hp (by linarith) (by linarith)
  have hc : prob * P.curve ≤ J.curve := by
    change prob * P.curve ≤ (1-err)*P.curve + err*Q.curve
    unfold prob err
    linarith only [hQ.2]
  have hpos : 0 ≤ ratio d * bump d b := mul_nonneg (ratio_pos h₂).le
    (bump_nonneg hd (by linarith) ht)
  have line := mul_le_mul_of_nonneg_right hc hpos
  have hs : 2*(b+ratio d*P.cost (b-1))-2 ≤ P.cost b + b + ratio d*Q.cost (b-1) :=
    two_services hd hp hb ht hx
  have he : b + ratio d*P.cost (b-1) - 2 ≤ Q.cost b := opposite hd pc hp hb ht
  change _ ≤ (mix J (extend d J b) prob).cost b
  rw [mix_cost, extend_at hd]
  change _ ≤ (1-prob)*J.cost b + prob*(b+ratio d*(J.cost (b-1)+J.curve*bump d b))
  rw [show J.cost b = _ from mix_cost P Q err b, show J.cost (b-1) = _ from mix_cost P Q err (b-1)]
  unfold prob at line
  unfold prob err
  linarith only [line,hs,he]

end
end DegreeGap.Flow.Small

namespace DegreeGap.Flow.Small
open Finset
noncomputable section

private theorem retain {α : Type} [DecidableEq α] (f : α → ℝ)
    (G : Finset α) (k : ℕ) (hk : k ≤ G.card) :
    ∃ I ⊆ G, I.card = k ∧ (k:ℝ) * ∑ i ∈ G, f i ≤ (G.card:ℝ) * ∑ i ∈ I, f i := by
  by_cases he : k = G.card
  · exact ⟨G, Subset.rfl, he.symm, by rw [he]⟩
  have hp : 0 < G.card := by omega
  obtain ⟨x, hx, hmin⟩ := exists_min_image G f (card_pos.mp hp)
  have he' : k ≤ (G.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨I, hs, hc, h⟩ := retain f (G.erase x) k he'
  refine ⟨I, hs.trans (erase_subset _ _), hc, ?_⟩
  have hs₁ : (I.card:ℝ) * f x ≤ ∑ i ∈ I, f i := by
    simpa using (sum_le_sum fun i hi => hmin i (mem_of_mem_erase (hs hi)) :
      ∑ _i ∈ I, f x ≤ ∑ i ∈ I, f i)
  rw [hc] at hs₁
  rw [card_erase_of_mem hx, Nat.cast_sub hp, Nat.cast_one] at h
  rw [← sum_erase_add _ f hx]
  linarith only [hs₁,h]
termination_by G.card
decreasing_by rw [card_erase_of_mem hx]; omega

/-- Activate a multiple of d rows, keeping a prescribed fraction of a signed score. -/
theorem select {α : Type} [DecidableEq α] {d : ℕ} {t : ℝ}
    (hd : 2 ≤ d) (G : Finset α) (hg : 1024*(d:ℝ) ≤ G.card) (f : α → ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ prob) :
    ∃ (I : Finset α) (m : ℕ), I ⊆ G ∧ I.card = d*m ∧
       t * ∑ i ∈ G, f i ≤ ∑ i ∈ I, f i := by
  by_cases h : ∑ i ∈ G, f i ≤ 0
  · exact ⟨∅, 0, empty_subset _, by simp, by simpa using mul_nonpos_of_nonneg_of_nonpos ht h⟩
  let m := G.card / d
  have hk : d*m ≤ G.card := Nat.mul_div_le _ _
  have hk' : G.card ≤ d*m + d := by
    have eq := Nat.div_add_mod G.card d
    have sz := Nat.mod_lt G.card (show 0 < d by omega)
    unfold m
    omega
  obtain ⟨I, hs, he, hf⟩ := retain f G (d*m) hk
  refine ⟨I, m, hs, he, ?_⟩
  have hp : 0 < (G.card:ℝ) := by
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ht₁ : (G.card:ℝ)*t ≤ ↑(d*m) := by
    have hh : (G.card:ℝ) ≤ (↑(d*m) : ℝ) + d := by exact_mod_cast hk'
    unfold prob at ht'
    linarith only [hg,hh,mul_le_mul_of_nonneg_left ht' hp.le]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht₁ (le_of_not_ge h)).trans hf

end
end DegreeGap.Flow.Small

namespace DegreeGap.Flow.Small
open Finset
noncomputable section

variable {d : ℕ}

theorem quarter (hd : 3 ≤ d) : 1/4 ≤ ratio d^d := by
  rcases hd.eq_or_lt with rfl | hd'
  · norm_num [ratio]
  have hl : (4:ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have hp : (0:ℝ) < d := by linarith
  have ha : 4/11 ≤ ratio d ^ (d-1) := by
    have he : halfRatio (d-1) ≤ ratio d := by
      rw [halfRatio, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ratio,
        div_le_div_iff₀ (by linarith) hp]
      nlinarith
    have hn : 0 ≤ halfRatio (d-1) := by
      rw [halfRatio, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      exact div_nonneg (by linarith) (by linarith)
    exact (half_power (by omega : 3 ≤ d-1)).trans (pow_le_pow_left₀ hn he _)
  have hb : 3/4 ≤ ratio d := by
    rw [ratio, le_div_iff₀ hp]
    linarith
  have he : ratio d^(d-1) * ratio d = ratio d^d := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]
  rw [← he]
  exact le_trans (by norm_num : (1:ℝ)/4 ≤ (4/11)*(3/4))
    (mul_le_mul ha hb (by norm_num) (by linarith))

private theorem accumulate (hd : 3 ≤ d) (b : ℕ) (hb : b < d) :
    ∃ P : Ticket, Rounds d (d + 2*b) P ∧
      P.curve ≤ 1/7 ∧ (ratio d*damp d)^b / 7 ≤ P.curve ∧
      0 ≤ P.cost b ∧
      basePrice d b (ratio d^(b+1)) + prob^2 / 7 * ratio d^b * bonus d b -
        2*err*b ≤ P.cost b := by
  have h₂ : 2 ≤ d := by omega
  induction b with
  | zero =>
    refine ⟨⟨0,0,1/7⟩, reserve_rounds hd, le_rfl, ?_, ?_, ?_⟩ <;>
      simp [Ticket.cost,bonus,base_zero h₂]
  | succ b ih =>
    obtain ⟨P,hp,pc,lc,hx,lo⟩ := ih (by omega)
    have hb₁ : (1:ℝ) ≤ (b:ℝ)+1 := by simp
    have ht : (b:ℝ)+1 ≤ d := by exact_mod_cast hb.le
    obtain ⟨hQ, lQ, uQ⟩ := paired_step hd hp pc hb₁
    have ha := (ratio_pos h₂).le
    have hu := bump_nonneg hd (by linarith : (0:ℝ) ≤ (b:ℝ)+1) ht
    have hh := paired_gain hd pc hp.good hb₁ ht (by simpa using hx)
    rw [add_sub_cancel_right] at hh
    rw [Nat.cast_succ, show d + 2 * (b+1) = d + 2*b + 2 by omega]
    refine ⟨_,hQ,uQ,?_,?_,?_⟩
    · rw [pow_succ']
      exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left lc
        (mul_nonneg ha (damp_bounds hd).1)).trans lQ)
    · have pos := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg prob) ha) hp.good.2) hu
      have he : 2 * err ≤ 1 := by norm_num [err]
      linarith only [hb₁,he,hh,mul_nonneg ha hx,pos]
    · have hcurv := mul_le_mul_of_nonneg_left lc
        (mul_nonneg (mul_nonneg (sq_nonneg prob) ha) hu)
      have he : bonus d (b+1) = bonus d b + damp d ^ b * weight d b := sum_range_succ _ _
      rw [pow_succ (ratio d) (b+1), base_succ h₂, he, pow_succ (ratio d) b]
      rw [mul_pow] at hcurv
      rw [pow_succ (ratio d) b] at lo
      rw [show weight d b = bump d ((b:ℝ)+1) from rfl]
      linarith only [hh, hcurv, mul_le_mul_of_nonneg_left lo ha, show 0 ≤ 2*err*b*(1-ratio d)
        from mul_nonneg (by unfold err; positivity) (sub_nonneg.mpr (ratio_bounds h₂).2.le)]

theorem price (hd : 3 ≤ d) :
    ∃ P : Ticket, Rounds d (d + 2*(d-1)) P ∧
      (d:ℝ)^2 * (ratio d ^ d + 1/(256*(d:ℝ))) ≤ P.cost ((d:ℝ)-1) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨P, hP, _, _, _, hx⟩ := accumulate hd (d-1) (by omega)
  have h₁ : 1 ≤ d := by omega
  rw [Nat.cast_sub h₁, Nat.cast_one, Nat.sub_add_cancel h₁] at hx
  refine ⟨P, hP, le_trans ?_ hx⟩
  have he : (d:ℝ)^2 * (ratio d ^ d + 1/(256*(d:ℝ))) =
      basePrice d ((d:ℝ)-1) (ratio d^d) + (d:ℝ)/256 := by
    unfold basePrice
    field_simp
    ring
  rw [he]
  unfold prob err
  linarith only [bonus_bound hd,hp]

end
end DegreeGap.Flow.Small

namespace DegreeGap.Flow.Small
open Finset
noncomputable section

variable {d n : ℕ} {V : Block} {G : Family} {P Q : Ticket} {b t : ℝ}

private theorem sum_rows (A : RandomPolicy V) (h : History) (f : ℝ → ℝ) (G : Family) :
    A.avg h (quota f G) = ∑ U ∈ G, A.avg h (fun B => f (free B U)) := by
  unfold quota RandomPolicy.avg
  simp_rw [mul_sum]
  exact sum_comm

private theorem choose_rows (hd : 2 ≤ d) (A : RandomPolicy V) (h : History)
    (P Q : Ticket) (hm : 1024*(d:ℝ) ≤ G.card) (ht : 0 ≤ t) (hu : t ≤ prob) :
    ∃ (I D : Family) (m : ℕ), I ∪ D = G ∧ Disjoint I D ∧ I.card = d*m ∧
      A.avg h (quota (mix P Q t).ask G) ≤ A.avg h (quota Q.ask I) + A.avg h (quota P.ask D) := by
  let f (U : Block) := A.avg h (fun B => Q.ask (free B U)) - A.avg h (fun B => P.ask (free B U))
  obtain ⟨I,m,hi,hc,hx⟩ := select hd G hm f ht hu
  let D := G \ I
  have hs : I ∪ D = G := by rw [union_comm]; exact sdiff_union_of_subset hi
  have hd' : Disjoint I D := sdiff_disjoint.symm
  refine ⟨I,D,m,hs,hd',hc,?_⟩
  have he : A.avg h (quota (mix P Q t).ask G) =
      A.avg h (quota P.ask G) + t*∑ U ∈ G, f U := by
    rw [sum_rows,sum_rows,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro U _
    unfold f RandomPolicy.avg
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro B _
    dsimp only
    rw [mix_ask]
    ring
  rw [he]
  refine le_trans (add_le_add le_rfl hx) (le_of_eq ?_)
  rw [← hs,add_quota _ _ _ hd',sum_rows A h Q.ask I,sum_rows A h P.ask I]
  unfold f
  rw [sum_sub_distrib]
  ring

/-- Serve the selected rows. The inactive rows are carried through unchanged. -/
private theorem partial_step (hd : 2 ≤ d) (A : RandomPolicy V) (h : History)
    (hg : Split d G) (hm : 1024*(d:ℝ) ≤ G.card)
    (hp : P.good) (hq : Q.good) (step : PriceStep d P Q b) (ht : 0 ≤ t) (hu : t ≤ prob) :
    ∃ (h' : History) (K : Family), Split d K ∧ area K ⊆ area G ∧
      ratio d * G.card ≤ (K.card:ℝ) ∧
      (∀ i, visits i h' ≤ visits i h + 1) ∧
      (∀ H : History, Play d h' (area K) H → Play d h (area G) H) ∧
      A.avg h (quota (mix P Q t).ask G) ≤
        (d:ℝ)*(A.avg h' (fun B => free B (area G)) - A.avg h' (fun B => free B (area K))) +
          A.avg h' (quota P.ask K) := by
  obtain ⟨I,D,m,hg',hi,hc,hx⟩ := choose_rows hd A h P Q hm ht hu
  subst G
  have gi := hg.sub (show I ⊆ I ∪ D from subset_union_left)
  have gd := hg.sub (show D ⊆ I ∪ D from subset_union_right)
  have sep := hg.disjoint hi
  obtain ⟨h',hs,hv,stay,cont⟩ := serve_family A h gi Q (Ticket.ready_of_good hq d)
  obtain ⟨J,r,hj,hr⟩ := regroup hd A h' gi hc hp step
  have sep' := sep.mono_left r.sub
  have dis := r.valid.no_common (by omega) sep'
  have hdum : A.avg h (quota P.ask D) = A.avg h' (quota P.ask D) := by
    apply stay
    intro B C eq
    apply sum_congr rfl
    intro U hu'
    exact outside_free P.ask (sep.symm.mono_left (sub_area hu')) B C eq
  refine ⟨h',J ∪ D,r.valid.merge gd sep',?_,?_,?_,?_,?_⟩
  · rw [area_union,area_union]
    exact union_subset_union r.sub (Subset.refl _)
  · rw [card_union_of_disjoint hi,card_union_of_disjoint dis,hc,hj]
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
    have le := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) D.card) (ratio_bounds hd).2.le
    linarith only [le,congrArg (fun x : ℝ => x * (m:ℝ)) (ratio_mul hd)]
  · intro i
    rw [hv]
    split <;> omega
  · intro H play'
    have saved : ∀ U ∈ I, ∃ i ∈ U, i ∉ area (J ∪ D) ∧ U.erase i ⊆ area (J ∪ D) := by
      intro U hu'
      obtain ⟨i,hi',hin,her⟩ := r.saved U hu'
      rw [area_union]
      exact ⟨i,hi',fun e => (mem_union.mp e).elim hin
        (disjoint_left.mp sep (sub_area hu' hi')),her.trans subset_union_left⟩
    have key := cont _ saved H play'
    rwa [area_union, ← union_assoc, union_eq_left.mpr r.sub, ← area_union] at key
  · refine hx.trans ?_
    rw [hdum, add_quota A h' P.ask dis, area_union, area_union, mean_free, mean_free,
      card_union_of_disjoint sep, card_union_of_disjoint sep', Nat.cast_add, Nat.cast_add,
      mass_union _ _ sep, mass_union _ _ sep']
    rw [mean_free,mean_free] at hr
    linarith only [hs,hr]

theorem play_rounds (hd : 2 ≤ d) (A : RandomPolicy V) (prices : Rounds d n P)
    (hg : Split d G) (hc : 1024*(d:ℝ) ≤ ratio d^n * G.card) (h : History) :
    ∃ H : History, Play d h (area G) H ∧
      (∀ i, visits i H ≤ visits i h + (n+1)) ∧
      A.avg h (quota P.ask G) ≤ (d : ℝ) * ((area G).card - mass A.load H (area G)) := by
  induction prices generalizing G h with
  | zero =>
    obtain ⟨H, hp, hv⟩ := finish_bounded hd h (area G)
    refine ⟨H, hp, ?_, ?_⟩
    · intro i
      rw [hv]
      split <;> omega
    simpa [RandomPolicy.avg, quota, Ticket.ask] using
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr (mass_le A.feasible H (area G)))
  | @skip n _ Q _ t prev hQ step ht hu ih =>
    have hm := hc.trans (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) G.card)
      (pow_le_one₀ (ratio_pos hd).le (ratio_bounds hd).2.le))
    obtain ⟨h',K,gk,sub,sz,hv,cont,hs⟩ := partial_step hd A h hg hm prev.good hQ step ht hu
    rw [pow_succ,mul_assoc] at hc
    have hc' := hc.trans (mul_le_mul_of_nonneg_left sz (pow_nonneg (ratio_pos hd).le n))
    obtain ⟨H,hp,vt,hb⟩ := ih gk hc' h'
    refine ⟨H,cont H hp,?_,hs.trans ?_⟩
    · intro i
      have s := hv i
      have v := vt i
      omega
    have stay := mass_stay (hp.outside A.feasible) sub
    rw [mean_free, mean_free]
    linarith only [hb, congrArg (fun x : ℝ => (d : ℝ) * x) stay]

end
end DegreeGap.Flow.Small

namespace DegreeGap.Flow.Small
open Finset

variable {d : ℕ}

private theorem enough_rows (hd : 3 ≤ d) :
    1024*(d:ℝ) ≤ ratio d^(d+2*(d-1)) * (↑(65536*d) : ℝ) := by
  have h₂ : 2 ≤ d := by omega
  have ht : (1:ℝ)/64 ≤ ratio d^(d+2*(d-1)) := by
    calc
      _ = ((1:ℝ)/4)^3 := by norm_num
      _ ≤ (ratio d^d)^3 := pow_le_pow_left₀ (by norm_num) (quarter hd) _
      _ = ratio d^(d*3) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_of_le_one (ratio_pos h₂).le (ratio_bounds h₂).2.le (by omega)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) d)]

/-- A quadratic number of labels suffices at every online degree bound. -/
theorem quadratic_population (hd : 2 ≤ d) :
    ∃ V : Block, V.card = 65536 * d^2 ∧
      ∀ A : RandomPolicy V, ∃ H : History,
        H.length = V.card ∧ Legal d V H ∧ Matching H V ∧
        (∀ i, visits i H ≤ 3*d-1) ∧
        mass A.load H V ≤ (benchmark d - 1 / (256 * (d : ℝ))) * V.card := by
  rcases hd.eq_or_lt with rfl | hd'
  · obtain ⟨V,hV,h⟩ := obstruction_multiple (le_refl 2) 16384
    refine ⟨V, by norm_num at hV ⊢; exact hV, ?_⟩
    intro A
    obtain ⟨H,len,ok,opt,vis,hit⟩ := h A
    refine ⟨H,len,ok,opt,fun i => (vis i).trans (by decide),hit.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sub_le_sub_left
    norm_num
  have ht : 3 ≤ d := hd'
  obtain ⟨G,hg,hc⟩ := initial_family hd (65536*d)
  refine ⟨area G,by rw [hg.area_card,hc]; ring,?_⟩
  intro A
  obtain ⟨P,rounds,hb⟩ := price ht
  have rows : 1024*(d:ℝ) ≤ ratio d^(d+2*(d-1)) * (G.card : ℝ) := by
    rw [hc]
    exact enough_rows ht
  obtain ⟨H,hp,hv,hs⟩ := play_rounds hd A rounds hg rows []
  refine ⟨H, by simpa using hp.length, hp.legal (Subset.refl _) (by simp [Legal]),
    by simpa using hp.matched .nil (by simp), ?_, ?_⟩
  · intro i
    have v := hv i
    rw [visits] at v
    omega
  rw [initial_quota A hg P] at hs
  have hle := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) G.card)).trans hs
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply le_of_mul_le_mul_left _ dp
  rw [hg.area_card, Nat.cast_mul] at hle ⊢
  unfold benchmark
  linarith only [hle]

end DegreeGap.Flow.Small
