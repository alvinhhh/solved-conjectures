import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Projection modulo a line for the intermediate range in the ternary triple bound. -/

noncomputable section
open Finset
open scoped Classical

namespace TernaryProjection

section Counting
variable {V : Type*} [AddCommGroup V] [DecidableEq V]

def nB (B : Finset V) (v : V) : ℕ :=
  (B.filter fun x => x + v ∈ B).card

def loss (A B : Finset V) : ℝ :=
  ∑ v ∈ A, ((B.card : ℝ) - nB B v)

def omitted [Fintype V] (A B : Finset V) : ℝ :=
  ∑ v ∈ Aᶜ, (nB B v : ℝ)

/-- Partition ordered pairs by the shift taking the first point to the second. -/
theorem count_pairs (S B : Finset V) :
    (∑ v ∈ S, (nB B v : ℝ)) =
      (((B ×ˢ B).filter fun p => p.2 - p.1 ∈ S).card : ℝ) := by
  rw [← Nat.cast_sum]
  congr 1
  rw [← sum_card_fiberwise_eq_card_filter (B ×ˢ B) S (fun p => p.2 - p.1)]
  refine sum_congr rfl fun v _ => ?_
  unfold nB
  refine card_bij (fun x _ => (x, x + v)) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hx), add_sub_cancel_left x v⟩
  · intro x _ y _ h
    exact congrArg Prod.fst h
  · rintro ⟨x, y⟩ h
    obtain ⟨hp, he⟩ := mem_filter.mp h
    have e : x + v = y := by
      change y - x = v at he
      rw [← he, add_sub_cancel]
    exact ⟨x, mem_filter.mpr ⟨(mem_product.mp hp).1, e.symm ▸ (mem_product.mp hp).2⟩,
      Prod.ext rfl e⟩

theorem total_pairs [Fintype V] (B : Finset V) :
    (∑ v : V, (nB B v : ℝ)) = (B.card : ℝ) ^ 2 := by
  rw [count_pairs]
  simp [sq]

theorem omitted_eq [Fintype V] (A B : Finset V) :
    omitted A B = (B.card : ℝ) ^ 2 - A.card * (B.card : ℝ) + loss A B := by
  unfold loss omitted
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← total_pairs,
    ← sum_add_sum_compl A (fun v => (nB B v : ℝ))]
  ring

variable {W : Type*} [DecidableEq W]

omit [DecidableEq V] in

/-- Choose a point of B above each member of its image. -/
theorem representatives (B : Finset V) (q : V → W) :
    ∃ r : W → V, ∀ w ∈ B.image q, r w ∈ B ∧ q (r w) = w := by
  have h : ∀ w : W, ∃ x : V, w ∈ B.image q → x ∈ B ∧ q x = w := by
    intro w
    by_cases hw : w ∈ B.image q
    · obtain ⟨x, hx, he⟩ := mem_image.mp hw
      exact ⟨x, fun _ => ⟨hx, he⟩⟩
    · exact ⟨0, fun hm => (hw hm).elim⟩
  exact ⟨fun w => (h w).choose, fun w => (h w).choose_spec⟩

variable [Fintype V]

def pull (q : V → W) (S : Finset W) : Finset V :=
  univ.filter fun v => q v ∈ S

omit [AddCommGroup V] [DecidableEq V] in
@[simp] theorem mem_pull {q : V → W} {S : Finset W} {x : V} :
    x ∈ pull q S ↔ q x ∈ S := by simp [pull]

omit [AddCommGroup V] [DecidableEq V] in
theorem subset_pull_image (A : Finset V) (q : V → W) :
    A ⊆ pull q (A.image q) :=
  fun _ hx => mem_pull.mpr (mem_image_of_mem q hx)

variable [Fintype W] [AddCommGroup W] [Module (ZMod 3) V] [Module (ZMod 3) W] in
/-- Lifting both endpoints injects the projected pairs into the original
pairs whose shift lies outside the entire inverse image of the shift set. -/
theorem cross_pairs (A B : Finset V) (q : V →ₗ[ZMod 3] W) :
    omitted (A.image q) (B.image q) ≤ omitted (pull q (A.image q)) B := by
  obtain ⟨r, hr⟩ := representatives B q
  unfold omitted
  rw [count_pairs, count_pairs]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun p => (r p.1, r p.2)) ?_ ?_
  · intro p hp
    obtain ⟨hm, he⟩ := mem_filter.mp hp
    obtain ⟨hx, ex⟩ := hr p.1 (mem_product.mp hm).1
    obtain ⟨hy, ey⟩ := hr p.2 (mem_product.mp hm).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩
    simp only [mem_compl, mem_pull, map_sub, ex, ey]
    exact mem_compl.mp he
  · intro p hp p' hp' he
    have left : ∀ z ∈ B.image q ×ˢ B.image q, (q (r z.1), q (r z.2)) = z := by
      intro z hz
      exact Prod.ext (hr _ (mem_product.mp hz).1).2 (hr _ (mem_product.mp hz).2).2
    exact (left _ (mem_filter.mp hp).1).symm.trans
      ((congrArg (fun z : V × V => (q z.1, q z.2)) he).trans (left _ (mem_filter.mp hp').1))

omit [Fintype V] in
theorem min_bound (B S : Finset V) (v : V) (hm : ∀ w, nB B v ≤ nB B w) :
    (S.card : ℝ) * nB B v ≤ ∑ w ∈ S, (nB B w : ℝ) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun w _ => Nat.cast_le.mpr (hm w)

/-- The shifts inside P but omitted from A contribute independently. -/
theorem omitted_split (A B P : Finset V) (hAP : A ⊆ P) (v : V)
    (hm : ∀ w, nB B v ≤ nB B w) :
    omitted P B + ((P.card : ℝ) - A.card) * nB B v ≤ omitted A B := by
  have hc : ((P \ A).card : ℝ) = (P.card : ℝ) - A.card := by
    rw [card_sdiff_of_subset hAP, Nat.cast_sub (card_le_card hAP)]
  have hs := sum_sdiff (f := fun w => (nB B w : ℝ)) hAP
  have ha := sum_add_sum_compl A (fun w => (nB B w : ℝ))
  have hp := sum_add_sum_compl P (fun w => (nB B w : ℝ))
  unfold omitted
  rw [← hc]
  linarith only [min_bound B (P \ A) v hm, hs, ha, hp]

end Counting

section Lines
variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]

abbrev line (v : V) : Submodule (ZMod 3) V := Submodule.span (ZMod 3) {v}
abbrev Q (v : V) := V ⧸ line v
abbrev proj (v : V) : V →ₗ[ZMod 3] Q v := (line v).mkQ
abbrev imageOf (v : V) (S : Finset V) := S.image (proj v)

theorem same_line {v x y : V} :
    proj v x = proj v y ↔ ∃ c : ZMod 3, c • v = x - y :=
  (Submodule.Quotient.eq (line v)).trans Submodule.mem_span_singleton

/-- On any three-cycle there is at most one point of B followed by a gap.
Thus at most nB B v points are lost when passing to the quotient. -/
theorem line_loss [DecidableEq V] (B : Finset V) (v : V) :
    (B.card : ℝ) - nB B v ≤ ((imageOf v B).card : ℝ) := by
  have hi : (B.filter fun x => x + v ∉ B).card ≤ (imageOf v B).card := by
    refine card_le_card_of_injOn (proj v) (fun _ hx =>
      mem_image_of_mem _ (mem_filter.mp hx).1) ?_
    intro x hx y hy he
    obtain ⟨c, hc⟩ := same_line.mp he
    have three : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide
    rcases three c with h | h | h
    · rw [h, zero_smul] at hc
      exact sub_eq_zero.mp hc.symm
    · rw [h, one_smul] at hc
      have e : y + v = x := by rw [add_comm, ← sub_eq_iff_eq_add.mp hc.symm]
      exact ((mem_filter.mp hy).2 (e.symm ▸ (mem_filter.mp hx).1)).elim
    · rw [h, neg_one_smul] at hc
      have e : x + v = y := by
        have hyx : y - x = v := by rw [← neg_sub x y, ← hc, neg_neg]
        rw [add_comm, ← sub_eq_iff_eq_add.mp hyx]
      exact ((mem_filter.mp hx).2 (e.symm ▸ (mem_filter.mp hy).1)).elim
  have h := card_filter_add_card_filter_not (s := B) (fun x => x + v ∈ B)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show B.card ≤ (imageOf v B).card + nB B v by
    unfold nB
    rw [← h, add_comm]
    exact Nat.add_le_add_right hi _)

variable [Fintype V]

theorem fiber_card {v : V} (hv : v ≠ 0) (w : Q v) :
    (univ.filter fun x : V => proj v x = w).card = 3 := by
  obtain ⟨y, rfl⟩ := (line v).mkQ_surjective w
  let f : ZMod 3 → V := fun c => c • v + y
  have hf : Function.Injective f :=
    fun _ _ he => smul_left_injective (ZMod 3) hv (add_right_cancel he)
  have he : (univ.filter fun x : V => proj v x = proj v y) = univ.image f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, same_line, mem_image, f]
    exact exists_congr fun c => by rw [eq_sub_iff_add_eq]
  rw [he, card_image_of_injective _ hf, card_univ, ZMod.card]

theorem pull_card {v : V} (hv : v ≠ 0) (S : Finset (Q v)) :
    (pull (proj v) S).card = 3 * S.card := by
  unfold pull
  rw [← sum_card_fiberwise_eq_card_filter univ S (proj v)]
  simp only [fiber_card hv, sum_const, smul_eq_mul, mul_comm]

theorem quotient_card {v : V} (hv : v ≠ 0) :
    Fintype.card V = 3 * Fintype.card (Q v) := by
  simpa [pull] using pull_card hv univ

theorem card_bounds {v : V} (hv : v ≠ 0) (S : Finset V) :
    (S.card : ℝ) ≤ 3 * ((imageOf v S).card : ℝ) ∧
      ((imageOf v S).card : ℝ) ≤ S.card := by
  classical
  have h := card_le_card (subset_pull_image S (proj v))
  rw [pull_card hv] at h
  exact ⟨by exact_mod_cast h, Nat.cast_le.mpr card_image_le⟩

theorem projection_bound [DecidableEq V] (A B : Finset V) {v : V} (hv : v ≠ 0)
    (hm : ∀ w, nB B v ≤ nB B w) :
    omitted (imageOf v A) (imageOf v B) +
      (3 * ((imageOf v A).card : ℝ) - A.card) * nB B v ≤ omitted A B := by
  have h := omitted_split A B _ (subset_pull_image A (proj v)) v hm
  rw [pull_card hv, Nat.cast_mul, Nat.cast_ofNat] at h
  exact (add_le_add (cross_pairs A B (proj v)) le_rfl).trans h

end Lines

section Arithmetic

/-- On l ≤ t ≤ 2l, x = t-l runs through three intervals of length l/3.
This is E at the smaller scale, including both endpoints of each interval. -/
def thirdEnergy (l x : ℝ) : ℝ :=
  if x ≤ l / 3 then x * (l / 3 - x)
  else if x ≤ 2 * l / 3 then (x - l / 3) * (2 * l / 3 - x)
  else (x - 2 * l / 3) * (l - x)

/-- U at scale l/3 on the same interval. -/
def thirdU (l x : ℝ) : ℝ := min (l / 3) (min x (l - x))

/-- Exact inductive loss on the two scales for l/3 < s ≤ 3l and l < t ≤ 2l. -/
def projectedLoss (l s t : ℝ) : ℝ :=
  if l ≤ s then (t - l) * (2 * l - t) + (s - l) * l
  else thirdEnergy l (t - l) + (s - l / 3) * thirdU l (t - l)

theorem boundary (l x : ℝ) (hl : 0 ≤ l) :
    thirdEnergy l x + (l - l / 3) * thirdU l x = x * (l - x) := by
  unfold thirdEnergy thirdU
  split
  · rw [min_eq_left (show x ≤ l - x by linarith), min_eq_right (by linarith)]
    ring
  · split
    · rw [min_eq_left (le_min (by linarith) (by linarith))]
      ring
    · rw [min_eq_right (show l - x ≤ x by linarith), min_eq_right (by linarith)]
      ring

theorem loss_relaxation {l s t : ℝ} (hl : 0 ≤ l) :
    (t - l) * (2 * l - t) + (s - l) * l ≤ projectedLoss l s t := by
  unfold projectedLoss
  split
  · exact le_rfl
  · have hu : thirdU l (t - l) ≤ l :=
      (min_le_left _ _).trans (by linarith)
    have h := mul_nonneg (show 0 ≤ l - s by linarith) (sub_nonneg.mpr hu)
    linarith only [h, boundary l (t - l) hl]

theorem small_minimum {l s t N b C : ℝ} (hs : l < s) (hsu : s ≤ 3 * l)
    (hN : 9 * l ≤ N) (hb : 0 ≤ b) (hmin : (N - s) * b ≤ C)
    (hbad : C < (3 * l - s) * (t - l)) :
    4 * b < t - l := by
  by_contra! hx
  have h1 := mul_nonneg (show 0 ≤ N - s - 4 * (3 * l - s) by linarith) hb
  have h2 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hsu)
  linarith only [hmin, hbad, h1, h2]

theorem combine {l s t b s' t' C C' : ℝ}
    (hs : l < s) (hsu : s ≤ 3 * l) (hss : s' ≤ s)
    (hb : 0 ≤ b) (hb' : 4 * b ≤ t - l) (ht' : t - b ≤ t')
    (hprojected : (3 * l - s') * (t' - l) ≤ C')
    (hcount : C' + (3 * s' - s) * b ≤ C) :
    (3 * l - s) * (t - l) ≤ C := by
  have h1 := mul_nonneg (sub_nonneg.mpr hss) (sub_nonneg.mpr hb')
  have h2 := mul_nonneg (sub_nonneg.mpr hs.le) hb
  have h3 := mul_nonneg (sub_nonneg.mpr (hss.trans hsu)) (sub_nonneg.mpr ht')
  linarith only [h1, h2, h3, hprojected, hcount]

end Arithmetic

section Reduction
variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Fintype V] [DecidableEq V]

omit [Module (ZMod 3) V] in
theorem minimizer (B : Finset V) (hV : 1 < Fintype.card V) :
    ∃ v : V, v ≠ 0 ∧ ∀ w, nB B v ≤ nB B w := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  obtain ⟨v, hv, hm⟩ := exists_min_image (univ.erase (0 : V)) (nB B)
    ⟨u, mem_erase.mpr ⟨hu, mem_univ u⟩⟩
  refine ⟨v, (mem_erase.mp hv).1, fun w => ?_⟩
  by_cases hw : w = 0
  · rw [hw, show nB B 0 = B.card by simp [nB]]
    exact card_filter_le _ _
  · exact hm w (mem_erase.mpr ⟨hw, mem_univ w⟩)

omit [Module (ZMod 3) V] in
theorem projected_omitted (A B : Finset V) {l : ℝ} (hl : 0 ≤ l)
    (h : projectedLoss l A.card B.card ≤ loss A B) :
    (3 * l - A.card) * ((B.card : ℝ) - l) ≤ omitted A B := by
  rw [omitted_eq]
  linarith only [(loss_relaxation hl).trans h]

/-- The induction contract concerns just the image pair in each smaller
line quotient. It is used only in the indicated size ranges. -/
def ProjectionIH (l : ℝ) (A B : Finset V) : Prop :=
  ∀ v : V, v ≠ 0 → Fintype.card (Q v) < Fintype.card V →
    l / 3 < ((imageOf v A).card : ℝ) → ((imageOf v A).card : ℝ) ≤ 3 * l →
    l < ((imageOf v B).card : ℝ) → ((imageOf v B).card : ℝ) ≤ 2 * l →
    projectedLoss l (imageOf v A).card (imageOf v B).card ≤ loss (imageOf v A) (imageOf v B)

/-- Intermediate-size reduction, stated in terms of omitted ordered pairs. -/
theorem intermediate_omitted (A B : Finset V) (l : ℝ)
    (hs : l < A.card) (hsu : (A.card : ℝ) ≤ 3 * l)
    (ht : l < B.card) (htu : (B.card : ℝ) ≤ 2 * l)
    (hN : 9 * l ≤ Fintype.card V) (ih : ProjectionIH l A B) :
    (3 * l - A.card) * ((B.card : ℝ) - l) ≤ omitted A B := by
  have hl : 0 ≤ l := by linarith only [hs, hsu]
  have ha : 1 ≤ A.card := (Nat.cast_pos (α := ℝ)).mp (hl.trans_lt hs)
  have hV : 1 < Fintype.card V := by
    have ha' : (1 : ℝ) ≤ A.card := by exact_mod_cast ha
    have : (1 : ℝ) < Fintype.card V := by linarith only [ha', hsu, hN]
    exact_mod_cast this
  obtain ⟨v, hv, hm⟩ := minimizer B hV
  by_contra! hbad
  have hmin := min_bound B Aᶜ v hm
  rw [card_compl, Nat.cast_sub (card_le_univ A)] at hmin
  have hb : 0 ≤ (nB B v : ℝ) := Nat.cast_nonneg _
  have hb' := small_minimum hs hsu hN hb hmin hbad
  obtain ⟨hsa, hsb⟩ := card_bounds hv A
  have ht' := line_loss B v
  have hdim : Fintype.card (Q v) < Fintype.card V := by
    have := quotient_card hv
    omega
  have hq := ih v hv hdim (by linarith only [hs, hsa]) (hsb.trans hsu)
    (by linarith only [ht, ht', hb']) ((card_bounds hv B).2.trans htu)
  exact hbad.not_ge (combine hs hsu hsb hb hb'.le ht'
    (projected_omitted _ _ hl hq) (projection_bound A B hv hm))

/-- Equivalently, the claimed loss E_l(t) + (s-l) U_l(t) in this range. -/
theorem intermediate_loss (A B : Finset V) (l : ℝ)
    (hs : l < A.card) (hsu : (A.card : ℝ) ≤ 3 * l)
    (ht : l < B.card) (htu : (B.card : ℝ) ≤ 2 * l)
    (hN : 9 * l ≤ Fintype.card V) (ih : ProjectionIH l A B) :
    ((B.card : ℝ) - l) * (2 * l - B.card) + ((A.card : ℝ) - l) * l ≤ loss A B := by
  have h := intermediate_omitted A B l hs hsu ht htu hN ih
  rw [omitted_eq] at h
  linarith only [h]

/-- The corresponding upper bound for the mixed triple count. -/
theorem intermediate_triples (A B : Finset V) (l : ℝ)
    (hs : l < A.card) (hsu : (A.card : ℝ) ≤ 3 * l)
    (ht : l < B.card) (htu : (B.card : ℝ) ≤ 2 * l)
    (hN : 9 * l ≤ Fintype.card V) (ih : ProjectionIH l A B) :
    (∑ v ∈ A, (nB B v : ℝ)) ≤
      (B.card : ℝ) ^ 2 - (3 * l - A.card) * ((B.card : ℝ) - l) := by
  have h := intermediate_omitted A B l hs hsu ht htu hN ih
  unfold omitted at h
  have he := sum_add_sum_compl A (fun v => (nB B v : ℝ))
  rw [total_pairs] at he
  linarith only [h, he]

end Reduction

#print axioms line_loss
#print axioms representatives
#print axioms cross_pairs
#print axioms quotient_card
#print axioms projection_bound
#print axioms boundary
#print axioms intermediate_omitted
#print axioms intermediate_loss
#print axioms intermediate_triples

end TernaryProjection
