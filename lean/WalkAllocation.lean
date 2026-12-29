import WalkNetwork
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace WalkExtrema.Graph

def level (L a b : ℝ) : ℝ := 1/a + 1/(L+b)
def central (C : ℝ) : Prop := 1.83 ≤ C ∧ C ≤ 2.08

structure PathData (L a b : ℝ) : Prop where
  len : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4
  ap : 0 < a
  bp : 0 < b
  am : a ≤ 2
  bm : b ≤ 2
  shortA : 2 ≤ L+b → a ≤ 1.5
  shortB : 2 ≤ L+a → b ≤ 1.5
  two : L = 2 → a*b ≤ 1.001
  three : L = 3 → a*(1+b) ≤ 1.001 ∧ b*(1+a) ≤ 1.001
  four : L = 4 → a+b ≤ 0.001

/-- A lower bound for the weight remaining at the middle end of a path. -/
def surplus (L a q : ℝ) : ℝ := 42 - 10*L - 42*(1-L*q)/(1+a*q)

def MixedRange (L a q : ℝ) : Prop :=
  (L = 1 ∧ 0.57 ≤ a ∧ 1/3 ≤ q ∧ q ≤ 1) ∨
  (L = 2 ∧ 0.55 ≤ a ∧ 2/7 ≤ q ∧ q ≤ 1/2) ∨
  (L = 3 ∧ 0.54 ≤ a ∧ 0.279 ≤ q ∧ q ≤ 1/3)

end WalkExtrema.Graph


namespace WalkExtrema.Graph

variable {L a b : ℝ}

private lemma reverseData (h : PathData L a b) : PathData L b a where
  len := h.len
  ap := h.bp
  bp := h.ap
  am := h.bm
  bm := h.am
  shortA := h.shortB
  shortB := h.shortA
  two e := by rw [mul_comm]; exact h.two e
  three e := ⟨(h.three e).2, (h.three e).1⟩
  four e := by rw [add_comm]; exact h.four e

private lemma paramLower {x q : ℝ} (ha : 0 < a) (hc : level L a b ≤ 2.08)
    (hq : q ≤ 1 / (L+b)) (hp : q < 2.08) (hx : (2.08-q)*x ≤ 1) : x ≤ a := by
  unfold level at hc
  have hi : 1/a ≤ 2.08-q := by linarith only [hc, hq]
  exact le_of_mul_le_mul_left (hx.trans ((div_le_iff₀ ha).mp hi)) (sub_pos.mpr hp)

private lemma paramUpper {x q c : ℝ} (ha : 0 < a) (hc : c ≤ level L a b)
    (hq : 1 / (L+b) ≤ q) (hp : q < c) (hx : 1 ≤ (c-q)*x) : a ≤ x := by
  unfold level at hc
  have hi : c-q ≤ 1/a := by linarith only [hc, hq]
  exact le_of_mul_le_mul_left (((le_div_iff₀ ha).mp hi).trans hx) (sub_pos.mpr hp)

private lemma fourExcluded (h : PathData 4 a b) (ha : central (level 4 a b)) : False := by
  have hq : 0 ≤ 1 / (4+b) := div_nonneg zero_le_one (by linarith only [h.bp])
  have hmin : 0.48 ≤ a := paramLower h.ap ha.2 hq (by norm_num) (by norm_num)
  linarith only [hmin, h.four rfl, h.bp]

private lemma threeLower (h : PathData 3 a b) (hc : level 3 a b ≤ 2.08) :
    1.83 ≤ level 3 b a := by
  have hp : 0 < 3+b := by linarith only [h.bp]
  have hb := h.shortB (by linarith only [h.ap])
  have hq : 2/9 ≤ 1/(3+b) := (le_div_iff₀ hp).mpr (by linarith only [hb])
  have ha : 0.538 ≤ a := paramLower h.ap hc hq (by norm_num) (by norm_num)
  have hprod := (h.three rfl).2
  have hb' : b ≤ 0.651 := by
    linarith only [hprod, mul_le_mul_of_nonneg_left ha h.bp.le]
  have hq' : 0.27 ≤ 1/(3+b) := (le_div_iff₀ hp).mpr (by linarith only [hb'])
  have ha' : 0.552 ≤ a := paramLower h.ap hc hq' (by norm_num) (by norm_num)
  have hi : 1+a ≤ 1.001*(1/b) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ h.bp, mul_comm]
    exact hprod
  -- This linear lower bound loses less than the gain in (1+a)/1.001.
  have hj : 0.28 - 0.1*(a-0.552) ≤ 1/(3+a) := by
    apply (le_div_iff₀ (by linarith only [h.ap] : 0 < 3+a)).mpr
    linarith only [ha', mul_le_mul_of_nonneg_left ha' h.ap.le]
  unfold level
  linarith only [hi, hj, ha']

private lemma threeUpper (h : PathData 3 a b) (hs : 4.2 ≤ 3+a+b) :
    level 3 a b ≤ 2.08 := by
  have hp : 0 < 3+b := by linarith only [h.bp]
  unfold level
  by_cases ha : 0.6 ≤ a
  · have hi : 1/a ≤ 1.7 := (div_le_iff₀ h.ap).mpr (by linarith only [ha])
    have hj : 1/(3+b) ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith only [h.bp])
    linarith only [hi, hj]
  · have hb : 0.6 ≤ b := by linarith only [hs, ha]
    have ha' : 0.556 ≤ a := by
      apply le_of_not_gt
      intro ht
      have hsum : 1.2-a ≤ b := by linarith only [hs]
      have hmul := mul_le_mul_of_nonneg_right hsum (by linarith only [h.ap] : 0 ≤ 1+a)
      linarith only [hmul, (h.three rfl).2, ht, mul_le_mul_of_nonneg_left ht.le h.ap.le]
    have hi : 1/a ≤ 1.8 := (div_le_iff₀ h.ap).mpr (by linarith only [ha'])
    have hj : 1/(3+b) ≤ 0.28 := (div_le_iff₀ hp).mpr (by linarith only [hb])
    linarith only [hi, hj]

lemma PathData.long (h : PathData L a b) (hl : 4.2 ≤ L+a+b) :
    L = 3 ∧ central (level L a b) ∧ central (level L b a) := by
  rcases h.len with rfl | rfl | rfl | rfl
  · have ha := h.shortA (by linarith only [hl, h.am])
    have hb := h.shortB (by linarith only [hl, h.bm])
    exfalso
    linarith only [hl, ha, hb]
  · have ha := h.shortA (by linarith only [h.bp])
    have hb := h.shortB (by linarith only [h.ap])
    exfalso
    linarith only [hl, h.two rfl, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · have h' := reverseData h
    have ha := threeUpper h hl
    have hb := threeUpper h' (by linarith only [hl])
    exact ⟨rfl, ⟨threeLower h' hb, ha⟩, ⟨threeLower h ha, hb⟩⟩
  · exfalso
    linarith only [hl, h.four rfl]

lemma PathData.mixed (h : PathData L a b) (ha : central (level L a b))
    (hb : ¬central (level L b a)) : MixedRange L a (1/(L+b)) := by
  rcases h.len with rfl | rfl | rfl | rfl
  · have hp : 0 < 1+b := by linarith only [h.bp]
    have hq : 1/3 ≤ 1/(1+b) := (le_div_iff₀ hp).mpr (by linarith only [h.bm])
    exact Or.inl ⟨rfl, paramLower h.ap ha.2 hq (by norm_num) (by norm_num), hq,
      (div_le_iff₀ hp).mpr (by linarith only [h.bp])⟩
  · have hp : 0 < 2+b := by linarith only [h.bp]
    have hb' := h.shortB (by linarith only [h.ap])
    have hq : 2/7 ≤ 1/(2+b) := (le_div_iff₀ hp).mpr (by linarith only [hb'])
    exact Or.inr (Or.inl ⟨rfl, paramLower h.ap ha.2 hq (by norm_num) (by norm_num), hq,
      (div_le_iff₀ hp).mpr (by linarith only [h.bp])⟩)
  · have hc : 2.08 < level 3 b a := lt_of_not_ge fun he => hb ⟨threeLower h ha.2, he⟩
    have hi : 1/(3+a) ≤ 1/3 :=
      (div_le_iff₀ (by linarith only [h.ap] : 0 < 3+a)).mpr (by linarith only [h.ap])
    have hb' : b ≤ 0.58 := paramUpper h.bp hc.le hi (by norm_num) (by norm_num)
    have hp : 0 < 3+b := by linarith only [h.bp]
    have hq : 0.279 ≤ 1/(3+b) := (le_div_iff₀ hp).mpr (by linarith only [hb'])
    exact Or.inr (Or.inr ⟨rfl, paramLower h.ap ha.2 hq (by norm_num) (by norm_num), hq,
      (div_le_iff₀ hp).mpr (by linarith only [h.bp])⟩)
  · exact (fourExcluded h ha).elim

-- First bound the incoming weight using b ≥ 0.48, then use both levels to refine b.
private lemma bothBound (h : PathData L a b) (ha : central (level L a b))
    (hb : central (level L b a)) (p x q y : ℝ) {r : ℝ}
    (hL : 0 < L) (hp : 0 ≤ p) (hp' : p < 1.83) (hpL : 1 ≤ p*(L+0.48))
    (hx : 1 ≤ (1.83-p)*x) (hq : 0 ≤ q) (hq' : q < 2.08) (hqx : q*(L+x) ≤ 1)
    (hy : (2.08-q)*y ≤ 1) (hr : 0 ≤ r) (hry : 1 ≤ r*(L+y)) :
    1/(L+b) ≤ r := by
  have hLa := add_pos hL h.ap
  have hLb := add_pos hL h.bp
  have hmin : 0.48 ≤ b :=
    paramLower h.bp hb.2 (div_nonneg zero_le_one hLa.le) (by norm_num) (by norm_num)
  have hfirst : 1/(L+b) ≤ p := by
    apply (div_le_iff₀ hLb).mpr
    linarith only [hpL, mul_le_mul_of_nonneg_left hmin hp]
  have hmax := paramUpper h.ap ha.1 hfirst hp' hx
  have hsecond : q ≤ 1/(L+a) := by
    apply (le_div_iff₀ hLa).mpr
    linarith only [hqx, mul_le_mul_of_nonneg_left hmax hq]
  have hmin' := paramLower h.bp hb.2 hsecond hq' hy
  apply (div_le_iff₀ hLb).mpr
  linarith only [hry, mul_le_mul_of_nonneg_left hmin' hr]

lemma PathData.both (h : PathData L a b) (ha : central (level L a b))
    (hb : central (level L b a)) :
    (L = 1 ∧ 1/(L+b) ≤ 0.61) ∨ (L = 2 ∧ 1/(L+b) ≤ 0.39) ∨
    (L = 3 ∧ 1/(L+b) ≤ 0.282) := by
  rcases h.len with rfl | rfl | rfl | rfl
  · refine Or.inl ⟨rfl, ?_⟩
    apply bothBound h ha hb 0.676 0.87 0.534 0.645 <;> norm_num
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    apply bothBound h ha hb 0.404 0.71 0.369 0.58 <;> norm_num
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    apply bothBound h ha hb 0.288 0.65 0.273 0.55 <;> norm_num
  · exact (fourExcluded h ha).elim

end WalkExtrema.Graph


noncomputable section
namespace WalkExtrema.Graph

private lemma surplus_test {L a b q : ℝ} (ha : b ≤ a) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hL : L*q ≤ 1) (w : ℝ)
    (h : 42*(1-L*q) < (42-10*L-w)*(1+b*q)) : w < surplus L a q := by
  have hd : 0 < 1+b*q := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb hq)
  have hdiv : 42*(1-L*q)/(1+a*q) ≤ 42*(1-L*q)/(1+b*q) :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr hL)) hd
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha hq))
  exact lt_sub_comm.mpr (hdiv.trans_lt ((div_lt_iff₀ hd).mpr h))

private lemma interval_product {r q s : ℝ} (lo : r ≤ q) (hi : q ≤ s) :
    0 ≤ (q-r)*(s-q) :=
  mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)

private lemma share_one {a q : ℝ} (ha : 0.57 ≤ a) (lo : 1/3 ≤ q) (hi : q ≤ 1) :
    6 < surplus 1 a q ∧ 6 + 30*(q-0.282) < surplus 1 a q ∧
    (surplus 1 a q ≤ 12 → 6 + 44*(q-0.282) < surplus 1 a q) := by
  have test := surplus_test (L := 1) (q := q) ha (by norm_num)
    (by linarith only [lo]) (by linarith only [hi])
  have h30 : 6 + 30*(q-0.282) < surplus 1 a q := by
    apply test
    have h := interval_product lo hi
    ring_nf at h ⊢
    linarith only [lo, hi, h]
  refine ⟨?_, h30, ?_⟩
  · norm_num at h30
    linarith only [lo, h30]
  intro hw
  have cut : q ≤ 0.42 := by
    apply le_of_not_gt
    intro h
    apply not_lt_of_ge hw
    apply test
    ring_nf at h ⊢
    linarith only [h]
  apply test
  have h := interval_product lo cut
  ring_nf at h ⊢
  linarith only [lo, cut, h]

private lemma share_two {a q : ℝ} (ha : 0.55 ≤ a) (lo : 2/7 ≤ q) (hi : q ≤ 1/2) :
    6 < surplus 2 a q ∧ 6 + 30*(q-0.282) < surplus 2 a q ∧
    (surplus 2 a q ≤ 12 → 6 + 44*(q-0.282) < surplus 2 a q) := by
  have test := surplus_test (L := 2) (q := q) ha (by norm_num)
    (by linarith only [lo]) (by linarith only [hi])
  have h30 : 6 + 30*(q-0.282) < surplus 2 a q := by
    apply test
    have h := interval_product lo hi
    ring_nf at h ⊢
    linarith only [lo, hi, h]
  refine ⟨?_, h30, ?_⟩
  · norm_num at h30
    linarith only [lo, h30]
  intro hw
  have cut : q ≤ 0.42 := by
    apply le_of_not_gt
    intro h
    apply not_lt_of_ge hw
    apply test
    ring_nf at h ⊢
    linarith only [h]
  apply test
  have h := interval_product lo cut
  ring_nf at h ⊢
  linarith only [lo, cut, h]

private lemma share_three {a q : ℝ} (ha : 0.54 ≤ a) (lo : 0.279 ≤ q) (hi : q ≤ 1/3) :
    6 < surplus 3 a q ∧ 6 + 30*(q-0.282) < surplus 3 a q ∧
    (surplus 3 a q ≤ 12 → 6 + 44*(q-0.282) < surplus 3 a q) := by
  norm_num at lo
  have test := surplus_test (L := 3) (q := q) ha (by norm_num)
    (by linarith only [lo]) (by linarith only [hi])
  have h := interval_product lo hi
  ring_nf at h
  refine ⟨?_, ?_, fun _ => ?_⟩
  · apply test
    ring_nf
    linarith only [lo]
  · apply test
    ring_nf
    linarith only [lo, hi, h]
  · apply test
    ring_nf
    linarith only [lo, hi, h]

lemma mixed_share {L a q : ℝ} (hr : MixedRange L a q) :
    6 < surplus L a q ∧ 6 + 30*(q-0.282) < surplus L a q ∧
    (surplus L a q ≤ 12 → 6 + 44*(q-0.282) < surplus L a q) := by
  rcases hr with ⟨rfl, ha, lo, hi⟩ | ⟨rfl, ha, lo, hi⟩ | ⟨rfl, ha, lo, hi⟩
  · exact share_one ha lo hi
  · exact share_two ha lo hi
  · exact share_three ha lo hi

private lemma affine_sum {α : Type*} (S : Finset α) (q w : α → ℝ) (m : ℝ)
    (h : ∀ x ∈ S, 6 + m*(q x-0.282) ≤ w x) :
    (S.card : ℝ)*6 + m*((∑ x ∈ S, q x) - (S.card : ℝ)*0.282) ≤ ∑ x ∈ S, w x := by
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  simpa only [Finset.sum_const, nsmul_eq_mul] using hs

private lemma share_excess {α : Type*} (S : Finset α) (w : α → ℝ)
    (h : ∀ x ∈ S, 6 ≤ w x) (he : ∑ x ∈ S, w x ≤ 42) {x : α} (hx : x ∈ S) :
    w x - 6 ≤ 42 - (S.card : ℝ)*6 := by
  have hs := Finset.single_le_sum (f := fun y => w y - 6)
    (fun y hy => sub_nonneg.mpr (h y hy)) hx
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  exact hs.trans (sub_le_sub he le_rfl)

private lemma central_card {α : Type*} (S : Finset α) (q w : α → ℝ)
    (hc : central (∑ x ∈ S, q x))
    (hw : ∀ x ∈ S, 6 ≤ w x ∧ 6+30*(q x-0.282) ≤ w x ∧
      (w x ≤ 12 → 6+44*(q x-0.282) ≤ w x))
    (he : ∑ x ∈ S, w x ≤ 42) : S.card = 7 := by
  have base : ∀ x ∈ S, 6 ≤ w x := fun x hx => (hw x hx).1
  have hlow := hc.1
  norm_num at hlow
  have hmin := Finset.sum_le_sum base
  rw [Finset.sum_const, nsmul_eq_mul] at hmin
  have upper : S.card ≤ 7 := by
    have h : (S.card : ℝ) ≤ 7 := by linarith only [hmin, he]
    exact_mod_cast h
  have lower : 6 ≤ S.card := by
    have hs := affine_sum S q w 30 (fun x hx => (hw x hx).2.1)
    norm_num at hs
    have h : (5 : ℝ) < S.card := by linarith only [hs, hlow, he]
    have hn : 5 < S.card := by exact_mod_cast h
    exact Nat.succ_le_of_lt hn
  rcases lower.eq_or_lt with h | h
  · have hs := affine_sum S q w 44 (by
      intro x hx
      apply (hw x hx).2.2
      have hx' := share_excess S w base he hx
      rw [← h] at hx'
      norm_num at hx'
      linarith only [hx'])
    rw [← h] at hs
    norm_num at hs
    linarith only [hs, hlow, he]
  · exact le_antisymm upper (Nat.succ_le_of_lt h)

lemma central_total {α : Type*} (S : Finset α) (q w : α → ℝ)
    (hc : central (∑ x ∈ S, q x))
    (hw : ∀ x ∈ S, 6 ≤ w x ∧ 6+30*(q x-0.282) ≤ w x ∧
      (w x ≤ 12 → 6+44*(q x-0.282) ≤ w x)) : 42 ≤ ∑ x ∈ S, w x := by
  apply le_of_not_gt
  intro h
  have hd := central_card S q w hc hw h.le
  have base : ∀ x ∈ S, 6 ≤ w x := fun x hx => (hw x hx).1
  have hs := Finset.sum_le_sum base
  rw [Finset.sum_const, nsmul_eq_mul, hd] at hs
  norm_num at hs
  exact h.not_ge hs

lemma central_exact {α : Type*} (S : Finset α) (q w : α → ℝ)
    (hc : central (∑ x ∈ S, q x))
    (hw : ∀ x ∈ S, 6 ≤ w x ∧ 6+30*(q x-0.282) ≤ w x ∧
      (w x ≤ 12 → 6+44*(q x-0.282) ≤ w x))
    (he : ∑ x ∈ S, w x = 42) : S.card = 7 ∧ ∀ x ∈ S, w x = 6 := by
  have hd := central_card S q w hc hw he.le
  refine ⟨hd, ?_⟩
  intro x hx
  have hs := share_excess S w (fun y hy => (hw y hy).1) he.le hx
  rw [hd] at hs
  norm_num at hs
  exact le_antisymm (by linarith only [hs]) (hw x hx).1

end WalkExtrema.Graph
