import SSIDefs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SSI
open Finset

variable {α : Type}

abbrev cube (a : α → ℝ) (r : ℝ) : Prop := ∀ i, |a i| ≤ r
noncomputable def tail [Fintype α] (w : α → ℝ) (q t : ℝ) : Finset α :=
  univ.filter fun i => w i ≤ q * t^2

private theorem share_bounds {w : α → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A T : Finset α} (h : A ⊆ T) :
    0 ≤ W w A / W w T ∧ W w A / W w T ≤ 1 ∧ W w A / W w T * W w T = W w A := by
  have hA : 0 ≤ W w A := sum_nonneg fun i _ => hw i
  have hAT : W w A ≤ W w T := sum_le_sum_of_subset_of_nonneg h fun i _ _ => hw i
  rcases (hA.trans hAT).eq_or_lt with hz | hp
  · have ha : W w A = 0 := le_antisymm (hAT.trans hz.ge) hA
    simp [ha]
  · exact ⟨div_nonneg hA hp.le, (div_le_one hp).mpr hAT, div_mul_cancel₀ _ hp.ne'⟩

private noncomputable def gap (w : α → ℝ) (p : Finset α → ℝ) (T A : Finset α) : ℝ :=
  p A - W w A / W w T * p T

private theorem gap_split [DecidableEq α] (w : α → ℝ) {p : Finset α → ℝ}
    (hadd : ∀ A B, Disjoint A B → p (A ∪ B) = p A + p B)
    (T : Finset α) {A U : Finset α} (h : U ⊆ A) :
    gap w p T A = gap w p T (A \ U) + gap w p T U := by
  have hp := hadd (A \ U) U sdiff_disjoint
  have hw : W w (A \ U ∪ U) = W w (A \ U) + W w U := sum_union sdiff_disjoint
  rw [sdiff_union_of_subset h] at hp hw
  unfold gap
  rw [hp, hw, add_div, add_mul]
  ring

private theorem gap_normalize {w : α → ℝ} {p : Finset α → ℝ} {T A : Finset α}
    {t : ℝ} (ht : 0 < t) (htW : t ≤ W w T)
    (h : |W w T * p A - W w A * p T| ≤ 18*t*(2*W w T) + 4*t^2) :
    |gap w p T A| ≤ 40*t := by
  have hW := ht.trans_le htW
  have he : W w T * gap w p T A = W w T * p A - W w A * p T := by
    unfold gap
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hW.ne']
  rw [← he, abs_mul, abs_of_pos hW] at h
  apply (mul_le_mul_iff_right₀ hW).mp
  linarith only [h, mul_le_mul_of_nonneg_left htW ht.le]

private theorem gap_full (w : α → ℝ) (p : Finset α → ℝ) {T : Finset α}
    (h : 0 < W w T) : gap w p T T = 0 := by
  simp [gap, h.ne']

private theorem next_mass [DecidableEq α] {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) {p : Finset α → ℝ}
    (hadd : ∀ A B, Disjoint A B → p (A ∪ B) = p A + p B)
    {T U : Finset α} (hu : U ⊆ T) (hW : 0 < W w T)
    {θ t : ℝ} (ht : t ≤ θ) (hm : p T ≤ W w T + 80*(θ-t))
    (hb : |gap w p T (T \ U)| ≤ 40*t) :
    p U ≤ W w U + 80*(θ-t/2) := by
  have hs := gap_split w hadd T hu
  rw [gap_full w p hW] at hs
  have hg : gap w p T U ≤ 40*t := by linarith only [hs, (abs_le.mp hb).1]
  obtain ⟨hr, hr', he⟩ := share_bounds hw hu
  unfold gap at hg
  linarith only [hg, mul_le_mul_of_nonneg_left hm hr, he,
    mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr ht)]

-- The two disjoint pieces of the band enter with opposite signs and
-- absolute coefficients summing to one.
private theorem gap_increment [DecidableEq α] {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) {p : Finset α → ℝ}
    (hadd : ∀ A B, Disjoint A B → p (A ∪ B) = p A + p B)
    (E : Finset α) {T U : Finset α} (hu : U ⊆ T) (hW : 0 < W w T)
    {t : ℝ} (hb : ∀ A ⊆ T \ U, |gap w p T A| ≤ 40*t) :
    |gap w p T (E ∩ T) - gap w p U (E ∩ U)| ≤ 40*t := by
  let B := T \ U
  let C := (E ∩ T) \ (E ∩ U)
  have hc : C ⊆ B := by
    intro i hi
    obtain ⟨hit, hni⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp hit).2,
      fun hiu => hni (mem_inter.mpr ⟨(mem_inter.mp hit).1, hiu⟩)⟩
  let r := W w (E ∩ U) / W w U
  obtain ⟨hr, hr', he⟩ := share_bounds hw (inter_subset_right (s₁ := E) (s₂ := U))
  have hrw : r * (W w U / W w T) = W w (E ∩ U) / W w T := by
    rw [← mul_div_assoc, show r * W w U = W w (E ∩ U) from he]
  have hsmall : gap w p T (E ∩ U) = gap w p U (E ∩ U) + r * gap w p T U := by
    unfold gap
    rw [mul_sub r, ← mul_assoc r, hrw]
    dsimp [r]
    ring
  have hs : gap w p T B + gap w p T U = 0 :=
    (gap_split w hadd T hu).symm.trans (gap_full w p hW)
  rw [gap_split w hadd T hc] at hs
  have hE : gap w p T (E ∩ T) = gap w p T C + gap w p T (E ∩ U) :=
    gap_split w hadd T (inter_subset_inter_left hu)
  have hi : gap w p T (E ∩ T) - gap w p U (E ∩ U) =
      (1-r) * gap w p T C - r * gap w p T (B \ C) := by
    rw [hE, hsmall]
    linarith only [congrArg (r * ·) hs]
  have hn : 0 ≤ 1-r := sub_nonneg.mpr hr'
  rw [hi]
  calc
    _ ≤ |(1-r) * gap w p T C| + |r * gap w p T (B \ C)| := abs_sub _ _
    _ ≤ (1-r) * (40*t) + r * (40*t) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg (show 0 ≤ r from hr)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb C hc) hn)
        (mul_le_mul_of_nonneg_left (hb (B \ C) sdiff_subset) hr)
    _ = 40*t := by ring

private theorem tail_bound [Fintype α] (w : α → ℝ) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    W w (tail w q t) ≤ (Fintype.card α : ℝ) * q * t^2 := by
  calc
    _ ≤ ∑ _i ∈ tail w q t, q * t^2 := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ ∑ _i : α, q * t^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, mul_assoc]

variable [DecidableEq α] [Fintype α]

theorem recur_estimate (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (q θ : ℝ) (hq : 0 < q) (hθ : 0 < θ) (hθ' : θ ≤ 1/256)
    (hδ : ∀ i, w i ≤ q * θ^2)
    (P : (α → ℝ) → Finset α → ℝ)
    (hadd : ∀ a A B, Disjoint A B → P a (A ∪ B) = P a A + P a B)
    (hpos : ∀ a, cube a (q/64) → ∀ A, 0 ≤ P a A)
    (hfull : ∀ a, cube a (q/64) → P a univ ≤ 1)
    (hcmp : ∀ (t M : ℝ), 0 < t → t ≤ θ → 0 ≤ M →
      (∀ a, cube a (q*t/2) → P a (tail w q t) ≤ M) →
      ∀ a, cube a (q*t/4) →
      ∀ A ⊆ tail w q t \ tail w q (t/2),
      |W w (tail w q t) * P a A - W w A * P a (tail w q t)| ≤ 18*t*M + 4*t^2)
    (E : Finset α) :
    |P 0 E - W w E * P 0 univ| ≤ 240*θ := by
  have zero_cube {r : ℝ} (hr : 0 ≤ r) : cube (0 : α → ℝ) r := by
    intro i
    simpa only [Pi.zero_apply, abs_zero] using hr
  have hp := hpos 0 (zero_cube (by positivity))
  have step (n : ℕ) : ∀ t : ℝ, 0 < t → t ≤ θ →
      (Fintype.card α : ℝ) * q * t^2 ≤ ((n : ℝ)+1)*80*θ →
      (∀ a, cube a (q*t/2) → P a (tail w q t) ≤ W w (tail w q t) + 80*(θ-t)) →
      |gap w (P 0) (tail w q t) (E ∩ tail w q t)| ≤ 160*θ + 80*t := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t ht htθ hn hm
      let T := tail w q t
      let U := tail w q (t/2)
      by_cases stop : W w T ≤ 80*θ
      · have hpt : P 0 T ≤ 160*θ := by
          have hm0 : P 0 T ≤ W w T + 80*(θ-t) := hm 0 (zero_cube (by positivity))
          linarith only [hm0, stop, ht]
        have hsub : E ∩ T ⊆ T := inter_subset_right
        have he : P 0 (E ∩ T) ≤ P 0 T := by
          have hs := hadd 0 (T \ (E ∩ T)) (E ∩ T) sdiff_disjoint
          rw [sdiff_union_of_subset hsub] at hs
          exact hs.symm ▸ le_add_of_nonneg_left (hp _)
        obtain ⟨hr, hr', _⟩ := share_bounds hw hsub
        change |P 0 (E ∩ T) - W w (E ∩ T) / W w T * P 0 T| ≤ _
        apply abs_le.mpr
        constructor
        · linarith only [hp (E ∩ T), mul_le_mul_of_nonneg_right hr' (hp T), hpt, ht]
        · linarith only [he, hpt, ht, mul_nonneg hr (hp T)]
      have hlarge : 80*θ < W w T := lt_of_not_ge stop
      have htW : t ≤ W w T := by linarith only [htθ, hθ, hlarge]
      have hW := ht.trans_le htW
      have hu : U ⊆ T := by
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg t]) hq.le
      have htwo : ∀ a, cube a (q*t/2) → P a T ≤ 2*W w T := by
        intro a ha
        have hm' : P a T ≤ W w T + 80*(θ-t) := hm a ha
        linarith only [hm', hlarge, ht]
      have hb (a : α → ℝ) (ha : cube a (q*t/4)) (A : Finset α) (hA : A ⊆ T \ U) :
          |gap w (P a) T A| ≤ 40*t :=
        gap_normalize ht htW (hcmp t (2*W w T) ht htθ (by positivity) htwo a ha A hA)
      have hm' : ∀ a, cube a (q*(t/2)/2) → P a U ≤ W w U + 80*(θ-t/2) := by
        intro a ha
        rw [show q*(t/2)/2 = q*t/4 by ring] at ha
        exact next_mass hw (hadd a) hu hW htθ
          (hm a (fun i => (ha i).trans (by linarith only [mul_pos hq ht])))
          (hb a ha _ Subset.rfl)
      have hinc := gap_increment hw (hadd 0) E hu hW (hb 0 (zero_cube (by positivity)))
      cases n with
      | zero =>
        have hbound : W w T ≤ ((0 : ℕ) + 1 : ℝ)*80*θ := (tail_bound w hq t).trans hn
        norm_num at hbound
        exact (stop hbound).elim
      | succ k =>
        rw [Nat.cast_succ] at hn
        have hn' : (Fintype.card α : ℝ) * q * (t/2)^2 ≤ ((k : ℝ)+1)*80*θ := by
          linarith only [hn, hθ, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hθ.le]
        have hrec : |gap w (P 0) U (E ∩ U)| ≤ 160*θ + 80*(t/2) :=
          ih k (Nat.lt_succ_self k) (t/2) (by positivity) (by linarith only [ht, htθ]) hn' hm'
        change |gap w (P 0) T (E ∩ T)| ≤ _
        obtain ⟨hl, hu'⟩ := abs_le.mp hinc
        obtain ⟨hl', hu''⟩ := abs_le.mp hrec
        exact abs_le.mpr ⟨by linarith only [hl, hl'], by linarith only [hu', hu'']⟩
  have htall : tail w q θ = univ := by
    ext i
    simp [tail, hδ i]
  obtain ⟨n, hn⟩ := exists_nat_gt ((Fintype.card α : ℝ) * q * θ^2 / (80*θ))
  have hbudget : (Fintype.card α : ℝ) * q * θ^2 ≤ ((n : ℝ)+1)*80*θ := by
    linarith only [(div_lt_iff₀ (by positivity : 0 < 80*θ)).mp hn, hθ]
  have hi := step n θ hθ le_rfl hbudget
  rw [htall, inter_univ, h1] at hi
  have hinit : ∀ a, cube a (q*θ/2) → P a univ ≤ 1 + 80*(θ-θ) := by
    intro a ha
    have hc : cube a (q/64) := fun i =>
      (ha i).trans (by linarith only [mul_le_mul_of_nonneg_left hθ' hq.le, hq])
    simpa using hfull a hc
  have h := hi hinit
  unfold gap at h
  rw [h1, div_one, show 160*θ + 80*θ = 240*θ by ring] at h
  exact h

end SSI

#print axioms SSI.recur_estimate
