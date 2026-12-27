import SevenMarginals

/-! Comparison for remaining collection times and their first variation. -/

namespace SevenCoupons
noncomputable section
open Finset

abbrev Region := Finset Point
abbrev Value := Region → ℝ

def transit (p : Law) (V : Value) (s : Region) : ℝ :=
  avg p fun x => V (s ∩ x.val)

def loss (p : Law) (V : Value) (s : Region) : ℝ := V s - transit p V s

def indicator (s : Region) : ℝ := if s.Nonempty then 1 else 0

structure Clock (p : Law) (R : Value) : Prop where
  valid : Distribution p
  empty : R ∅ = 0
  recurs : ∀ s, loss p R s = indicator s

structure Second (p : Law) (R G : Value) : Prop where
  empty : G ∅ = 0
  recurs : ∀ s, loss p G s = R s

theorem indicator_zero : indicator ∅ = 0 := by simp [indicator]

theorem indicator_one (s : Region) (h : s ≠ ∅) : indicator s = 1 :=
  ite_eq_left (nonempty_iff_ne_empty.mpr h)

theorem indicator_nonneg (s : Region) : 0 ≤ indicator s := by
  unfold indicator
  split <;> norm_num

theorem transit_bound (p : Law) (hp : Distribution p) (V : Value) (s : Region)
    (b : ℝ) (h : ∀ t, V t ≤ b) : transit p V s ≤ b := by
  calc
    transit p V s ≤ avg p (fun _ => b) :=
      sum_le_sum (s := (univ : Finset Triple)) fun x _ => mul_le_mul_of_nonneg_left (h (s ∩ x.val)) (hp.nonneg x)
    _ = b := avg_const p hp.total _

theorem loss_sub (p : Law) (V W : Value) (s : Region) :
    loss p (fun t => V t - W t) s = loss p V s - loss p W s := by
  unfold loss transit
  rw [avg_sub]
  ring

theorem loss_add (p : Law) (V W : Value) (s : Region) :
    loss p (fun t => V t + W t) s = loss p V s + loss p W s := by
  unfold loss transit
  rw [avg_add]
  ring

theorem loss_mul (p : Law) (a : ℝ) (V : Value) (s : Region) :
    loss p (fun t => a * V t) s = a * loss p V s := by
  unfold loss transit
  rw [avg_scale]
  ring

theorem clock_nonneg (p : Law) (R : Value) (h : Clock p R) (s : Region) : 0 ≤ R s := by
  obtain ⟨t,_,ht⟩ := exists_min_image (univ : Finset Region) R univ_nonempty
  refine le_trans ?_ (ht s (mem_univ s))
  by_cases he : t = ∅
  · rw [he,h.empty]
  have hb : R t ≤ transit p R t := by
    calc
      R t = avg p (fun _ => R t) := (avg_const p h.valid.total _).symm
      _ ≤ transit p R t := sum_le_sum (s := (univ : Finset Triple)) fun x _ =>
        mul_le_mul_of_nonneg_left (ht (t ∩ x.val) (mem_univ _)) (h.valid.nonneg x)
  have hd := h.recurs t
  rw [indicator_one _ he, loss] at hd
  linarith

theorem comparison (p : Law) (R : Value) (h : Clock p R) (V W : Value)
    (he : V ∅ ≤ W ∅) (hd : ∀ s, loss p V s ≤ loss p W s) (s : Region) :
    V s ≤ W s := by
  by_contra! hs
  let e := (V s-W s)/(R s+1)
  have hr : 0 < R s+1 := by linarith [clock_nonneg p R h s]
  have he₁ : 0 < e := div_pos (sub_pos.mpr hs) hr
  have he₂ : e*(R s+1) = V s-W s := div_mul_cancel₀ _ hr.ne'
  let Z : Value := fun u => (V u - W u) - e * R u
  have hz : 0 < Z s := by dsimp only [Z]; linarith
  obtain ⟨t,_,ht⟩ := exists_max_image (univ : Finset Region) Z univ_nonempty
  have ht₀ := hz.trans_le (ht s (mem_univ _))
  have hn : t ≠ ∅ := by
    intro ha
    rw [ha] at ht₀
    dsimp only [Z] at ht₀
    rw [h.empty, mul_zero, sub_zero] at ht₀
    exact (not_lt_of_ge he) (sub_pos.mp ht₀)
  have hx : 0 ≤ loss p Z t :=
    sub_nonneg.mpr (transit_bound _ h.valid _ _ _ (fun u => ht u (mem_univ _)))
  dsimp only [Z] at hx
  rw [loss_sub,loss_sub,loss_mul,h.recurs,indicator_one _ hn] at hx
  linarith [hd t]

def restrictV (V : Value) (a : Region) : Value := fun s => V (s ∩ a)

theorem loss_restrict (p : Law) (V : Value) (a s : Region) :
    loss p (restrictV V a) s = loss p V (s ∩ a) := by
  unfold loss transit restrictV
  congr 1
  apply congrArg (avg p)
  funext x
  rw [inter_assoc,inter_comm x.val,← inter_assoc]

theorem clock_mono (p : Law) (R : Value) (h : Clock p R) {s t : Region}
    (hst : s ⊆ t) : R s ≤ R t := by
  have hd : ∀ u, loss p (restrictV R s) u ≤ loss p (restrictV R t) u := by
    intro u
    rw [loss_restrict,loss_restrict,h.recurs,h.recurs]
    by_cases he : (u ∩ s).Nonempty
    · have he' : (u ∩ t).Nonempty := he.mono (inter_subset_inter (Subset.refl _) hst)
      simp [indicator,he,he']
    · have h0 : indicator (u ∩ s) = 0 := ite_eq_right he
      rw [h0]
      exact indicator_nonneg _
  simpa only [restrictV,univ_inter] using
    comparison p R h _ _ (by simp [restrictV]) hd univ

theorem second_nonneg (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (s : Region) : 0 ≤ G s := by
  apply comparison p R h (fun _ => 0) G (by simp [g.empty]) _ s
  intro u
  rw [g.recurs]
  simpa [loss, transit, avg] using clock_nonneg p R h u

theorem second_upper (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (s : Region) : G s ≤ R s ^ 2 := by
  have hd : ∀ u, loss p (restrictV G s) u ≤ loss p (fun t => R s * restrictV R s t) u := by
    intro u
    rw [loss_mul,loss_restrict,loss_restrict,g.recurs,h.recurs]
    by_cases he : u ∩ s = ∅
    · simp [he,h.empty,indicator_zero]
    rw [indicator_one _ he,mul_one]
    exact clock_mono p R h inter_subset_right
  simpa only [restrictV,univ_inter,sq] using
    comparison p R h _ _ (by simp [restrictV,g.empty,h.empty]) hd univ

theorem clock_range (p : Law) (R : Value) (h : Clock p R) (hr : R univ ≤ 297/100)
    (s : Region) : 0 ≤ R s ∧ R s ≤ 3 :=
  ⟨clock_nonneg p R h s, (clock_mono p R h (subset_univ s)).trans (by linarith)⟩

theorem second_range (p : Law) (R G : Value) (h : Clock p R) (g : Second p R G)
    (hr : R univ ≤ 297/100) (s : Region) : 0 ≤ G s ∧ G s ≤ 9 := by
  have hs := clock_range p R h hr s
  exact ⟨second_nonneg p R G h g s, (second_upper p R G h g s).trans (by nlinarith)⟩

theorem cheap_triple (p : Law) (R : Value) (h : Clock p R) (hr : R univ ≤ 297/100) :
    ∃ x : Triple, 0 < p x ∧ R x.val ≤ 197/100 := by
  have hm := h.recurs univ
  have hn : (univ : Region).Nonempty := univ_nonempty
  simp only [loss,transit,univ_inter,indicator,ite_eq_left hn] at hm
  by_contra! hf
  have hs : ∃ x, 0 < p x ∧ 0 < (1:ℝ) := avg_exists p (fun _ => 1) h.valid
    (by rw [avg_const p h.valid.total]; norm_num)
  obtain ⟨x,hx,_⟩ := hs
  have ht : 0 < avg p (fun z => R z.val - 197/100) := by
    have he : avg p (fun z => max (R z.val - 197/100) 0) =
        avg p (fun z => R z.val - 197/100) :=
      avg_active p _ _ h.valid (fun z hz => max_eq_left (sub_nonneg.mpr (hf z hz).le))
    rw [← he]
    exact avg_at p _ h.valid (fun z => le_max_right _ _) x hx
      ((sub_pos.mpr (hf x hx)).trans_le (le_max_left _ _))
  rw [avg_sub,avg_const p h.valid.total] at ht
  linarith

end
end SevenCoupons
