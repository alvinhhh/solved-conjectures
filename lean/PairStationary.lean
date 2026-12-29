import PairCurves

/-! Complementary charges for a row of two choices. -/
namespace DegreeGap.Pair
open Set
noncomputable section

def start (x : ℝ) := if x ≤ 1 then 0 else value envelope x

def share (b : ℝ) (x : ℝ) :=
  if x ≤ b then start x else 1-start (2*b-x)

variable {b x y a : ℝ}

theorem start_val (hx : x ∈ band) : start x = value envelope x := by
  rcases hx.1.eq_or_lt with he|hl
  · subst x; simp [start,value]
  · exact ite_eq_right (not_le.mpr hl)

theorem Root.start_range (h : Root b) (hx : x ≤ b) : 0 ≤ start x ∧ start x ≤ 1/2 := by
  rcases le_total x 1 with hl|hl
  · rw [start, ite_eq_left hl]; constructor <;> norm_num
  · have hB : x ∈ band := ⟨hl,hx.trans h.loc.2⟩
    rw [start_val hB]
    exact ⟨envelope_slope.vlo hB,h.raw hB hx⟩

theorem Root.start_mid (h : Root b) : start b = 1/2 := (start_val h.loc).trans h.half

theorem Root.share_range (h : Root b) (x : ℝ) : 0 ≤ share b x ∧ share b x ≤ 1 := by
  rw [share]
  split
  · rename_i hx
    obtain ⟨h₀,h₁⟩ := h.start_range hx
    exact ⟨h₀,by linarith only [h₁]⟩
  · rename_i hx
    obtain ⟨h₀,h₁⟩ := h.start_range (show 2*b-x ≤ b by linarith only [hx])
    constructor <;> linarith only [h₀,h₁]

theorem Root.symm (h : Root b) (x : ℝ) : share b x + share b (2*b-x) = 1 := by
  rw [share,share,show 2*b-(2*b-x)=x by ring]
  rcases lt_trichotomy x b with he|he|he
  · rw [ite_eq_left he.le,ite_eq_right (by linarith : ¬2*b-x ≤ b)];ring
  · subst x;rw [show 2*b-b=b by ring,ite_eq_left le_rfl,h.start_mid];ring
  · rw [ite_eq_right (not_le.mpr he),ite_eq_left (by linarith : 2*b-x ≤ b)];ring

theorem Root.share_zero (h : Root b) (hx : x ≤ 1) : share b x = 0 := by
  rw [share,ite_eq_left (by linarith only [hx,h.low] : x ≤ b),start,ite_eq_left hx]

theorem Root.share_one (h : Root b) (hx : 2*b-1 ≤ x) : share b x = 1 := by
  have he := h.symm x
  rw [h.share_zero (by linarith only [hx] : 2*b-x ≤ 1),add_zero] at he
  exact he

theorem Root.central (h : Root b) (hx : 1 ≤ x) (hu : x ≤ 2*b-1) :
    value envelope x ≤ share b x := by
  have h₁ : x ∈ band := ⟨hx,by linarith only [hu,h.hi]⟩
  rw [share]
  split
  · rw [start_val h₁]
  · have h₂ : 2*b-x ∈ band := by constructor <;> linarith only [hu,hx,h.hi]
    rw [start_val h₂]
    have hm := envelope_chord h₁ h₂ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [show x+1/2*(2*b-x-x)=b by ring,h.half] at hm
    linarith only [hm]

theorem Root.left_bound (h : Root b) (hx : 1 ≤ x) (hu : x ≤ b) :
    share b x * (b+x-2) ≤ x-1 := by
  have hb : x ∈ band := ⟨hx,hu.trans h.loc.2⟩
  have hl := (envelope_slope.step hb h.loc hu).1
  rw [h.level] at hl
  rw [share,ite_eq_left hu,start_val hb]
  linarith only [envelope_slope.identity hb,
    mul_le_mul_of_nonneg_left hl (envelope_slope.vlo hb)]

theorem Root.end_bound (h : Root b) (x : ℝ) : share b x * (2*b-x) ≤ 1 := by
  rcases le_total x 1 with hx|hx
  · rw [h.share_zero hx]; norm_num
  rcases le_total x b with hu|hu
  · have hp : 0 < b+x-2 := by linarith only [hx,h.low]
    have hs : (x-1)*(2*b-x) ≤ b+x-2 := by
      linarith only [sq_nonneg (x-b),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.loc.1) (sub_nonpos.mpr h.hi)]
    apply le_of_mul_le_mul_right _ hp
    linarith only [hs,mul_le_mul_of_nonneg_right (h.left_bound hx hu)
      (show 0 ≤ 2*b-x by linarith only [hu,h.low])]
  rcases le_total (2*b-x) 1 with he|he
  · rw [h.share_one (by linarith only [he] : 2*b-1 ≤ x),one_mul];exact he
  have hy : 2*b-x ∈ band := ⟨he,by linarith only [h.hi,hu]⟩
  have hs := h.symm x
  have hleft : share b (2*b-x) = value envelope (2*b-x) := by
    rw [share,ite_eq_left (by linarith only [hu] : 2*b-x ≤ b), start_val hy]
  rw [hleft] at hs
  linarith only [basic_lower hy,congrArg (fun s => s*(2*b-x)) hs]

theorem Root.chord_left (h : Root b) (hx : 1 ≤ x) (hu : x ≤ b) :
    x-1 ≤ 2*(b-1)*start x := by
  have hp := sub_pos.mpr (show 1 < b by linarith only [h.low])
  have hc := envelope_chord band_one h.loc (div_nonneg (sub_nonneg.mpr hx) hp.le)
    ((div_le_iff₀ hp).mpr (by linarith only [hu]))
  have hv : value envelope 1 = 0 := by simp [value]
  rw [show 1+(x-1)/(b-1)*(b-1)=x by rw [div_mul_cancel₀ _ hp.ne'];ring,hv,h.half] at hc
  rw [start_val (show x ∈ band from ⟨hx,hu.trans h.loc.2⟩)]
  linarith only [mul_le_mul_of_nonneg_right hc hp.le,div_mul_cancel₀ (x-1) hp.ne']

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Set
noncomputable section

variable {b a x y : ℝ}

/-- An allocation past the midpoint cannot be better than the midpoint
when searching for the largest possible second deduction. -/
theorem Root.crossing (h : Root b) (ha : b ≤ a) (hay : a ≤ y) (hy : y ≤ 2*b-1) :
    share b a * (y-a) ≤ (y-b)/2 := by
  let z := 2*b-a
  have hz : 1 ≤ z := by unfold z;linarith only [hay,hy]
  have hzb : z ≤ b := by unfold z;linarith only [ha]
  obtain ⟨_,hl⟩ := h.start_range hzb
  have he : share b a = 1-start z := by
    have hd := h.symm a
    have hleft : share b (2*b-a) = start z := ite_eq_left hzb
    rw [hleft] at hd
    linarith only [hd]
  have hmid : share b a*(2*b-1-a) ≤ (b-1)/2 := by
    have h₁ := mul_le_mul_of_nonneg_right (h.chord_left hz hzb) (sub_nonneg.mpr hz)
    have h₂ : 0 < b-1 := by linarith only [h.low]
    rw [he,show 2*b-1-a=z-1 by unfold z;ring]
    apply le_of_mul_le_mul_left _ h₂
    linarith only [h₁,sq_nonneg (b-z)]
  have h₃ : 0 ≤ share b a-1/2 := by linarith only [hl,he]
  linarith only [hmid,mul_nonneg h₃ (sub_nonneg.mpr hy)]

theorem Root.second_line (h : Root b) (ha : a ≤ y) (hy : 1 ≤ y) (hu : y ≤ 2*b-1) :
    share b a*(y-a) ≤ envelope y := by
  have hB : y ∈ band := ⟨hy,by linarith only [hu,h.hi]⟩
  rcases le_total a 1 with hl|hl
  · rw [h.share_zero hl,zero_mul]
    exact (envelope_slope.range hB).1
  rcases le_total a b with hm|hm
  · have hx : a ∈ band := ⟨hl,ha.trans hB.2⟩
    have he := envelope_line hx hB
    rw [cut,min_eq_right (h.raw hx hm)] at he
    rw [share,ite_eq_left hm,start_val hx]
    exact he
  · have he := envelope_line h.loc hB
    rw [cut,h.half,min_self] at he
    linarith only [he,h.crossing hm ha hu]

theorem Root.single_cost (h : Root b) (x : ℝ) :
    2*b-1 ≤ x+(1-share b x)*(2*b-x) := by
  linarith only [h.end_bound x]

theorem Root.double_cost (h : Root b) (hx : 0 ≤ x) (ha : 0 ≤ a) (hs : x+a ≤ 2*b) :
    2*b-1 ≤ x+(1-share b x)*(a+(1-share b a)*(2*b-x-a)) := by
  rcases le_total x 1 with hz|hz
  · rw [h.share_zero hz]
    linarith only [h.end_bound a,mul_nonneg (h.share_range a).1 hx]
  rcases le_total (2*b-x) 1 with ht|ht
  · have hn : 0 ≤ 2*b-x-a := by linarith only [hs]
    exact le_add_of_le_of_nonneg (by linarith only [ht])
      (mul_nonneg (sub_nonneg.mpr (h.share_range x).2)
        (add_nonneg ha (mul_nonneg (sub_nonneg.mpr (h.share_range a).2) hn)))
  have hu : 2*b-x ≤ 2*b-1 := by linarith only [hz]
  have hb : 2*b-x ∈ band := ⟨ht,by linarith only [hu,h.hi]⟩
  have he := h.second_line (show a ≤ 2*b-x by linarith only [hs]) ht hu
  have hh : 1-share b x = share b (2*b-x) := by linarith only [h.symm x]
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_left he (h.share_range (2*b-x)).1,
    mul_le_mul_of_nonneg_right (h.central ht hu) (envelope_slope.pos hb).le,
    envelope_slope.identity hb]

end
end DegreeGap.Pair

namespace DegreeGap.Pair
noncomputable section

variable {b x y z : ℝ}

private theorem triple_arithmetic {t a d c : ℝ} (ht : t ≤ 1)
    (hu : t^2 ≤ 3/4) (hc : 0 ≤ c) (hs : a+d+c ≤ 2*t-1) :
    a*(1+2*t-a)+d*(2*t-a-d)+c*(2*t-1-a-d-c) ≤ t+a := by
  let s := a+d+c
  have h₁ : 0 ≤ 2*t-1-s := sub_nonneg.mpr hs
  have h₂ : 0 ≤ 2*t-3*(2*t-1+s)/4 := by linarith only [ht,h₁]
  have h₃ : 0 ≤ 2-s := by linarith only [ht,h₁]
  have he := mul_nonneg h₁ h₂
  have hf := mul_nonneg hc h₃
  unfold s at he hf
  linarith only [hu,he,hf,sq_nonneg (a-d),sq_nonneg c]

theorem three_terms {p q r : ℝ} (lo : 1 < b) (hi : b ≤ 2) (hsq : (b-1)^2 ≤ 3/4)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : x+y+z ≤ 2*b)
    (hL : (b+x-2)*p ≤ x-1) (hM : (b+y-2)*q ≤ y-1) (hN : (b+z-2)*r ≤ z-1)
    (hQ : 0 ≤ q ∧ q ≤ 1) (hR : 0 ≤ r ∧ r ≤ 1) :
    2*b-1 ≤ x+(1-p)*(y+(1-q)*(z+(1-r)*(2*b-x-y-z))) := by
  let T := 2*b-x-y-z
  let D := q*(2*b-x-y)+(1-q)*r*T
  have h₀ : 0 ≤ T := by unfold T; linarith only [hs]
  have h₁ : 0 ≤ 2*b-x-y := by linarith only [hs,hz]
  have hD : 0 ≤ 2*b-x-D := by
    have hf := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hR).2 h₀) (sub_nonneg.mpr (hQ).2)
    have hg := mul_nonneg (sub_nonneg.mpr (hQ).2) (zero_le_one.trans hz)
    unfold D
    unfold T at hf ⊢
    linarith only [hf,hg,hy]
  have hY : (b-1)*q ≤ y-1 := by
    linarith only [hM,mul_nonneg (hQ).1 (sub_nonneg.mpr hy)]
  have hZ : (b-1)*r ≤ z-1 := by
    linarith only [hN,mul_nonneg (hR).1 (sub_nonneg.mpr hz)]
  have hpos : 0 < b-1 := by linarith only [lo]
  have hbound : (b-1)*D ≤ (y-1)*(2*b-x-y)+(z-1)*T := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hY h₁,mul_le_mul_of_nonneg_right hZ h₀,
      mul_nonneg (mul_nonneg hpos.le (hQ).1) (mul_nonneg (hR).1 h₀)]
  have hquad := triple_arithmetic (a:=x-1) (d:=y-1) (c:=z-1)
    (show b-1 ≤ 1 by linarith only [hi]) hsq (sub_nonneg.mpr hz) (by linarith only [hs])
  have hf := mul_le_mul_of_nonneg_right hL hD
  apply le_of_mul_le_mul_left _ (show 0 < b+x-2 by linarith only [hx,lo])
  unfold D T at hf hbound
  linarith only [hquad,hf,hbound]

theorem Root.triple_large (h : Root b) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hs : x+y+z ≤ 2*b) :
    2*b-1 ≤ x+(1-share b x)*(y+(1-share b y)*(z+(1-share b z)*(2*b-x-y-z))) := by
  exact three_terms (by linarith only [h.low]) h.hi h.square hx hy hz hs
    (by rw [mul_comm]; exact h.left_bound hx (by linarith only [h.hi,hy,hz,hs]))
    (by rw [mul_comm]; exact h.left_bound hy (by linarith only [h.hi,hx,hz,hs]))
    (by rw [mul_comm]; exact h.left_bound hz (by linarith only [h.hi,hx,hy,hs]))
    (h.share_range y) (h.share_range z)

theorem Root.triple_cost (h : Root b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z ≤ 2*b) :
    2*b-1 ≤ x+(1-share b x)*(y+(1-share b y)*(z+(1-share b z)*(2*b-x-y-z))) := by
  have hp := sub_nonneg.mpr (h.share_range x).2
  have hq := sub_nonneg.mpr (h.share_range y).2
  rcases le_total z 1 with he|he
  · rw [h.share_zero he]
    linarith only [h.double_cost hx hy (by linarith only [hs,hz])]
  rcases le_total y 1 with hf|hf
  · have h₁ := mul_nonneg hp (mul_nonneg (h.share_range z).1 hy)
    rw [h.share_zero hf]
    linarith only [h₁,h.double_cost hx hz (by linarith only [hs,hy])]
  rcases le_total x 1 with hg|hg
  · have h₁ := mul_nonneg (h.share_range y).1 hx
    have h₂ := mul_nonneg hq (mul_nonneg (h.share_range z).1 hx)
    rw [h.share_zero hg]
    linarith only [h₁,h₂,h.double_cost hy hz (by linarith only [hs,hx])]
  exact h.triple_large hg hf he hs

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Set
noncomputable section

structure Regular (G : Curve) : Prop where
  zero : G 0 = 0
  diff : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → G u ≤ G v ∧ G v - G u ≤ v - u

variable {b x y z u v t : ℝ} {G : Curve}

theorem Regular.bounds (hg : Regular G) (hu : 0 ≤ u) : 0 ≤ G u ∧ G u ≤ u := by
  simpa only [hg.zero,sub_zero] using hg.diff le_rfl hu

theorem Regular.cont (hg : Regular G) (t : ℝ) : ContinuousOn G (Icc 0 t) :=
  short_cont fun hu _ huv => hg.diff hu.1 huv

section
/-- For a finite horizon the discounts can depend on how many rows remain.
The function used in the infimum can jump, so we do not assume a minimizer. -/
def discounted (C G : Curve) (u : ℝ) :=
  sInf ((fun z => z+(1-C z)*G (u-z)) '' Icc 0 u)

structure Fee (C : Curve) : Prop where
  range : ∀ z, 0 ≤ C z ∧ C z ≤ 1
  base : C 0 = 0

variable {C G : Curve} {u v x z t b : ℝ}

theorem discounted_min (hu : 0 ≤ u) (h : ∀ z : ℝ, 0 ≤ z → z ≤ u →
    t ≤ z+(1-C z)*G (u-z)) : t ≤ discounted C G u := by
  refine le_csInf ((nonempty_Icc.mpr hu).image _) ?_
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz.1 hz.2

theorem Fee.bound (h : Fee C) (hg : Regular G) (hz : 0 ≤ z) (hu : z ≤ u) :
    discounted C G u ≤ z+(1-C z)*G (u-z) := by
  apply csInf_le _ (mem_image_of_mem _ (show z ∈ Icc 0 u from ⟨hz,hu⟩))
  refine ⟨0, ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact add_nonneg hw.1 (mul_nonneg (sub_nonneg.mpr (h.range w).2)
    (hg.bounds (sub_nonneg.mpr hw.2)).1)

theorem Fee.drop (h : Fee C) (hg : Regular G) (hu : 0 ≤ u) :
    discounted C G u ≤ G u := by
  simpa only [h.base,sub_zero,one_mul,zero_add] using h.bound hg le_rfl hu

theorem Fee.reg (h : Fee C) (hg : Regular G) : Regular (discounted C G) := by
  constructor
  · refine le_antisymm ((h.drop hg le_rfl).trans_eq hg.zero) ?_
    exact discounted_min le_rfl fun z hz hu =>
      add_nonneg hz (mul_nonneg (sub_nonneg.mpr (h.range z).2)
        (hg.bounds (sub_nonneg.mpr hu)).1)
  intro u v hu huv
  constructor
  · apply discounted_min (hu.trans huv)
    intro z hz hzv
    have hp := sub_nonneg.mpr (h.range z).2
    rcases le_total z u with hz'|hz'
    · exact (h.bound hg hz hz').trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hg.diff (sub_nonneg.mpr hz') (by linarith only [huv] : u-z ≤ v-z)).1 hp))
    · exact ((h.drop hg hu).trans (hg.bounds hu).2).trans
        (hz'.trans (le_add_of_nonneg_right (mul_nonneg hp (hg.bounds (sub_nonneg.mpr hzv)).1)))
  · rw [sub_le_comm]
    apply discounted_min hu
    intro z hz hzu
    have hd := h.bound hg hz (hzu.trans huv)
    obtain ⟨h₀,h₁⟩ := hg.diff (sub_nonneg.mpr hzu) (by linarith only [huv] : u-z ≤ v-z)
    linarith only [hd,h₁,mul_nonneg (h.range z).1 (sub_nonneg.mpr h₀)]

end

def foldCost (b : ℝ) := discounted (share b)

def reserve (b : ℝ) : ℕ → Curve
  | 0 => id
  | n+1 => foldCost b (reserve b n)

theorem Root.stationary_fee (h : Root b) : Fee (share b) :=
  ⟨h.share_range,h.share_zero zero_le_one⟩

theorem foldCost_min (hu : 0 ≤ u) (ha : ∀ z : ℝ, 0 ≤ z → z ≤ u →
    t ≤ z+(1-share b z)*G (u-z)) : t ≤ foldCost b G u :=
  discounted_min hu ha

theorem Root.foldCost_le (h : Root b) (hg : Regular G)
    (hz : 0 ≤ z) (hzu : z ≤ u) :
    foldCost b G u ≤ z+(1-share b z)*G (u-z) :=
  h.stationary_fee.bound hg hz hzu

theorem Root.foldCost_drop (h : Root b) (hg : Regular G) (hu : 0 ≤ u) :
    foldCost b G u ≤ G u :=
  h.stationary_fee.drop hg hu

theorem Root.foldCost_reg (h : Root b) (hg : Regular G) : Regular (foldCost b G) :=
  h.stationary_fee.reg hg

theorem Root.reg (h : Root b) (n : ℕ) : Regular (reserve b n) := by
  induction n with
  | zero => exact ⟨rfl,fun _ hxy => ⟨hxy,le_rfl⟩⟩
  | succ n ih => exact h.foldCost_reg ih

theorem Root.stable (h : Root b) (n : ℕ) (hu : 0 ≤ u) (hn : u ≤ (n:ℝ)+1) :
    reserve b (n+1) u = reserve b n u := by
  apply le_antisymm (h.foldCost_drop (h.reg _) hu)
  induction n generalizing u with
  | zero =>
    apply foldCost_min hu
    intro z _ hz
    rw [h.share_zero (hz.trans (by simpa using hn))]
    simp [reserve]
  | succ n ih =>
    apply foldCost_min hu
    intro z hz hzu
    rcases le_total z 1 with hl|hl
    · rw [h.share_zero hl]
      have hdiff := ((h.reg (n+1)).diff (sub_nonneg.mpr hzu)
        (sub_le_self _ hz)).2
      linarith only [hdiff]
    · rw [Nat.cast_succ] at hn
      rw [show reserve b (n+1) (u-z) = reserve b n (u-z) from
        le_antisymm (h.foldCost_drop (h.reg _) (sub_nonneg.mpr hzu))
          (ih (sub_nonneg.mpr hzu) (by linarith only [hn,hl]))]
      exact h.foldCost_le (h.reg _) hz hzu

theorem Root.dynamic (h : Root b) (hz : 0 ≤ z) (hzu : z ≤ u) (hu : u ≤ 2*b) :
    reserve b 3 u ≤ z+(1-share b z)*reserve b 3 (u-z) := by
  have he := h.stable 3 (hz.trans hzu) (by norm_num;linarith only [hu,h.hi])
  exact he.symm.trans_le (h.foldCost_le (h.reg _) hz hzu)

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Set
noncomputable section

variable {b u v a r t z : ℝ} {G : Curve}

private theorem fold_affine (hu : 0 ≤ u) (hr : 0 ≤ r)
    (h : ∀ x, 0 ≤ x → x ≤ u → t ≤ a+r*(x+(1-share b x)*G (u-x))) :
    t ≤ a+r*foldCost b G u := by
  rcases hr.eq_or_lt with he|he
  · simpa only [← he,zero_mul] using h 0 le_rfl hu
  rw [← sub_le_iff_le_add', ← div_le_iff₀' he]
  exact foldCost_min hu fun x hx hxu =>
    (div_le_iff₀' he).mpr (by linarith only [h x hx hxu])

theorem Root.funded (h : Root b) : reserve b 3 (2*b) = 2*b-1 := by
  have hb : 0 ≤ 2*b := by linarith only [h.low]
  apply le_antisymm
  · have hr := h.foldCost_le (h.reg 2) (show (0:ℝ) ≤ 2*b-1 by linarith only [h.low])
      (show 2*b-1 ≤ 2*b by linarith)
    rw [h.share_one le_rfl,sub_self,zero_mul,add_zero] at hr
    exact hr
  · apply foldCost_min hb
    intro x hx hxu
    have hp := sub_nonneg.mpr (h.share_range x).2
    apply fold_affine (sub_nonneg.mpr hxu) hp
    intro y hy hyu
    rw [mul_add,← add_assoc,← mul_assoc]
    apply fold_affine (sub_nonneg.mpr hyu) (mul_nonneg hp (sub_nonneg.mpr (h.share_range y).2))
    intro z hz hzu
    simp only [reserve,id_eq]
    linarith only [h.triple_cost hx hy hz (by linarith only [hzu])]

/-- A continuous normalized reserve and complementary share certificate. -/
structure Prices (P C : Curve) (c : ℝ) : Prop where
  reg : Regular P
  base : P 1 = c
  skip : C 0 = 0
  full : C 1 = 1
  pair : ∀ x, C x + C (1-x) = 1
  pay : ∀ {u z}, 0 ≤ z → z ≤ u → u ≤ 1 → P u ≤ z+(1-C z)*P (u-z)

def potential (b u : ℝ) := reserve b 3 (2*b*u)/(2*b)
def charge (b z : ℝ) := share b (2*b*z)

theorem Root.prices (h : Root b) : Prices (potential b) (charge b) (rate b) := by
  have hp : 0 < 2*b := by linarith only [h.low]
  obtain ⟨h₀,h₁⟩ := h.reg 3
  constructor
  · constructor
    · simp [potential,h₀]
    intro u v hu huv
    obtain ⟨hf,hg⟩ := h₁ (mul_nonneg hp.le hu) (mul_le_mul_of_nonneg_left huv hp.le)
    unfold potential
    exact ⟨div_le_div_of_nonneg_right hf hp.le,by
      rw [← sub_div]; exact (div_le_iff₀ hp).mpr (by linarith only [hg])⟩
  · rw [potential,mul_one,h.funded,rate,sub_div,div_self hp.ne']
  · rw [charge,mul_zero,h.share_zero zero_le_one]
  · rw [charge,mul_one,h.share_one (by linarith : 2*b-1 ≤ 2*b)]
  · intro x
    unfold charge
    rw [mul_sub,mul_one]
    exact h.symm _
  · intro u z hz hzu hu
    have hd := h.dynamic (mul_nonneg hp.le hz) (mul_le_mul_of_nonneg_left hzu hp.le)
      (mul_le_of_le_one_right hp.le hu)
    unfold potential charge
    rw [mul_sub,← mul_div_assoc,← sub_le_iff_le_add,← sub_div]
    apply (div_le_iff₀ hp).mpr
    linarith only [hd]

/-- With two labels and more capacity than the arriving unit, choose
remaining capacities whose weighted prices agree. -/
theorem Regular.split {Q R : Curve} {a d : ℝ} (h : Regular Q) (r : Regular R)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    ∃ t ∈ Icc 0 u, a * Q t = d * R (u-t) := by
  let F := fun x => a*Q x-d*R (u-x)
  have H := h.cont u
  have hg : ContinuousOn (fun x : ℝ => u-x) (Icc 0 u) := continuousOn_const.sub continuousOn_id
  have hm : MapsTo (fun x : ℝ => u-x) (Icc 0 u) (Icc 0 u) := by
    intro x hx
    exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have hc : ContinuousOn F (Icc 0 u) :=
    (continuousOn_const.mul H).sub (continuousOn_const.mul ((r.cont u).comp hg hm))
  have hv := (h.bounds hu).1
  have hz : 0 ∈ Icc (F 0) (F u) := by
    unfold F
    simp only [h.zero,r.zero,mul_zero,sub_zero,sub_self]
    exact ⟨sub_nonpos.mpr (mul_nonneg hd (r.bounds hu).1),mul_nonneg ha hv⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hu hc hz
  exact ⟨t,ht,sub_eq_zero.mp he⟩

theorem Prices.split {P C : Curve} {c a d : ℝ} (h : Prices P C c)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    ∃ t ∈ Icc 0 u, a * P t = d * P (u-t) := h.reg.split h.reg ha hd hu

end
end DegreeGap.Pair

/-! Vertex weights are known before the first arrival. A competitive policy
may depend on the horizon and on the entire finite list of weights. -/
namespace DegreeGap.Pair
open Finset Caps
noncomputable section

abbrev Vector := ℕ → ℝ

def earned (w : Vector) (x : Load) (h : History) (V : Block) : ℝ :=
  ∑ i ∈ V, w i * x h i

def promise (w : Vector) (x : Load) (h : History) (V : Block) (c : ℝ) : Prop :=
  ∀ W, Matching h W → c * (∑ i ∈ W, w i) ≤ earned w x h V

def Restricted (k : ℕ) : Set ℝ :=
  {c | ∀ (V : Block) (n : ℕ) (w : Vector), (∀ i, 0 ≤ w i) →
    ∃ x, Feasible x ∧ ∀ h : History, h.length = n → Both k 2 V h → promise w x h V c}

def Unrestricted : Set ℝ :=
  {c | ∀ (V : Block) (n : ℕ) (w : Vector), (∀ i, 0 ≤ w i) →
    ∃ x, Feasible x ∧ ∀ h : History, h.length = n → Legal 2 V h → promise w x h V c}

theorem unrestricted_sub (k : ℕ) : Unrestricted ⊆ Restricted k := by
  intro c hc V n w hw
  obtain ⟨x,hx,he⟩ := hc V n w hw
  exact ⟨x,hx,fun h hn hl => he h hn hl.1⟩

def room (P : Curve) (w x : Vector) (i : ℕ) := w i * P (1-x i)

def freeGain (P : Curve) (w x y : Vector) (i : ℕ) :=
  w i*(y i-x i) + room P w y i - room P w x i

structure Row (P : Curve) (w x : Vector) (U : Block) (y : Vector) : Prop where
  grows : ∀ i, x i ≤ y i
  cap : ∀ i, y i ≤ 1
  stay : ∀ i ∉ U, y i = x i
  budget : ∑ i ∈ U, (y i-x i) ≤ 1
  covers : U.card ≤ 2 → ∀ i ∈ U, room P w y i ≤ ∑ j ∈ U, freeGain P w x y j

variable {P C : Curve} {w x y : Vector} {U V : Block} {c : ℝ}

theorem Row.net (s : Row P w x U y) (h : Prices P C c) (hw : ∀ i, 0 ≤ w i)
    (i : ℕ) : 0 ≤ freeGain P w x y i := by
  have hd := h.reg.diff (sub_nonneg.mpr (s.cap i)) (sub_le_sub_left (s.grows i) 1)
  unfold freeGain room
  linarith only [mul_le_mul_of_nonneg_left hd.2 (hw i)]

theorem Row.drop (s : Row P w x U y) (h : Prices P C c) (hw : ∀ i, 0 ≤ w i) (i : ℕ) :
    room P w y i ≤ room P w x i := by
  exact mul_le_mul_of_nonneg_left (h.reg.diff (sub_nonneg.mpr (s.cap i))
    (sub_le_sub_left (s.grows i) 1)).1 (hw i)

theorem Row.cover_total (s : Row P w x U y) (h : Prices P C c) (hw : ∀ i, 0 ≤ w i)
    (hu : U ⊆ V) (hcard : U.card ≤ 2) (i : ℕ) (hi : i ∈ U) :
    room P w y i ≤ ∑ j ∈ V, freeGain P w x y j :=
  (s.covers hcard i hi).trans (sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => s.net h hw j))

theorem Prices.split_fee (h : Prices P C c) (hw : ∀ i, 0 ≤ w i) (i : ℕ)
    (hx : 0 ≤ x i) (hy : y i ≤ 1) (hm : x i ≤ y i) :
    room P w y i * C (y i-x i) ≤ freeGain P w x y i := by
  have he := h.pay (sub_nonneg.mpr hm)
    (show y i-x i ≤ 1-x i by linarith only [hy]) (sub_le_self _ hx)
  rw [show 1-x i-(y i-x i)=1-y i by ring] at he
  unfold freeGain room
  linarith only [mul_le_mul_of_nonneg_left he (hw i)]

theorem Prices.two_fees (h : Prices P C c) (hw : ∀ i, 0 ≤ w i)
    {i j : ℕ} (hne : i ≠ j) (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i, x i ≤ y i) (hy : ∀ i, y i ≤ 1)
    (hp : room P w y i = room P w y j)
    (ht : (y i-x i)+(y j-x j) = 1) (k : ℕ) (hk : k ∈ ({i,j} : Block)) :
    room P w y k ≤ ∑ l ∈ ({i,j} : Block), freeGain P w x y l := by
  have hi := h.split_fee hw i (hx i) (hy i) (hg i)
  have hj := h.split_fee hw j (hx j) (hy j) (hg j)
  have he := h.pair (y i-x i)
  rw [show 1-(y i-x i)=y j-x j by linarith only [ht]] at he
  rw [← hp] at hj
  have hz : room P w y i ≤ freeGain P w x y i + freeGain P w x y j := by
    linarith only [hi,hj,congrArg (fun v => room P w y i * v) he]
  rw [sum_pair hne]
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact hz
  · exact hp.symm.trans_le hz

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Finset
noncomputable section

variable {P Q : Curve} {w x : Vector} {U : Block}

structure Motion (x : Vector) (U : Block) (y : Vector) : Prop where
  grows : ∀ i, x i ≤ y i
  cap : ∀ i, y i ≤ 1
  stay : ∀ i ∉ U, y i = x i
  budget : ∑ i ∈ U, (y i-x i) ≤ 1

def vacant (x : Vector) (U : Block) := ∑ i ∈ U, (1-x i)

theorem Motion.fill (x : Vector) (hb : ∀ i, x i ≤ 1) (hf : vacant x U ≤ 1) :
    ∃ y, Motion x U y ∧ ∀ i ∈ U, y i = 1 := by
  let y := fun i => if i ∈ U then (1:ℝ) else x i
  have he : ∀ i ∈ U, y i = 1 := fun _ hi => ite_eq_left hi
  have hm : ∀ i, x i ≤ y i := by
    intro i; unfold y; split
    · exact hb i
    · exact le_rfl
  have hc : ∀ i, y i ≤ 1 := by
    intro i; unfold y; split
    · exact le_rfl
    · exact hb i
  refine ⟨y,⟨hm,hc,fun i hi => ite_eq_right hi,?_⟩,he⟩
  exact (sum_congr rfl (fun i hi => congrArg (fun a => a-x i) (he i hi))).trans_le hf

theorem overfull (hx : ∀ i, 0 ≤ x i) (hc : U.card ≤ 2) (hf : 1 < vacant x U) :
    ∃ i j, i ≠ j ∧ U = {i,j} := by
  have hh : vacant x U ≤ (U.card:ℝ) := by
    simpa only [vacant,sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=U) (fun i _ => sub_le_self (1:ℝ) (hx i)))
  have hlt : (1:ℝ) < U.card := hf.trans_le hh
  have ht : 1 < U.card := by exact_mod_cast hlt
  exact card_eq_two.mp (show U.card = 2 by omega)

theorem Regular.balance (h : Regular P) (r : Regular Q) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, x i ≤ 1)
    {i j : ℕ} (hne : i ≠ j) (hs : x i+x j ≤ 1) :
    ∃ y, Motion x {i,j} y ∧ (y i-x i)+(y j-x j) = 1 ∧ room P w y i = room Q w y j := by
  let d := 1-x i-x j
  have hd : 0 ≤ d := by unfold d;linarith only [hs]
  obtain ⟨z,hz,hp⟩ := h.split r (hw i) (hw j) hd
  let y := fun k => if k = i then 1-z else if k = j then 1-(d-z) else x k
  have hyi : y i = 1-z := ite_eq_left rfl
  have hyj : y j = 1-(d-z) := by simp [y,hne.symm]
  have stay : ∀ k ∉ ({i,j} : Block), y k = x k := by
    intro k hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    simp [y,hk.1,hk.2]
  have hm : ∀ k, x k ≤ y k := by
    intro k
    by_cases ki : k=i
    · rw [ki,hyi]; have he := hz.2; unfold d at he
      linarith only [he,hx j]
    by_cases kj : k=j
    · rw [kj,hyj]; unfold d;linarith only [hz.1,hx i]
    · exact (stay k (by simp [ki,kj])).symm.le
  have hc : ∀ k, y k ≤ 1 := by
    intro k
    by_cases ki : k=i
    · rw [ki,hyi];exact sub_le_self _ hz.1
    by_cases kj : k=j
    · rw [kj,hyj];exact sub_le_self _ (sub_nonneg.mpr hz.2)
    · exact (stay k (by simp [ki,kj])).trans_le (hb k)
  have ht : (y i-x i)+(y j-x j) = 1 := by rw [hyi,hyj];unfold d;ring
  have he : room P w y i = room Q w y j := by
    rw [room,room,hyi,hyj,sub_sub_cancel,sub_sub_cancel]
    exact hp
  exact ⟨y,⟨hm,hc,stay,by rw [sum_pair hne,ht]⟩,ht,he⟩

/-- At a retiring pair the algorithm can simply maximize the weighted
remaining capacity over neighbors. -/
structure Finish (w x : Vector) (U : Block) (y : Vector) : Prop extends Motion x U y where
  pays : ∀ i ∈ U, w i*(1-x i) ≤ ∑ j ∈ U, w j*(y j-x j)

theorem final_move (w : Vector) (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, x i ≤ 1) (U : Block) :
    ∃ y, Finish w x U y := by
  rcases U.eq_empty_or_nonempty with he|hh
  · subst U
    exact ⟨x,⟨fun _ => le_rfl,hb,fun _ _ => rfl,by simp⟩,by simp⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image U (fun i => w i*(1-x i)) hh
  let y := fun j => if j=i then 1 else x j
  have hstay : ∀ j, j ≠ i → y j = x j := fun _ hji => ite_eq_right hji
  have hmono : ∀ j, x j ≤ y j := by
    intro j;unfold y;split
    · exact hb j
    · exact le_rfl
  have hcap : ∀ j, y j ≤ 1 := by
    intro j;unfold y;split
    · exact le_rfl
    · exact hb j
  refine ⟨y,⟨hmono,hcap,fun j hj => hstay j (by rintro rfl; exact hj hi),?_⟩,?_⟩
  · rw [sum_eq_single_of_mem _ hi]
    · rw [show y i = 1 from ite_eq_left rfl]
      exact sub_le_self _ (hx i)
    · intro j _ hji;rw [hstay j hji,sub_self]
  intro j hj
  rw [sum_eq_single_of_mem _ hi]
  · rw [show y i = 1 from ite_eq_left rfl]
    exact hm j hj
  · intro k _ hki;rw [hstay k hki,sub_self,mul_zero]

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Finset
noncomputable section

variable {P C : Curve} {w x : Vector} {U : Block} {c : ℝ}

theorem Prices.fill (h : Prices P C c) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, x i ≤ 1)
    (hf : ∑ i ∈ U, (1-x i) ≤ 1) : ∃ y, Row P w x U y := by
  obtain ⟨y,s,he⟩ := Motion.fill x hb (U:=U) hf
  have hz : ∀ i ∈ U, room P w y i = 0 := by
    intro i hi
    rw [room,he i hi,sub_self,h.reg.zero,mul_zero]
  refine ⟨y,s.grows,s.cap,s.stay,s.budget,?_⟩
  intro _ i hi
  rw [hz i hi]
  apply sum_nonneg
  intro j hj
  have h' := h.split_fee hw j (hx j) (s.cap j) (s.grows j)
  rwa [hz j hj,zero_mul] at h'

theorem Prices.balance (h : Prices P C c) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, x i ≤ 1)
    {i j : ℕ} (hne : i ≠ j) (hs : x i+x j ≤ 1) :
    ∃ y, Row P w x {i,j} y := by
  obtain ⟨y,s,ht,he⟩ := h.reg.balance h.reg hw hx hb hne hs
  exact ⟨y,s.grows,s.cap,s.stay,s.budget,fun _ k hk =>
    h.two_fees hw hne hx s.grows s.cap he ht k hk⟩

theorem Prices.move (h : Prices P C c) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (hb : ∀ i, x i ≤ 1) (U : Block) :
    ∃ y, Row P w x U y := by
  by_cases hc : U.card ≤ 2
  · by_cases hf : ∑ i ∈ U, (1-x i) ≤ 1
    · exact h.fill hw hx hb hf
    obtain ⟨i,j,hne,rfl⟩ := overfull hx hc (not_le.mp hf)
    rw [sum_pair hne] at hf
    exact h.balance hw hx hb hne (by linarith only [hf])
  exact ⟨x,fun _ => le_rfl,hb,fun _ _ => rfl,by simp,fun hu => (hc hu).elim⟩

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Finset
noncomputable section

def loads (P : Curve) (w : Vector) : Load
  | [] => fun _ => 0
  | U :: h => Classical.epsilon (Row P w (loads P w h) U)

variable {P C : Curve} {w : Vector} {c : ℝ} {h : History} {V W U : Block}

theorem Prices.online (p : Prices P C c) (hw : ∀ i, 0 ≤ w i) :
    Feasible (loads P w) ∧ ∀ h U, Row P w (loads P w h) U (loads P w (U :: h)) := by
  have hr : ∀ h U, Row P w (loads P w h) U (loads P w (U :: h)) := by
    have hb : ∀ h i, 0 ≤ loads P w h i ∧ loads P w h i ≤ 1 := by
      intro h
      induction h with
      | nil => intro i; simp [loads]
      | cons U h ih =>
        have hh := Classical.epsilon_spec (p.move hw (fun i => (ih i).1) (fun i => (ih i).2) U)
        intro i
        rw [loads]
        exact ⟨(ih i).1.trans (hh.grows i),hh.cap i⟩
    intro h U
    rw [loads]
    exact Classical.epsilon_spec (p.move hw (fun i => (hb h i).1) (fun i => (hb h i).2) U)
  refine ⟨⟨fun _ => rfl,?_,?_,fun h U => (hr h U).grows,fun h U => (hr h U).stay,?_⟩,hr⟩
  · intro h i
    induction h with
    | nil => exact le_rfl
    | cons U h ih => exact ih.trans ((hr h U).grows i)
  · intro h i
    cases h with
    | nil => exact zero_le_one
    | cons U h => exact (hr h U).cap i
  · intro h U
    simpa only [gain,mass,sum_sub_distrib] using (hr h U).budget

def paid (P : Curve) (w : Vector) (c : ℝ) (h : History) (V : Block) :=
  ∑ i ∈ V, (w i*loads P w h i+room P w (loads P w h) i-c*w i)

theorem paid_step (P : Curve) (w : Vector) (c : ℝ) (h : History) (U V : Block) :
    paid P w c (U::h) V = paid P w c h V +
      ∑ i ∈ V, freeGain P w (loads P w h) (loads P w (U::h)) i := by
  rw [paid,paid,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold freeGain;ring

theorem Prices.certificate (p : Prices P C c) (hw : ∀ i, 0 ≤ w i)
    (hl : Legal 2 V h) (hm : Matching h W) :
    W ⊆ V ∧ ∑ i ∈ W, room P w (loads P w h) i ≤ paid P w c h V := by
  have hr := (p.online hw).2
  induction hm with
  | nil => simp [paid,loads,room,p.base,mul_comm]
  | @skip h W U _ ih =>
    obtain ⟨hsub,he⟩ := ih (fun A ha => hl _ (List.mem_cons_of_mem U ha))
    refine ⟨hsub,?_⟩
    rw [paid_step]
    refine (sum_le_sum (fun i _ => (hr h U).drop p hw i)).trans ?_
    exact he.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => (hr h U).net p hw i))
  | @edge h W U i _ hi hne ih =>
    obtain ⟨hsub,he⟩ := ih (fun A ha => hl _ (List.mem_cons_of_mem U ha))
    obtain ⟨hu,hc⟩ := hl U (List.mem_cons_self ..)
    refine ⟨insert_subset (hu hi) hsub,?_⟩
    rw [paid_step,sum_insert hne,add_comm]
    exact add_le_add ((sum_le_sum fun j _ => (hr h U).drop p hw j).trans he)
      ((hr h U).cover_total p hw hu hc i hi)

theorem Prices.guarantee (p : Prices P C c) (hw : ∀ i, 0 ≤ w i)
    (hl : Legal 2 V h) : promise w (loads P w) h V c := by
  intro W hm
  obtain ⟨hs,he⟩ := p.certificate hw hl hm
  have hx := (p.online hw).1
  have hsub : ∑ i ∈ W, (c*w i-room P w (loads P w h) i) ≤
      ∑ i ∈ V, (c*w i-room P w (loads P w h) i) := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro i _ _
    have hd := (p.reg.diff (sub_nonneg.mpr (hx.hi h i)) (sub_le_self 1 (hx.lo h i))).1
    rw [p.base] at hd
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hd (hw i)).trans_eq (mul_comm _ _))
  unfold paid at he
  rw [sum_sub_distrib,sum_add_distrib] at he
  rw [sum_sub_distrib,sum_sub_distrib,← Finset.mul_sum] at hsub
  unfold earned
  linarith only [hsub,he]

theorem Root.lower {b : ℝ} (h : Root b) : rate b ∈ Unrestricted := by
  intro V n w hw
  exact ⟨loads (potential b) w,(h.prices.online hw).1,
    fun _ _ hl => h.prices.guarantee hw hl⟩

end
end DegreeGap.Pair
