import DegreeCaps
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Compact

/-! The scalar iteration for online matching with at most two choices.
The argument is in units of the optimal fractional loss. -/
namespace DegreeGap.Pair
open Set
noncomputable section

abbrev band := Icc (1 : ℝ) 3
abbrev Curve := ℝ → ℝ

def value (L : Curve) (x : ℝ) : ℝ := (x - 1) / (x - L x)
def cut (L : Curve) (x : ℝ) : ℝ := min (1/2) (value L x)
def advance (L : Curve) (x : ℝ) : ℝ :=
  sSup ((fun t => cut L t * (x - t)) '' band)

structure Slope (L : Curve) : Prop where
  base : L 1 = 0
  step : ∀ {x y}, x ∈ band → y ∈ band → x ≤ y →
    L x ≤ L y ∧ 2 * (L y - L x) ≤ y - x

theorem band_one : (1 : ℝ) ∈ band := by constructor <;> norm_num
theorem band_two : (2 : ℝ) ∈ band := by constructor <;> norm_num

theorem short_cont {A : Set ℝ} {G : Curve}
    (h : ∀ {x y}, x ∈ A → y ∈ A → x ≤ y → G x ≤ G y ∧ G y - G x ≤ y - x) :
    ContinuousOn G A := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  refine ⟨ε, he, fun y hy hyx => ?_⟩
  rw [Real.dist_eq, abs_lt] at hyx ⊢
  rcases le_total x y with hxy | hxy
  · obtain ⟨h₁,h₂⟩ := h hx hy hxy
    constructor <;> linarith
  · obtain ⟨h₁,h₂⟩ := h hy hx hxy
    constructor <;> linarith

variable {L M : Curve} {x y t : ℝ}

theorem Slope.cont (h : Slope L) : ContinuousOn L band := by
  apply short_cont
  intro x y hx hy hxy
  obtain ⟨h₁,h₂⟩ := h.step hx hy hxy
  exact ⟨h₁,by linarith⟩

theorem Slope.range (h : Slope L) (hx : x ∈ band) :
    0 ≤ L x ∧ 2 * L x ≤ x - 1 := by
  simpa only [h.base, sub_zero] using h.step band_one hx hx.1

theorem Slope.room (h : Slope L) (hx : x ∈ band) : 1 ≤ x - L x := by
  linarith only [(h.range hx).2,hx.1]

theorem Slope.pos (h : Slope L) (hx : x ∈ band) : 0 < x - L x :=
  zero_lt_one.trans_le (h.room hx)

theorem Slope.identity (h : Slope L) (hx : x ∈ band) :
    value L x * (x - L x) = x - 1 := div_mul_cancel₀ _ (h.pos hx).ne'

theorem Slope.vcont (h : Slope L) : ContinuousOn (value L) band :=
  (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub h.cont)
    fun _ hx => (h.pos hx).ne'

theorem Slope.ccont (h : Slope L) : ContinuousOn (cut L) band :=
  continuousOn_const.inf h.vcont

theorem Slope.vlo (h : Slope L) (hx : x ∈ band) : 0 ≤ value L x :=
  div_nonneg (sub_nonneg.mpr hx.1) (h.pos hx).le

theorem Slope.vhi (h : Slope L) (hx : x ∈ band) : value L x ≤ x - 1 :=
  (div_le_iff₀ (h.pos hx)).mpr (le_mul_of_one_le_right (sub_nonneg.mpr hx.1) (h.room hx))

theorem Slope.unit (h : Slope L) (hx : x ∈ band) : value L x ≤ 1 :=
  (div_le_iff₀ (h.pos hx)).mpr (by linarith only [(h.range hx).2,hx.2])

theorem Slope.clo (h : Slope L) (hx : x ∈ band) : 0 ≤ cut L x :=
  le_min (by norm_num) (h.vlo hx)

theorem cut_hi (L : Curve) (x : ℝ) : cut L x ≤ 1/2 := min_le_left _ _

theorem Slope.cpos (h : Slope L) (hx : x ∈ band) (ht : 1 < x) : 0 < cut L x :=
  lt_min (by norm_num) (div_pos (sub_pos.mpr ht) (h.pos hx))

theorem Slope.vinc (h : Slope L) (hx : x ∈ band) (hy : y ∈ band) (hlt : x < y) :
    value L x < value L y := by
  have hv : value L x < 1 :=
    (div_lt_iff₀ (h.pos hx)).mpr (by linarith only [(h.range hx).2,hy.2,hlt])
  have hu := mul_le_mul_of_nonneg_left (h.step hx hy hlt.le).1 (h.vlo hx)
  apply (lt_div_iff₀ (h.pos hy)).mpr
  linarith only [hu,h.identity hx,mul_lt_mul_of_pos_right hv (sub_pos.mpr hlt)]

theorem Slope.maximum (h : Slope L) (x : ℝ) :
    ∃ t ∈ band, advance L x = cut L t * (x-t) ∧
      ∀ s ∈ band, cut L s * (x-s) ≤ cut L t * (x-t) := by
  let g := fun s => cut L s * (x-s)
  have hc : ContinuousOn g band := h.ccont.mul (continuousOn_const.sub continuousOn_id)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨1,band_one⟩ hc
  have htop : IsGreatest (g '' band) (g t) := by
    refine ⟨mem_image_of_mem _ ht,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact hm hs
  exact ⟨t,ht,htop.csSup_eq,fun _ hs => hm hs⟩

theorem Slope.support (h : Slope L) (x : ℝ) (ht : t ∈ band) :
    cut L t * (x-t) ≤ advance L x := by
  obtain ⟨s,_,he,hm⟩ := h.maximum x
  exact (hm t ht).trans_eq he.symm

theorem Slope.next_nonneg (h : Slope L) (x : ℝ) : 0 ≤ advance L x := by
  simpa [cut,value] using h.support x band_one

theorem Slope.next (h : Slope L) : Slope (advance L) := by
  constructor
  · obtain ⟨t,ht,he,_⟩ := h.maximum 1
    exact le_antisymm (he.trans_le (mul_nonpos_of_nonneg_of_nonpos (h.clo ht)
      (sub_nonpos.mpr ht.1))) (h.next_nonneg _)
  intro x y _ _ hxy
  obtain ⟨t,ht,he,_⟩ := h.maximum x
  obtain ⟨s,hs,hf,_⟩ := h.maximum y
  constructor
  · rw [he]
    exact (mul_le_mul_of_nonneg_left (show x-t ≤ y-t by linarith only [hxy]) (h.clo ht)).trans
      (h.support y ht)
  · linarith only [hf,h.support x hs,
      mul_le_mul_of_nonneg_right (cut_hi L s) (sub_nonneg.mpr hxy)]

theorem Slope.compare (_h : Slope L) (g : Slope M)
    (hle : ∀ t ∈ band, L t ≤ M t) (hx : x ∈ band) : value L x ≤ value M x :=
  div_le_div_of_nonneg_left (sub_nonneg.mpr hx.1) (g.pos hx) (sub_le_sub_left (hle x hx) x)

theorem Slope.next_mono (h : Slope L) (g : Slope M)
    (hle : ∀ t ∈ band, L t ≤ M t) (x : ℝ) : advance L x ≤ advance M x := by
  obtain ⟨t,ht,e,_⟩ := h.maximum x
  rw [e]
  rcases le_total t x with htx | htx
  · have hc : cut L t ≤ cut M t := min_le_min le_rfl (h.compare g hle ht)
    exact (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr htx)).trans (g.support x ht)
  · exact (mul_nonpos_of_nonneg_of_nonpos (h.clo ht) (sub_nonpos.mpr htx)).trans
      (g.next_nonneg _)

def stages : ℕ → Curve
  | 0 => fun _ => 0
  | n+1 => advance (stages n)

theorem stage_slope (n : ℕ) : Slope (stages n) := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ hxy => ⟨le_rfl, by simp [stages,hxy]⟩⟩
  | succ n ih => exact ih.next

theorem stage_inc (n : ℕ) (hx : x ∈ band) : stages n x ≤ stages (n+1) x := by
  induction n generalizing x with
  | zero => exact (stage_slope 0).next_nonneg _
  | succ n ih => exact (stage_slope n).next_mono (stage_slope (n+1)) (fun _ => ih) _

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Set
noncomputable section

def Chord (G : Curve) : Prop :=
  ∀ {t s θ : ℝ}, t ∈ band → s ∈ band → 0 ≤ θ → θ ≤ 1 →
    G t + θ*(G s - G t) ≤ G (t+θ*(s-t))

theorem band_mix {t s θ : ℝ} (ht : t ∈ band) (hs : s ∈ band) (hp : 0 ≤ θ) (hl : θ ≤ 1) :
    t+θ*(s-t) ∈ band := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left hs.1 hp]
  · linarith only [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left hs.2 hp]

theorem Chord.clip {L : Curve} (h : Chord (value L)) : Chord (cut L) := by
  intro t s θ ht hs hp hl
  apply le_min
  · linarith only [mul_le_mul_of_nonneg_left (cut_hi L t) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left (cut_hi L s) hp]
  · have ht' : cut L t ≤ value L t := min_le_right _ _
    have hs' : cut L s ≤ value L s := min_le_right _ _
    linarith only [h ht hs hp hl, mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left hs' hp]

variable {L : Curve} {x t s : ℝ}

/-- A global secant estimate, including a secant across the clipping point. -/
theorem Slope.secant (h : Slope L) (hs : s ∈ band) (ht : t ∈ band) (hst : s ≤ t) :
    s * (cut L t - cut L s) ≤ t - s := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs.1
  by_cases hc : 1/2 ≤ value L s
  · have hcut : cut L s = 1/2 := min_eq_left hc
    exact (mul_nonpos_of_nonneg_of_nonpos hs0 (sub_nonpos.mpr ((cut_hi L t).trans_eq
      hcut.symm))).trans (sub_nonneg.mpr hst)
  rw [show cut L s = value L s from min_eq_right (le_of_not_ge hc)]
  have hv : cut L t ≤ value L t := min_le_right _ _
  refine (mul_le_mul_of_nonneg_left (show cut L t - value L s ≤ value L t - value L s by linarith only [hv]) hs0).trans ?_
  obtain ⟨_,hl⟩ := h.step hs ht hst
  have hq : (t-L t)*(value L t - value L s) ≤ (t-s)*(1-value L s/2) := by
    linarith only [h.identity hs,h.identity ht,mul_le_mul_of_nonneg_right hl (h.vlo hs)]
  have hb : s*(1-value L s/2) ≤ t-L t := by
    linarith only [hl,hst,(h.range hs).2,h.identity hs,
      mul_nonneg (h.range hs).1 (h.vlo hs)]
  apply le_of_mul_le_mul_left _ (h.pos ht)
  linarith only [mul_le_mul_of_nonneg_left hq hs0,
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hst)]

private theorem linear_zero {a b : ℝ} (h : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → a ≤ θ*b) :
    a ≤ 0 := by
  by_contra! ha
  have hb : 0 < b := by linarith only [ha,h 1 zero_lt_one le_rfl]
  have hi : a/(2*b) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*b)).mpr
    (by linarith only [h 1 zero_lt_one le_rfl,hb])
  have h' := h (a/(2*b)) (by positivity) hi
  linarith only [ha,h',div_mul_cancel₀ a (show 2*b ≠ 0 by positivity)]

theorem Slope.contact (h : Slope L) (hx : x ∈ band) (hp : 1 < x) :
    ∃ t ∈ band, 1 < t ∧ t < x ∧ advance L x = cut L t * (x-t) := by
  let y := (x+1)/2
  have hy : y ∈ band := by unfold y; constructor <;> linarith only [hp,hx.2]
  have hv : 0 < advance L x :=
    (mul_pos (h.cpos hy (by unfold y;linarith)) (by unfold y;linarith : 0 < x-y)).trans_le
      (h.support x hy)
  obtain ⟨t,ht,e,_⟩ := h.maximum x
  have htx : t < x := by
    by_contra! hn
    exact (not_le.mpr hv) (e.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (h.clo ht) (sub_nonpos.mpr hn)))
  have ht' : 1 < t := by
    rcases ht.1.eq_or_lt with he | hh
    · rw [e,← he] at hv
      simp [cut,value] at hv
    · exact hh
  exact ⟨t,ht,ht',htx,e⟩

theorem Slope.tangent (h : Slope L) (hc : Chord (cut L)) (ht : t ∈ band)
    (htx : t < x) (he : advance L x = cut L t * (x-t)) (hs : s ∈ band) :
    cut L s ≤ cut L t + cut L t/(x-t)*(s-t) := by
  have hu : (cut L s - cut L t)*(x-t)-cut L t*(s-t) ≤ 0 := by
    refine linear_zero (b:=(cut L s-cut L t)*(s-t)) ?_
    intro θ hp hl
    let a := t+θ*(s-t)
    have ha : a ∈ band := band_mix ht hs hp.le hl
    have hd : (cut L t+θ*(cut L s-cut L t))*(x-a) ≤ cut L t*(x-t) := by
      rw [← he]
      rcases le_total a x with hh | hh
      · exact (mul_le_mul_of_nonneg_right (hc ht hs hp.le hl)
          (sub_nonneg.mpr hh)).trans (h.support x ha)
      · have hn : 0 ≤ cut L t+θ*(cut L s-cut L t) := by
          linarith only [mul_nonneg (sub_nonneg.mpr hl) (h.clo ht),mul_nonneg hp.le (h.clo hs)]
        exact (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hh)).trans
          (h.next_nonneg _)
    apply le_of_mul_le_mul_left _ hp
    unfold a at hd
    linarith only [hd]
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr htx)).mpr (by linarith only [hu])

theorem Slope.tangent_bound (h : Slope L) (hc : Chord (cut L)) (ht : t ∈ band)
    (hp : 1 < t) (htx : t < x) (he : advance L x = cut L t * (x-t)) :
    t*(cut L t/(x-t)) ≤ 1 := by
  let m := cut L t/(x-t)
  have hm : 0 < m := div_pos (h.cpos ht hp) (sub_pos.mpr htx)
  by_contra! hn
  have lt : 1/m < t := (div_lt_iff₀ hm).mpr hn
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hp lt)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
  have hsB : s ∈ band := ⟨h₁.le,hs'.le.trans ht.2⟩
  have h₃ : 1 < s*m := (div_lt_iff₀ hm).mp h₂
  have h₄ : cut L s ≤ cut L t + m*(s-t) := h.tangent hc ht htx he hsB
  linarith only [mul_lt_mul_of_pos_right h₃ (sub_pos.mpr hs'),
    h.secant hsB ht hs'.le,mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h₁.le)]

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Set
noncomputable section

variable {L : Curve} {x y t : ℝ}

private theorem majorant {x y P Q h m E : ℝ}
    (hx : x ∈ band) (hy : y ∈ band)
    (hE : E = P - (x-1)*(1-h)) (he : 0 ≤ E)
    (hh : h ≤ 1/2) (hm : 0 ≤ m) (hu : m*P ≤ 2*(1-h)*E)
    (hl : P + (1-h)*(y-x) - m*(y-x)^2/4 ≤ Q) :
    P^2*(y-1) ≤ ((x-1)*P + E*(y-x))*Q := by
  have hid : (x-1)*P + E*(1-x) = (x-1)^2*(1-h) := by rw [hE];ring
  have hid' : (x-1)*P + E*(3-x) = 2*P-(1-h)*(x-1)*(3-x) := by rw [hE];ring
  have h₀ : 0 ≤ 1-h := by linarith only [hh]
  have hlo : 0 ≤ (x-1)*P + E*(y-x) := by
    linarith only [mul_nonneg (sq_nonneg (x-1)) h₀,hid,mul_nonneg he (sub_nonneg.mpr hy.1)]
  have hhi : (x-1)*P + E*(y-x) ≤ 2*P := by
    linarith only [hid',mul_nonneg (mul_nonneg h₀ (sub_nonneg.mpr hx.1)) (sub_nonneg.mpr hx.2),
      mul_nonneg he (sub_nonneg.mpr hy.2)]
  have hb : 0 ≤ (1-h)*E - m*((x-1)*P + E*(y-x))/4 := by
    linarith only [hu,mul_le_mul_of_nonneg_left hhi hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hlo)
  have hd := mul_nonneg (sq_nonneg (y-x)) hb
  calc
    P^2*(y-1) ≤ P^2*(y-1)+(y-x)^2*((1-h)*E-m*((x-1)*P+E*(y-x))/4) :=
      le_add_of_nonneg_right hd
    _ = _ := by rw [hE];ring

private theorem factor_le {h t : ℝ} (hs : h ≤ t - 1) (hp : 0 ≤ h) (hh : h ≤ 1/2) :
    1+(1-h)*h ≤ 2*(1-h)*(1+(t-1)*h) := by
  have h₀ : 0 ≤ 1-h := by linarith only [hh]
  have h₁ : 0 ≤ 1-2*h := by linarith only [hh]
  linarith only [mul_nonneg h₁ (add_nonneg h₀ (sq_nonneg h)),
    mul_le_mul_of_nonneg_left hs (mul_nonneg h₀ hp)]

private theorem square_roof (h : Slope L) (hc : Chord (cut L)) (ht : t ∈ band)
    (htx : t < x) (he : advance L x = cut L t * (x-t)) (y : ℝ) :
    advance L y ≤ advance L x + cut L t*(y-x)+(cut L t/(x-t))*(y-x)^2/4 := by
  let m := cut L t/(x-t)
  have hm : 0 ≤ m := div_nonneg (h.clo ht) (sub_nonneg.mpr htx.le)
  have hid : m*(x-t)=cut L t := div_mul_cancel₀ _ (sub_pos.mpr htx).ne'
  obtain ⟨s,hs,es,_⟩ := h.maximum y
  by_cases hsy : s ≤ y
  · have hb : cut L s ≤ cut L t+m*(s-t) := h.tangent hc ht htx he hs
    have hd : (cut L t+m*(s-t))*(y-s) =
        advance L x + cut L t*(y-x)+m*(y-x)^2/4 - m*(s-t-(y-x)/2)^2 := by
      rw [he, ← hid]; ring
    rw [es]
    exact (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hsy)).trans
      (hd.trans_le (sub_le_self _ (mul_nonneg hm (sq_nonneg _))))
  · have hz : advance L y ≤ 0 := es.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (h.clo hs) (sub_nonpos.mpr (le_of_not_ge hsy)))
    refine hz.trans ?_
    change 0 ≤ advance L x + cut L t*(y-x)+m*(y-x)^2/4
    rw [he, ← hid]
    linarith only [mul_nonneg hm (sq_nonneg (x-t+(y-x)/2))]

theorem Slope.line (h : Slope L) (hc : Chord (cut L)) (hx : x ∈ band) :
    ∃ m : ℝ, ∀ y ∈ band, value (advance L) y ≤ value (advance L) x + m*(y-x) := by
  rcases hx.1.eq_or_lt with hz | hx'
  · subst x
    refine ⟨1,fun y hy => ?_⟩
    have h0 := h.next.identity band_one
    simp [h.next.base] at h0
    rw [h0]; linarith only [h.next.vhi hy]
  obtain ⟨t,ht,ht',htx,he⟩ := h.contact hx hx'
  let P := x-advance L x
  let E := 1+(t-1)*cut L t
  let m := cut L t/(x-t)
  have hid : m*(x-t)=cut L t := div_mul_cancel₀ _ (sub_pos.mpr htx).ne'
  have hE : E = P-(x-1)*(1-cut L t) := by unfold E P;rw [he];ring
  have h₀ := h.clo ht
  have h₁ := cut_hi L t
  have hm : 0 ≤ m := div_nonneg h₀ (sub_nonneg.mpr htx.le)
  have hp : 0 < P := h.next.pos hx
  have he' : 0 ≤ E := add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr ht.1) h₀)
  have hu : m*P ≤ 2*(1-cut L t)*E := by
    have hd : m*P = t*m+(1-cut L t)*cut L t := by
      unfold P;rw [he, ← hid];ring
    have hs : cut L t ≤ t-1 := (min_le_right _ _).trans (h.vhi ht)
    rw [hd]
    exact (add_le_add (h.tangent_bound hc ht ht' htx he) le_rfl).trans
      (factor_le hs h₀ h₁)
  refine ⟨E/P^2,fun y hy => ?_⟩
  have hl : P+(1-cut L t)*(y-x)-m*(y-x)^2/4 ≤ y-advance L y := by
    unfold P m
    linarith only [square_roof h hc ht htx he y]
  have ub := majorant hx hy hE he' h₁ hm hu hl
  have ha : P^2*value (advance L) y ≤ (x-1)*P + E*(y-x) := by
    apply le_of_mul_le_mul_right _ (h.next.pos hy)
    rw [mul_assoc,h.next.identity hy]
    exact ub
  have hb : value (advance L) x * P = x-1 := h.next.identity hx
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_add, ← mul_assoc (P^2) (E/P^2), mul_div_cancel₀ _ (pow_pos hp 2).ne']
  linarith only [ha,congrArg (fun z => z*P) hb]

theorem via_lines {G : Curve}
    (h : ∀ x ∈ band, ∃ m : ℝ, ∀ y ∈ band, G y ≤ G x + m*(y-x)) : Chord G := by
  intro t s θ ht hs hp hl
  obtain ⟨m,hm⟩ := h _ (band_mix ht hs hp hl)
  linarith only [mul_le_mul_of_nonneg_left (hm t ht) (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_left (hm s hs) hp]

theorem finite_chord (n : ℕ) : Chord (value (stages n)) := by
  induction n with
  | zero =>
    apply via_lines
    intro x hx
    have hxp := zero_lt_one.trans_le hx.1
    refine ⟨1/x^2, fun y hy => ?_⟩
    have hyp := zero_lt_one.trans_le hy.1
    simp only [value,stages,sub_zero]
    field_simp
    linarith only [sq_nonneg (x-y)]
  | succ n ih => exact via_lines (fun _ hx => (stage_slope n).line ih.clip hx)

end
end DegreeGap.Pair

namespace DegreeGap.Pair
open Set Filter
open scoped Topology
noncomputable section

variable {x y : ℝ}

def envelope (x : ℝ) := ⨆ n, stages n x

theorem stage_bound (hx : x ∈ band) : BddAbove (range (fun n => stages n x)) := by
  refine ⟨(x-1)/2, ?_⟩
  rintro _ ⟨n,rfl⟩
  linarith only [((stage_slope n).range hx).2]

theorem below_envelope (n : ℕ) (hx : x ∈ band) : stages n x ≤ envelope x :=
  le_ciSup (stage_bound hx) n

theorem stage_limit (hx : x ∈ band) :
    Tendsto (fun n => stages n x) atTop (𝓝 (envelope x)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => stage_inc n hx)) (stage_bound hx)

theorem envelope_slope : Slope envelope := by
  constructor
  · have hm := stage_limit band_one
    have hzero : (fun n => stages n 1) = (fun _ : ℕ => (0:ℝ)) :=
      funext (fun n => (stage_slope n).base)
    rw [hzero] at hm
    exact tendsto_nhds_unique hm tendsto_const_nhds
  · intro x y hx hy hxy
    constructor
    · exact le_of_tendsto_of_tendsto' (stage_limit hx) (stage_limit hy)
        fun n => ((stage_slope n).step hx hy hxy).1
    · exact le_of_tendsto' (tendsto_const_nhds.mul ((stage_limit hy).sub (stage_limit hx)))
        fun n => ((stage_slope n).step hx hy hxy).2

theorem value_limit (hx : x ∈ band) :
    Tendsto (fun n => value (stages n) x) atTop (𝓝 (value envelope x)) :=
  tendsto_const_nhds.div (tendsto_const_nhds.sub (stage_limit hx)) (envelope_slope.pos hx).ne'

theorem envelope_fixed (hx : x ∈ band) : advance envelope x = envelope x := by
  apply le_antisymm
  · obtain ⟨t,ht,e,_⟩ := envelope_slope.maximum x
    rw [e]
    have htend : Tendsto (fun n => cut (stages n) t) atTop (𝓝 (cut envelope t)) :=
      tendsto_const_nhds.inf_nhds (value_limit ht)
    exact le_of_tendsto' (htend.mul tendsto_const_nhds) fun n =>
      ((stage_slope n).support x ht).trans (below_envelope (n+1) hx)
  · refine ciSup_le ?_
    intro n
    exact (stage_inc n hx).trans
      ((stage_slope n).next_mono envelope_slope (fun _ ht => below_envelope n ht) x)

theorem envelope_chord : Chord (value envelope) := by
  intro t s θ ht hs hp hl
  apply le_of_tendsto_of_tendsto' ((value_limit ht).add
    (tendsto_const_nhds.mul ((value_limit hs).sub (value_limit ht))))
    (value_limit (band_mix ht hs hp hl))
  exact fun n => finite_chord n ht hs hp hl

theorem envelope_line (hx : x ∈ band) (hy : y ∈ band) :
    cut envelope x * (y-x) ≤ envelope y :=
  (envelope_slope.support y hx).trans_eq (envelope_fixed hy)

theorem basic_lower (hx : x ∈ band) :
    x-1 ≤ value envelope x*x := by
  linarith only [envelope_slope.identity hx,
    mul_nonneg (envelope_slope.vlo hx) (envelope_slope.range hx).1]

/-- The definition does not refer to a numerical approximation to the root. -/
structure Root (b : ℝ) : Prop where
  loc : b ∈ band
  half : value envelope b = 1/2

theorem root_exists : ∃ b, Root b := by
  have hc : ContinuousOn (value envelope) (Icc 1 2) :=
    envelope_slope.vcont.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hu : (1:ℝ)/2 ∈ Icc (value envelope 1) (value envelope 2) :=
    ⟨by simp [value], by linarith only [basic_lower band_two]⟩
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hc hu
  exact ⟨b,⟨hb.1,by linarith only [hb.2]⟩,he⟩

variable {b : ℝ}

theorem Root.unique (h : Root b) {a : ℝ} (g : Root a) : b = a := by
  rcases lt_trichotomy b a with hl|he|hr
  · linarith only [h.half,g.half,envelope_slope.vinc h.loc g.loc hl]
  · exact he
  · linarith only [h.half,g.half,envelope_slope.vinc g.loc h.loc hr]

theorem Root.level (h : Root b) : envelope b = 2-b := by
  have hid := envelope_slope.identity h.loc
  rw [h.half] at hid
  linarith only [hid]

theorem Root.low (h : Root b) : 5/3 ≤ b := by
  linarith only [h.level,(envelope_slope.range h.loc).2]

theorem Root.hi (h : Root b) : b ≤ 2 :=
  by linarith only [h.level,(envelope_slope.range h.loc).1]

theorem Root.raw (h : Root b) (hx : x ∈ band) (hxb : x ≤ b) :
    value envelope x ≤ 1/2 := by
  rcases hxb.eq_or_lt with he|hl
  · exact he ▸ h.half.le
  · exact (envelope_slope.vinc hx h.loc hl).le.trans_eq h.half

theorem Root.square (h : Root b) : (b-1)^2 ≤ 3/4 := by
  have ht : b-1/2 ∈ band := by constructor <;> linarith only [h.low,h.hi]
  have hb := envelope_line ht h.loc
  rw [cut,min_eq_right (h.raw ht (by linarith)), h.level] at hb
  have hl := mul_le_mul_of_nonneg_right hb (zero_le_one.trans ht.1)
  linarith only [hl,basic_lower ht]

theorem Root.lt_two (h : Root b) : b < 2 := by
  rcases h.hi.eq_or_lt with he|hl
  · have hs := h.square
    rw [he] at hs
    norm_num at hs
  · exact hl

theorem Root.iterate (h : Root b) (n : ℕ) (hx : x ∈ band) (hxb : x ≤ b) :
    cut (stages n) x = value (stages n) x :=
  min_eq_right (((stage_slope n).compare envelope_slope (fun _ hy => below_envelope n hy) hx).trans
    (h.raw hx hxb))

end
end DegreeGap.Pair

/-! The numerical bounds use downward rounded point values and upward
rounded affine bounds. The step needs only polynomial inequalities. -/
namespace DegreeGap.Pair
noncomputable section

def rate (b : ℝ) := 1-1/(2*b)

structure Enclosure (x k a m : ℝ) : Prop where
  loc : x ∈ band
  point : k ≤ cut envelope x
  pos : 0 < m
  roof : ∀ y ∈ band, value envelope y ≤ a+m*(y-1)

variable {x k a m y t : ℝ}

theorem Enclosure.seed (hx : x ∈ band) (h : k ≤ 1/2) (hk : k*x ≤ x-1) :
    Enclosure x k 0 1 := by
  have hp := zero_lt_one.trans_le hx.1
  refine ⟨hx,le_min h (le_of_mul_le_mul_right (hk.trans (basic_lower hx)) hp),zero_lt_one,?_⟩
  intro z hz
  simpa only [zero_add,one_mul] using envelope_slope.vhi hz

theorem Enclosure.parabola (s : Enclosure x k a m) (hy : y ∈ band) :
    4*m*envelope y ≤ (a+m*(y-1))^2 := by
  obtain ⟨z,hz,he,_⟩ := envelope_slope.maximum y
  rw [envelope_fixed hy] at he
  by_cases hzy : z ≤ y
  · have h : cut envelope z ≤ a+m*(z-1) :=
      (min_le_right _ _).trans (s.roof z hz)
    have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hzy))
      (show 0 ≤ 4*m from mul_nonneg (by norm_num) s.pos.le)
    rw [he]
    exact hl.trans (by linarith only [sq_nonneg (a+m*(z-1)-m*(y-z))])
  · have h := he.trans_le (mul_nonpos_of_nonneg_of_nonpos (envelope_slope.clo hz)
      (sub_nonpos.mpr (le_of_not_ge hzy)))
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) s.pos.le) h)
      (sq_nonneg _)

theorem Enclosure.witness (s : Enclosure x k a m) (hy : y ∈ band) (hl : x ≤ y) :
    k*(y-x) ≤ envelope y :=
  (mul_le_mul_of_nonneg_right s.point (sub_nonneg.mpr hl)).trans (envelope_line s.loc hy)

theorem Enclosure.improve (s : Enclosure x k a m) (hy : y ∈ band) (hl : x ≤ y)
    (hn : 0 ≤ t) (hh : t ≤ 1/2) (he : t*(y-k*(y-x)) ≤ y-1) :
    t ≤ cut envelope y := by
  apply le_min hh
  apply le_of_mul_le_mul_right _ (envelope_slope.pos hy)
  rw [envelope_slope.identity hy]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (s.witness hy hl) y) hn).trans he

theorem Enclosure.translate (s : Enclosure x k a m) {P h z : ℝ}
    (he : 2*h = a+m*(y-1)) (hp : h^2 ≤ m*(y-P)) (hz : z ∈ band) :
    P+(1-h)*(z-y)-m*(z-y)^2/4 ≤ z-envelope z := by
  have hw : a+m*(z-1) = 2*h + m*(z-y) := by linarith only [he]
  have hb := s.parabola hz
  rw [hw] at hb
  apply le_of_mul_le_mul_left _ s.pos
  linarith only [hb,hp]

theorem Enclosure.step (s : Enclosure x k a m) {u v P h E : ℝ}
    (hc : 1 ≤ y ∧ y ≤ 3 ∧ x ≤ y ∧ 0 ≤ t ∧ t ≤ 1/2 ∧ t*(y-k*(y-x)) ≤ y-1 ∧
      0 < v ∧ 2*h = a+m*(y-1) ∧ h ≤ 1/2 ∧ 0 < P ∧ h^2 ≤ m*(y-P) ∧
      E = P-(y-1)*(1-h) ∧ 0 ≤ E ∧ m*P ≤ 2*(1-h)*E ∧
      (y-1)*(P-E) ≤ u*P^2 ∧ E ≤ v*P^2) :
    Enclosure y t u v := by
  obtain ⟨hy₁,hy₂,hl,ht,hh,hk,hv,he,h₁,hp,hs,hE,h₀,hp',hu,hv'⟩ := hc
  have hy : y ∈ band := ⟨hy₁,hy₂⟩
  refine ⟨hy,s.improve hy hl ht hh hk,hv,?_⟩
  intro z hz
  have hb := majorant hy hz hE h₀ h₁ s.pos.le hp' (s.translate he hs hz)
  have hle : P^2 * value envelope z ≤ (y-1)*P+E*(z-y) := by
    apply le_of_mul_le_mul_right _ (envelope_slope.pos hz)
    rw [mul_assoc,envelope_slope.identity hz]
    exact hb
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [hle,hu,mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr hz.1)]

theorem Enclosure.locate (s : Enclosure x k a m) {b l r L U : ℝ} (g : Root b)
    (h : 1 ≤ L ∧ L ≤ 3 ∧ 1 ≤ U ∧ U ≤ 3 ∧ x ≤ U ∧
      (a+m*(L-1))^2 < 4*m*(2-L) ∧ 2-U < k*(U-x) ∧
      1 < (1-l)*(2*L) ∧ (1-r)*(2*U) < 1 ∧ l < 1 ∧ r < 1) :
    l < rate b ∧ rate b < r := by
  obtain ⟨hL₁,hL₂,hU₁,hU₂,hx,hl,hr,h₁,h₂,h₃,h₄⟩ := h
  have hL : L ∈ band := ⟨hL₁,hL₂⟩
  have hU : U ∈ band := ⟨hU₁,hU₂⟩
  have low := lt_of_mul_lt_mul_left ((s.parabola hL).trans_lt hl) (mul_nonneg (by norm_num) s.pos.le)
  have high := hr.trans_le (s.witness hU hx)
  have hlo : L < b := by
    by_contra! he
    linarith only [he,low,g.level,(envelope_slope.step g.loc hL he).1]
  have hhi : b < U := by
    by_contra! he
    linarith only [he,high,g.level,(envelope_slope.step hU g.loc he).1]
  have hb : 0 < 2*b := by linarith only [g.low]
  have hleft : 1/(2*b) < 1-l := by
    rw [div_lt_iff₀ hb]
    exact h₁.trans (mul_lt_mul_of_pos_left (by linarith only [hlo]) (sub_pos.mpr h₃))
  have hright : 1-r < 1/(2*b) := by
    rw [lt_div_iff₀ hb]
    exact lt_trans (mul_lt_mul_of_pos_left (by linarith only [hhi]) (sub_pos.mpr h₄)) h₂
  unfold rate
  constructor <;> linarith only [hleft,hright]

end
end DegreeGap.Pair

namespace DegreeGap.Pair
noncomputable section

/- Six rational supporting lines pin down the ratio. Each step checks both
sides of the enclosure, including the signs of all denominators. -/
private theorem line0 :
    Enclosure (50251311355196013/50000000000000000) (5001090487363515714769159683/1000000000000000000000000000000) 0 1 := by
  apply Enclosure.seed
  · constructor <;> norm_num
  · norm_num
  · norm_num

private theorem line1 :
    Enclosure (25251311355196013/25000000000000000) (398106230703290022772902601/40000000000000000000000000000) (3942300270617648926435253/40000000000000000000000000000) (980268032267126887435837188157/1000000000000000000000000000000) := by
  apply line0.step (P := (1010027191248940337355882539561/1000000000000000000000000000000))
    (h := (251311355196013/50000000000000000))
    (E := (1250031578698625228305146825547419/1250000000000000000000000000000000))
  norm_num

private theorem line2 :
    Enclosure (1020205449801833867143933009567/1000000000000000000000000000000) (19807237172296103495076823889/1000000000000000000000000000000) (388421951880624258114479437/1000000000000000000000000000000) (961068197496817825309469461703/1000000000000000000000000000000) := by
  apply line1.step (P := (510052200259518507378639059159/500000000000000000000000000000))
    (h := (19905314025081335074098487601489353444239199220655860098019/2000000000000000000000000000000000000000000000000000000000000))
    (E := (2000200097257729815784827159360202318386587662985023285704581857546599652664975782284747773/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
  norm_num

private theorem line3 :
    Enclosure (32525470503009371641639688641/31250000000000000000000000000) (7845979986892566361576990263/200000000000000000000000000000) (75425100350002916020885527/50000000000000000000000000000) (231050753908449330136162343347/250000000000000000000000000000) := by
  apply line2.step (P := (130050854592049087387061284747/125000000000000000000000000000))
    (h := (1237952323283845867351154311853974704801333689010793615623/62500000000000000000000000000000000000000000000000000000000))
    (E := (1953906668235161729966097718361018392638567857262281080850365212593770541949652353238343/1953125000000000000000000000000000000000000000000000000000000000000000000000000000000000))
  norm_num

private theorem line4 :
    Enclosure (541631165750500469932778462209/500000000000000000000000000000) (38490455114112984310392185673/500000000000000000000000000000) (227743271103737369235364989/40000000000000000000000000000) (856177423397944998105650358213/1000000000000000000000000000000) := by
  apply line3.step (P := (1081597129134383924380440971137/1000000000000000000000000000000))
    (h := (9807474983615755633704233053044744333268200950988522073523/250000000000000000000000000000000000000000000000000000000000))
    (E := (125200146320809667467804519679559520627866648760699462936507589456313928980437435974992307/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
  norm_num

private theorem line5 :
    Enclosure (1173174665235180480032513405801/1000000000000000000000000000000) (148488060174880009347848411029/1000000000000000000000000000000) (10175687355054965019452509417/500000000000000000000000000000) (147985486549956473704996683557/200000000000000000000000000000) := by
  apply line4.step (P := (583126565971789655708916488631/500000000000000000000000000000))
    (h := (153961820456451938393984939788344193634592468607600282193613/2000000000000000000000000000000000000000000000000000000000000))
    (E := (2012819220133342689132246131999680808811216253591661582511808388472171619682003053919349013/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
  norm_num

private theorem line6 :
    Enclosure (1373853885389318877152419333659/1000000000000000000000000000000) (13907681208128234723179842859/50000000000000000000000000000) (65881000775072984685656537309/1000000000000000000000000000000) (113559137236965254904733836087/200000000000000000000000000000) := by
  apply line5.step (P := (1344055417271223181694776531903/1000000000000000000000000000000))
    (h := (59395224069952003741777865819556679613704554935562821945063/400000000000000000000000000000000000000000000000000000000000))
    (E := (410285748044882472122471135257167812770043895258124277820526582110129527857251164764775517/400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
  norm_num

theorem Root.interval {b : ℝ} (g : Root b) :
    7317218307029173656721/10000000000000000000000 < rate b ∧
    rate b < 3658609153514586828361/5000000000000000000000 := by
  apply line6.locate (L := (1863737184840843488210246145043/1000000000000000000000000000000))
    (U := (1863737184840843488210940848301/1000000000000000000000000000000)) g
  norm_num

end
end DegreeGap.Pair
