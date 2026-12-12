import WordMorphism
import Mathlib.Data.EReal.Basic

namespace WordSupremum
open WordsUpper Filter
noncomputable section
variable {α β : Type} {w : ℕ → α}

/-- Limsup with infinities allowed, before restricting the domain in Problem 2. -/
def extendedACE (w : ℕ → α) : EReal := limsup (fun n => (maxE w n : EReal)) atTop

theorem extended_lt_iff {x : EReal} :
    extendedACE w < x ↔ ∃ y : ℝ, y ∈ thresholds w ∧ (y : EReal) < x := by
  constructor
  · intro h
    obtain ⟨y,hy,hyx⟩ := EReal.exists_between_coe_real h
    obtain ⟨z,hyz,hzx⟩ := EReal.exists_between_coe_real hyx
    rw [extendedACE,limsup_eq,sInf_lt_iff] at hy
    obtain ⟨u,hu,huy⟩ := hy
    have ev : ∀ᶠ n in atTop, byLength w n ≤ y := by
      change ∀ᶠ n in atTop, (maxE w n : EReal) ≤ u at hu
      refine (hu.and (eventual_eq w)).mono fun n ⟨hn,he⟩ => ?_
      rw [← he]
      exact EReal.coe_le_coe_iff.mp (hn.trans huy.le)
    exact ⟨z,threshold_of_eventual ev (EReal.coe_lt_coe_iff.mp hyz),hzx⟩
  · rintro ⟨y,hy,hx⟩
    refine lt_of_le_of_lt ?_ hx
    rw [extendedACE,limsup_eq]
    apply sInf_le
    change ∀ᶠ n in atTop, (maxE w n : EReal) ≤ y
    refine ((eventual_bound hy).and (eventual_eq w)).mono fun n ⟨hn,he⟩ => ?_
    exact EReal.coe_le_coe_iff.mpr (he.symm ▸ hn)

theorem extended_eq (hw : FiniteACE w) : extendedACE w = (ACE w : EReal) := by
  rw [ACE_eq hw]
  apply le_antisymm
  · by_contra! h
    obtain ⟨x,hx,hxe⟩ := EReal.exists_between_coe_real h
    obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt (finiteACE_iff.mp hw) (EReal.coe_lt_coe_iff.mp hx)
    exact hxe.not_ge (extended_lt_iff.mpr ⟨y,hy,EReal.coe_lt_coe_iff.mpr hyx⟩).le
  · by_contra! h
    obtain ⟨y,hy,hyx⟩ := extended_lt_iff.mp h
    exact (EReal.coe_lt_coe_iff.mp hyx).not_ge (csInf_le ⟨1,one_lower w⟩ hy)

theorem finite_iff_real : FiniteACE w ↔ ∃ x : ℝ, extendedACE w = (x : EReal) := by
  constructor
  · exact fun hw => ⟨_,extended_eq hw⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,_⟩ := extended_lt_iff.mp (hx.trans_lt (EReal.coe_lt_top x))
    exact finiteACE_iff.mpr ⟨y,hy⟩

theorem image_finite [Fintype α] [Finite β] (hw : FiniteACE w) (f : InjHom α β) :
    FiniteACE (applyStream f w) := by
  obtain ⟨h,he⟩ := morphismEquiv.surjective f.val
  have inj := (inj_iff h).mp (he.symm ▸ f.property)
  have im : Image h w (applyStream f w) := (encodes_iff h).mp (by rw [he]; exact stream_spec f w)
  exact finiteACE_iff.mpr (ace_image inj im (finiteACE_iff.mp hw)).1

/-- Exact real domain and nested suprema, specified using the extended-real limsup. -/
def paperRatios (α β : Type) : Set ℝ :=
  {r | ∃ (w : ℕ → α) (x : ℝ), extendedACE w = (x : EReal) ∧
    r = sSup {y : ℝ | ∃ f : InjHom α β, extendedACE (applyStream f w) = (y : EReal)} / x}

theorem paperRatios_eq (α β : Type) [Fintype α] [Finite β] :
    paperRatios α β = ratios α β := by
  have values (w : ℕ → α) (hf : FiniteACE w) :
      {y : ℝ | ∃ f : InjHom α β, extendedACE (applyStream f w) = (y : EReal)} =
      mappedValues β w := by
    ext y
    simp only [Set.mem_ofPred_eq, mappedValues, Set.mem_range, extended_eq (image_finite hf _),
      EReal.coe_eq_coe_iff]
  ext r
  constructor
  · rintro ⟨w,x,hx,rfl⟩
    have hf := finite_iff_real.mpr ⟨x,hx⟩
    rw [extended_eq hf, EReal.coe_eq_coe_iff] at hx
    exact ⟨w,hf,by rw [values w hf,← hx]; rfl⟩
  · rintro ⟨w,hf,rfl⟩
    exact ⟨w,_,extended_eq hf,by rw [values w hf]; rfl⟩
end
end WordSupremum
