import WordExponent
import Mathlib.Algebra.FreeMonoid.Basic

namespace WordSupremum
open WordsUpper FreeMonoid
noncomputable section
variable {α β : Type} {w : ℕ → α} {v : ℕ → β}

/-- The letter images determine the full homomorphism, and conversely. -/
def morphismEquiv : (α → List β) ≃ (FreeMonoid α →* FreeMonoid β) :=
  (Equiv.arrowCongr (Equiv.refl α) ofList).trans FreeMonoid.lift

theorem action (h : α → List β) (u : List α) :
    toList (morphismEquiv h (ofList u)) = u.flatMap h := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [ofList_cons, map_mul, toList_mul, ih, List.flatMap_cons]
    rfl

theorem inj_iff (h : α → List β) :
    Function.Injective (morphismEquiv h) ↔ Function.Injective (List.flatMap h) := by
  constructor
  · intro inj x y he
    apply ofList.injective
    apply inj
    apply toList.injective
    rwa [action,action]
  · intro inj x y he
    apply toList.injective
    apply inj
    rw [← action, ← action, ofList_toList, ofList_toList, he]

/-- Encoding any initial segment gives exactly an initial segment of v. -/
def Encodes (f : FreeMonoid α →* FreeMonoid β) (w : ℕ → α) (v : ℕ → β) : Prop :=
  ∀ n, let u := toList (f (ofList ((List.range n).map w)))
       u = block v 0 u.length

theorem prefix_iff (l : List β) (v : ℕ → β) :
    l = block v 0 l.length ↔ ∀ i, l[i]? ≠ none → l[i]? = some (v i) := by
  constructor
  · intro h i hi
    have hlt : i < l.length := by simpa using hi
    exact (congrArg (fun u : List β => u[i]?) h).trans (by simpa using
      (read_block (w := v) (s := 0) hlt))
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    have he := h i (by rw [List.getElem?_eq_getElem hi]; simp)
    rw [List.getElem?_eq_getElem hi] at he
    simpa using he

theorem encodes_iff (h : α → List β) :
    Encodes (morphismEquiv h) w v ↔ Image h w v := by
  simp only [Encodes,action,prefix_iff,Image]

abbrev InjHom (α β : Type) := {f : FreeMonoid α →* FreeMonoid β // Function.Injective f}

theorem unique_image (f : InjHom α β) (w : ℕ → α) : ∃! v, Encodes f.val w v := by
  obtain ⟨g,hg⟩ := f
  obtain ⟨h,rfl⟩ := morphismEquiv.surjective g
  simp only [encodes_iff]
  exact image_unique ((inj_iff h).mp hg) w

def applyStream (f : InjHom α β) (w : ℕ → α) := (unique_image f w).exists.choose

theorem stream_spec (f : InjHom α β) (w : ℕ → α) : Encodes f.val w (applyStream f w) :=
  (unique_image f w).exists.choose_spec

theorem stream_eq (f : InjHom α β) : Encodes f.val w v ↔ applyStream f w = v := by
  constructor
  · exact fun h => (unique_image f w).unique (stream_spec f w) h
  · rintro rfl
    exact stream_spec f w

/-- The morphism is fixed before computing ACE of its infinite image. -/
def mappedValues (β : Type) (w : ℕ → α) : Set ℝ :=
  Set.range (fun f : InjHom α β => ACE (applyStream f w))

def ACEI (β : Type) (w : ℕ → α) := sSup (mappedValues β w)

def ratios (α β : Type) : Set ℝ :=
  {x | ∃ w : ℕ → α, FiniteACE w ∧ x = ACEI β w / ACE w}

def F (α β : Type) := sSup (ratios α β)

variable [Fintype α] [Finite β]

theorem mappedValues_eq (β : Type) [Finite β] (hw : FiniteACE w) :
    mappedValues β w = {x | ∃ (h : α → List β) (v : ℕ → β),
      Function.Injective (List.flatMap h) ∧ Image h w v ∧ x = ace v} := by
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨h,he⟩ := morphismEquiv.surjective f.val
    have inj := (inj_iff h).mp (he.symm ▸ f.property)
    have im : Image h w (applyStream f w) := (encodes_iff h).mp (by rw [he]; exact stream_spec f w)
    exact ⟨h,_,inj,im,ACE_eq (finiteACE_iff.mpr (ace_image inj im (finiteACE_iff.mp hw)).1)⟩
  · rintro ⟨h,v,inj,im,rfl⟩
    let f : InjHom α β := ⟨morphismEquiv h,(inj_iff h).mpr inj⟩
    have he := (stream_eq f).mp ((encodes_iff h).mpr im)
    refine ⟨f,?_⟩
    change ACE (applyStream f w) = ace v
    rw [he]
    exact ACE_eq (finiteACE_iff.mpr (ace_image inj im (finiteACE_iff.mp hw)).1)

theorem mappedValues_bounded (β : Type) [Finite β] (hw : FiniteACE w) :
    BddAbove (mappedValues β w) := by
  rw [mappedValues_eq β hw]
  refine ⟨((Fintype.card α - 1 : ℕ) : ℝ) * ((⌊ace w⌋₊ : ℝ)+1),?_⟩
  rintro _ ⟨h,v,inj,im,rfl⟩
  exact (ace_image inj im (finiteACE_iff.mp hw)).2

theorem ACEI_lub (hw : FiniteACE w) (f : InjHom α β) :
    IsLUB (mappedValues β w) (ACEI β w) :=
  isLUB_csSup (show (mappedValues β w).Nonempty from ⟨_,f,rfl⟩) (mappedValues_bounded β hw)

theorem ACEI_eq (β : Type) [Finite β] (hw : FiniteACE w) :
    ACEI β w = mapped β w := congrArg sSup (mappedValues_eq β hw)

theorem ratios_eq (α β : Type) [Fintype α] [Finite β] :
    ratios α β = {x | ∃ w : ℕ → α, (thresholds w).Nonempty ∧ x = mapped β w / ace w} := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,finiteACE_iff.mp hw,by rw [ACEI_eq β hw,ACE_eq hw]⟩
  · rintro ⟨w,hw,rfl⟩
    have hf := finiteACE_iff.mpr hw
    exact ⟨w,hf,by rw [ACEI_eq β hf,ACE_eq hf]⟩

theorem F_eq (α β : Type) [Fintype α] [Finite β] :
    F α β = WordsUpper.F α β := congrArg sSup (ratios_eq α β)

end
end WordSupremum
