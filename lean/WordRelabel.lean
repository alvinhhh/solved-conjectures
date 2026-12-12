import WordExponent

namespace WordSupremum
open WordsUpper
variable {α β γ δ : Type} {w : ℕ → α} {v : ℕ → β} {h : α → List β}

/-- Change source names by e and embed the output alphabet by j. -/
def relabel (e : α ≃ γ) (j : β ↪ δ) (h : α → List β) (a : γ) :=
  (h (e.symm a)).map j

theorem relabel_action (e : α ≃ γ) (j : β ↪ δ) (h : α → List β) (l : List γ) :
    l.flatMap (relabel e j h) = ((l.map e.symm).flatMap h).map j := by
  rw [List.map_flatMap,List.flatMap_map]
  rfl

theorem relabel_inj (e : α ≃ γ) (j : β ↪ δ) (inj : Function.Injective (List.flatMap h)) :
    Function.Injective (List.flatMap (relabel e j h)) := by
  intro l r he
  rw [relabel_action,relabel_action] at he
  exact (List.map_injective_iff.mpr e.symm.injective)
    (inj (List.map_injective_iff.mpr j.injective he))

theorem relabel_image (e : α ≃ γ) (j : β ↪ δ) (im : WordsLower.Image h w v) :
    Image (relabel e j h) (e ∘ w) (j ∘ v) := by
  intro n i
  have he : ((List.range n).map (e ∘ w)).map e.symm = (List.range n).map w := by
    rw [List.map_map]
    congr 1
    funext a
    simp
  rw [relabel_action,he,List.getElem?_map]
  intro hne
  have hsome : (((List.range n).map w).flatMap h)[i]? ≠ none := by
    intro hn
    exact hne (by rw [hn]; rfl)
  rw [im n i hsome]
  rfl

theorem relabel_match (f : α → γ) (hf : Function.Injective f) :
    WordsLower.Match (f ∘ w) s p m ↔ WordsLower.Match w s p m := by
  simp only [WordsLower.Match, Function.comp_apply, hf.eq_iff]

theorem relabel_upper (e : α ≃ γ) :
    WordsLower.Upper (e ∘ w) a b ↔ WordsLower.Upper w a b := by
  simp only [WordsLower.Upper, relabel_match e e.injective]

theorem relabel_lower (j : β ↪ δ) :
    WordsLower.Lower (j ∘ v) c t ↔ WordsLower.Lower v c t := by
  simp only [WordsLower.Lower, relabel_match j j.injective]

theorem binary_embedding (β : Type) [Nontrivial β] : Nonempty (Bool ↪ β) := by
  obtain ⟨x,y,h⟩ := exists_pair_ne β
  refine ⟨⟨fun b => if b then x else y,?_⟩⟩
  intro a b
  cases a <;> cases b <;> simp [h,h.symm]

/-- Bifix is unnecessary for the integration. All upper estimates apply to injective maps. -/
theorem transport {d r t : ℕ} [Fintype γ] [Nontrivial δ]
    (card : Fintype.card γ = d+1) (goal : WordsLower.Goal d) (lt : r < 2*d*t) :
    ∃ (w : ℕ → γ) (h : γ → List δ) (v : ℕ → δ) (a b c e : ℕ),
      Function.Injective (List.flatMap h) ∧ Image h w v ∧
      WordsLower.Upper w a b ∧ WordsLower.Lower v c e ∧ r*a*e < t*c*b := by
  obtain ⟨w,h,v,a,b,c,q,_,inj,im,hu,hl,hr⟩ := goal r t lt
  let e := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨j⟩ := binary_embedding δ
  exact ⟨e ∘ w,relabel e j h,j ∘ v,a,b,c,q,relabel_inj e j inj,relabel_image e j im,
    (relabel_upper e).mpr hu,(relabel_lower j).mpr hl,hr⟩

end WordSupremum
