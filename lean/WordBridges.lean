import WordLimit

namespace WordsUpper
open Filter
variable {α β : Type} {w : ℕ → α} {h : α → List β} {v : ℕ → β}

theorem image_unique (inj : Function.Injective (List.flatMap h)) (w : ℕ → α) :
    ∃! v, Image h w v := by
  let f (n) := (block w 0 n).flatMap h
  have big (i) : i < (f (i+1)).length := (strict inj w).id_le (i+1)
  let v (i) := (f (i+1))[i]'(big i)
  have read (i) : (f (i+1))[i]? = some (v i) := List.getElem?_eq_getElem (big i)
  have stable (m n i) (le : m ≤ n) (hi : i < (f m).length) :
      (f n)[i]? = (f m)[i]? := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    unfold f at *
    rw [split w 0 m d, List.flatMap_append, List.getElem?_append_left hi]
  have im : ∀ n i, (f n)[i]? ≠ none → (f n)[i]? = some (v i) := by
    intro n i hn
    have hi : i < (f n).length := by simpa using hn
    rw [← stable n (n+(i+1)) i (by omega) hi, stable (i+1) _ i (by omega) (big i), read]
  refine ⟨v,by simpa only [Image,f,block,Nat.zero_add] using im,?_⟩
  intro u hu
  have hu' : ∀ n i, (f n)[i]? ≠ none → (f n)[i]? = some (u i) := by
    simpa only [Image,f,block,Nat.zero_add] using hu
  funext i
  exact Option.some.inj ((hu' (i+1) i (by rw [read]; simp)).symm.trans (read i))

theorem attained (w : ℕ → α) {n : ℕ} (hn : 0 < n) :
    ∃ s p m, 0 < p ∧ n = p+m ∧ Match w s p m ∧
      (∀ s' q j, 0 < q → n = q+j → Match w s' q j → p ≤ q) ∧
      byLength w n = (n : ℝ)/p := by
  classical
  have hex : ∃ p, 0 < p ∧ ∃ s m, n = p+m ∧ Match w s p m :=
    ⟨n,hn,0,0,rfl,by intro i hi; omega⟩
  obtain ⟨hp,s,m,he,per⟩ := Nat.find_spec hex
  have min (s' q j) (hq : 0 < q) (eq : n = q+j) (h : Match w s' q j) :
      Nat.find hex ≤ q := Nat.find_min' hex ⟨hq,s',j,eq,h⟩
  refine ⟨s,_,m,hp,he,per,min,?_⟩
  have mem : (n : ℝ)/Nat.find hex ∈ exponents w n := ⟨s,_,m,hp,he,per,rfl⟩
  apply le_antisymm _ (le_csSup (bounded_exponents w n) mem)
  apply csSup_le ⟨_,mem⟩
  rintro _ ⟨s',q,j,hq,eq,h,rfl⟩
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hp)
    (by exact_mod_cast min s' q j hq eq h)

theorem limsup_image [Fintype α] [Finite β]
    (inj : Function.Injective (List.flatMap h)) (im : Image h w v)
    (hw : ∃ x : ℝ, ∀ᶠ n in atTop, byLength w n ≤ x) :
    (∃ x : ℝ, ∀ᶠ n in atTop, byLength v n ≤ x) ∧
    limsup (byLength v) atTop ≤ ((Fintype.card α-1 : ℕ) : ℝ) *
      ((⌊limsup (byLength w) atTop⌋₊ : ℝ)+1) := by
  have hfin := finite_iff.mpr hw
  obtain ⟨hv,le⟩ := ace_image inj im hfin
  rw [← ace_eq_limsup hv, ← ace_eq_limsup hfin]
  exact ⟨finite_iff.mp hv,le⟩

#print axioms image_unique
#print axioms attained
#print axioms limsup_image
end WordsUpper
