import JointCover

namespace JointCode
open Finset
variable {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
variable {C : Finset (I → Q)} {x y : I → Q} {c s : ℕ}

omit [Fintype Q] in
private theorem exact_change (x : I → Q) (S : Finset I) (f : I → Q)
    (hf : ∀ j, x j ≠ f j) :
    hammingDist x (fun j => if j ∈ S then f j else x j) = S.card := by
  unfold hammingDist
  congr 1
  ext j
  by_cases h : j ∈ S <;> simp [h, hf]

/-- An edge leaving the correction ball in a prescribed coordinate. -/
theorem exit_edge (hyp : perfect C c s) (hs : 0 < s)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y)
    (i : I) (a : Q) (ha : x i ≠ a) :
    ∃ z w : I → Q, hammingDist x z = c ∧ hammingDist x w = c+1 ∧
      c+s < hammingDist y z ∧ hammingDist y w ≤ c+s ∧
      w i = a ∧ ∀ j, j ≠ i → z j = w j := by
  have hn := hyp.1 x hx y hy hne x (by simp)
  have hb := hammingDist_le_card_fintype (x := y) (y := x)
  have enough : c ≤ (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq enough
  have hnot : i ∉ S := fun hi => (mem_erase.mp (hS hi)).1 rfl
  let f := fun j => if x j = a then x i else a
  have hf : ∀ j, x j ≠ f j := by
    intro j
    by_cases he : x j = a
    · simpa [f,he] using ha.symm
    simp [f,he]
  let change := fun T : Finset I => fun j => if j ∈ T then f j else x j
  have hz : hammingDist x (change S) = c := (exact_change x S f hf).trans hc
  have hw : hammingDist x (change (insert i S)) = c+1 := by
    exact (exact_change x (insert i S) f hf).trans (by rw [card_insert_of_notMem hnot,hc])
  refine ⟨_,_,hz,hw,hyp.1 x hx y hy hne _ hz.le,
    common_ring hyp hx hy _ (by omega) (by omega), ?_, ?_⟩
  · simp [change,f,ha]
  · intro j hj
    simp [change,hj]

theorem only_symbol (hyp : perfect C c s) (hs : 0 < s)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y)
    (i : I) (a : Q) (ha : x i ≠ a) : y i = a := by
  obtain ⟨z,w,_,_,hz,hw,hi,rest⟩ := exit_edge hyp hs hx hy hne i a ha
  by_contra bad
  have h : hammingDist y z ≤ hammingDist y w := by
    apply card_le_card
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases e : j = i
    · rwa [e,hi]
    rw [← rest j e]
    exact (mem_filter.mp hj).2
  omega

theorem binary (hyp : perfect C c s) (hs : 0 < s)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) : Fintype.card Q = 2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have he : (univ : Finset Q) = {x i,y i} := by
    ext a
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact or_iff_not_imp_left.mpr fun ne => (only_symbol hyp hs hx hy hne i a (Ne.symm ne)).symm
  rw [← card_univ,he,card_pair hi]

end JointCode

#print axioms JointCode.exit_edge
#print axioms JointCode.only_symbol
#print axioms JointCode.binary
