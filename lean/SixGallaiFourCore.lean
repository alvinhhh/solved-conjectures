import SixGallaiEquality

/-! The four-block structure. The base palette has room for at most one
extra vertex, and the two types of base-colour endpoints cannot overlap. -/
namespace SixGallai
open Finset

variable {V C : Type*} [DecidableEq V] {col : V → V → C}
  {U I A Z : Finset V} {X : V → Finset V} {K R S : Finset C} {r s : C}

omit [DecidableEq V] in
theorem Palette.enlarge (p : Palette col U K) (sub : K ⊆ R) : Palette col U R :=
  fun x hx y hy xy => sub (p x hx y hy xy)

/-- The form of (2) valid for any chosen base-coloured clique in each block. -/
theorem Partition.base_sum (p : Partition col U I X R) (adm : Admissible col U)
    (Y : V → Finset V) (sub : ∀ i ∈ I, Y i ⊆ X i) (ok : ∀ i ∈ I, Palette col (Y i) R) :
    ∑ i ∈ I, (Y i).card ≤ 5 := by
  have dis : (I : Set V).PairwiseDisjoint Y :=
    fun i hi j hj ij => Disjoint.mono (sub i hi) (sub j hj) (p.2.2.2.1 hi hj ij)
  rw [← card_biUnion dis]
  apply adm _ _ R p.2.1
  · intro x hx y hy xy
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hy
    by_cases ij : i = j
    · subst j
      exact ok i hi x hxi y hyj xy
    · have e := p.2.2.2.2.2 i hi j hj ij
      rw [e.2 x (sub i hi hxi) y (sub j hj hyj)]
      exact e.1
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact p.block_subset hi (sub i hi hxi)

theorem Partition.block_cut (p : Partition col U I X R) {i j : V}
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) (sub : A ⊆ X i) (ne : A.Nonempty)
    (e : col i j = r) : Cut col (A ∪ X j) A (X j) r :=
  ⟨ne, ⟨j, p.2.2.2.2.1 j hj⟩, Disjoint.mono_left sub (p.2.2.2.1 hi hj ij),
    rfl, fun x hx y hy => ((p.2.2.2.2.2 i hi j hj ij).2 x (sub hx) y hy).trans e⟩

/-- After fixing three different representatives, there is just one block left. -/
theorem Partition.last_block (p : Partition col U I X R) (four : I.card = 4)
    {e a b : V} (he : e ∈ I) (ha : a ∈ I) (hb : b ∈ I)
    (ea : e ≠ a) (eb : e ≠ b) (ab : a ≠ b) :
    ∃ d ∈ I, d ≠ e ∧ d ≠ a ∧ d ≠ b ∧
      U.card = (X e).card + (X a).card + (X b).card + (X d).card := by
  have ma := mem_erase.mpr ⟨ea.symm, ha⟩
  have mb := mem_erase.mpr ⟨ab.symm, mem_erase.mpr ⟨eb.symm, hb⟩⟩
  have one : (((I.erase e).erase a).erase b).card = 1 := by
    rw [card_erase_of_mem mb, card_erase_of_mem ma, card_erase_of_mem he, four]
  obtain ⟨d, hd⟩ := card_eq_one.mp one
  have md : d ∈ ((I.erase e).erase a).erase b := by simp [hd]
  simp only [mem_erase] at md
  refine ⟨d, md.2.2.2, md.2.2.1, md.2.1, md.1, ?_⟩
  rw [p.order, ← sum_erase_add _ _ he, ← sum_erase_add _ _ ma,
    ← sum_erase_add _ _ mb, hd, sum_singleton]
  omega

variable [DecidableEq C]

theorem Partition.exceptional (p : Partition col U I X R) (sym : Symm col)
    (adm : Admissible col U) (pal : Palette col U K) (four : I.card = 4) :
    ∃ e ∈ I, ∀ i ∈ I, i ≠ e → Palette col (X i) (K \ R) := by
  by_cases bad : ∃ e ∈ I, ∃ x ∈ X e, ∃ y ∈ X e, x ≠ y ∧ col x y ∈ R
  · obtain ⟨e, he, x, hx, y, hy, xy, exy⟩ := bad
    refine ⟨e, he, ?_⟩
    intro i hi ie a ha b hb ab
    refine mem_sdiff.mpr ⟨pal.restrict (p.block_subset hi) a ha b hb ab, ?_⟩
    intro eab
    let Y : V → Finset V := fun j => if j = e then {x,y} else if j = i then {a,b} else {j}
    have ye : Y e = {x,y} := by simp [Y]
    have yi : Y i = {a,b} := by simp [Y, ie]
    have sub : ∀ j ∈ I, Y j ⊆ X j := by
      intro j hj z hz
      by_cases je : j = e
      · subst j
        rw [ye] at hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      by_cases ji : j = i
      · subst j
        rw [yi] at hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have zj : z = j := by simpa [Y, je, ji] using hz
      exact zj.symm ▸ p.2.2.2.2.1 j hj
    have ok : ∀ j ∈ I, Palette col (Y j) R := by
      intro j _
      by_cases je : j = e
      · rw [je, ye]; exact palette_pair sym exy
      by_cases ji : j = i
      · rw [ji, yi]; exact palette_pair sym eab
      have single : Y j = {j} := by simp [Y, je, ji]
      rw [single]
      intro u hu v hv uv
      exact False.elim (uv ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
    have size := p.base_sum adm Y sub ok
    have mi := mem_erase.mpr ⟨ie, hi⟩
    have rest : ∑ j ∈ (I.erase e).erase i, (Y j).card = ((I.erase e).erase i).card * 1 := by
      apply sum_const_nat
      intro j hj
      simp only [mem_erase] at hj
      simp [Y, hj.1, hj.2.1]
    rw [← sum_erase_add _ _ he, ← sum_erase_add _ _ mi, rest, card_erase_of_mem mi,
      card_erase_of_mem he, four, ye, yi, card_pair xy, card_pair ab] at size
    omega
  · obtain ⟨e, he, _⟩ := one_lt_card.mp p.1
    exact ⟨e, he, fun i hi _ x hx y hy xy => mem_sdiff.mpr
      ⟨pal.restrict (p.block_subset hi) x hx y hy xy,
        fun h => bad ⟨i, hi, x, hx, y, hy, xy, h⟩⟩⟩

/-- Vertices incident with an internal edge of the given colour. -/
def active (col : V → V → C) (A : Finset V) (r : C) : Finset V :=
  A.filter fun x => r ∈ incident col A x

theorem active_sub : active col A r ⊆ A := filter_subset _ _

theorem active_ends (sym : Symm col) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (xy : x ≠ y) (e : col x y = r) : x ∈ active col A r ∧ y ∈ active col A r :=
  ⟨mem_filter.mpr ⟨hx, mem_image.mpr ⟨y, mem_erase.mpr ⟨xy.symm, hy⟩, e⟩⟩,
    mem_filter.mpr ⟨hy, mem_image.mpr ⟨x, mem_erase.mpr ⟨xy, hx⟩, (sym _ _).trans e⟩⟩⟩

theorem Partition.separate (p : Partition col U I X R) (sym : Symm col)
    (g : Gallai col U) (adm : Admissible col U) (four : I.card = 4)
    {e : V} (he : e ∈ I) (hr : r ∈ R) (hs : s ∈ R) (rs : r ≠ s) :
    Disjoint (active col (X e) r) (active col (X e) s) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨mx, seen⟩ := mem_filter.mp hx
  obtain ⟨y, my, ey⟩ := mem_image.mp seen
  obtain ⟨z, mz, ez⟩ := mem_image.mp (mem_filter.mp hx').2
  obtain ⟨T, sub, nt, pt⟩ := fork sym (g.restrict (p.block_subset he)) mx
    (mem_erase.mp my).2 (mem_erase.mp mz).2 (mem_erase.mp my).1.symm
    (mem_erase.mp mz).1.symm ey ez rs
  have pair : ({r,s} : Finset C) ⊆ R := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  have := p.inflate adm he sub (pt.enlarge pair)
  omega

/-- Removing covers of the active sets removes both base colours from the remainder. -/
theorem remove_covers (sym : Symm col) (pal : Palette col A K) (hr : R = {r,s})
    {D F : Finset V} (cleanR : ¬ Edge col (active col A r \ D) r)
    (cleanS : ¬ Edge col (active col A s \ F) s) :
    Palette col (A \ (D ∪ F)) (K \ R) := by
  intro x hx y hy xy
  obtain ⟨mx, nx⟩ := mem_sdiff.mp hx
  obtain ⟨my, ny⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨pal _ mx _ my xy, ?_⟩
  intro edge
  rw [hr] at edge
  simp only [mem_insert, mem_singleton] at edge
  rcases edge with e | e
  · obtain ⟨ax, ay⟩ := active_ends sym mx my xy e
    exact cleanR ⟨x, mem_sdiff.mpr ⟨ax, fun h => nx (mem_union_left _ h)⟩,
      y, mem_sdiff.mpr ⟨ay, fun h => ny (mem_union_left _ h)⟩, xy, e⟩
  · obtain ⟨ax, ay⟩ := active_ends sym mx my xy e
    exact cleanS ⟨x, mem_sdiff.mpr ⟨ax, fun h => nx (mem_union_right _ h)⟩,
      y, mem_sdiff.mpr ⟨ay, fun h => ny (mem_union_right _ h)⟩, xy, e⟩

end SixGallai

#print axioms SixGallai.Palette.enlarge
#print axioms SixGallai.Partition.base_sum
#print axioms SixGallai.Partition.block_cut
#print axioms SixGallai.Partition.last_block
#print axioms SixGallai.Partition.exceptional
#print axioms SixGallai.active
#print axioms SixGallai.active_sub
#print axioms SixGallai.active_ends
#print axioms SixGallai.Partition.separate
#print axioms SixGallai.remove_covers
