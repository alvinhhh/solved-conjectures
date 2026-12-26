import SixGallaiPartition

/-! Clique budgets across blocks and the disjointness of their triangle colours. -/
namespace SixGallai
open Finset

variable {V C : Type*} {col : V → V → C} {U A Z T W I : Finset V}
  {X : V → Finset V} {K R S : Finset C} {r c : C}

theorem Triangle.used (tri : Triangle col U c) (pal : Palette col U K) : c ∈ K := by
  obtain ⟨x, hx, y, hy, _, _, xy, _, _, e, _⟩ := tri
  exact e ▸ pal x hx y hy xy

noncomputable def colours (col : V → V → C) (U : Finset V) (S : Finset C) : Finset C := by
  classical
  exact S.filter (Triangle col U)

theorem mem_colours : c ∈ colours col U S ↔ c ∈ S ∧ Triangle col U c := by
  classical
  exact mem_filter

theorem Allowed.local_colours (allow : Allowed col U S) (sub : W ⊆ U) :
    Allowed col W (colours col W S) :=
  fun c tri => mem_colours.mpr ⟨allow c (tri.extend sub), tri⟩

variable [DecidableEq V]

theorem Triangle.clique (tri : Triangle col U c) (sym : Symm col) :
    ∃ T ⊆ U, T.card = 3 ∧ Palette col T {c} := by
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz, e, f, g⟩ := tri
  refine ⟨{x,y,z}, ?_, card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩, ?_⟩
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · intro a ha b hb ab
    have e' := (sym y x).trans e
    have f' := (sym z x).trans f
    have g' := (sym z y).trans g
    simp only [mem_insert, mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | contradiction | assumption

/-- A pair of cliques using the joining colour and one other colour cannot reach six. -/
theorem joined_pair (adm : Admissible col U)
    (left : A ⊆ U) (right : Z ⊆ U) (dis : Disjoint A Z)
    (cross : ∀ x ∈ A, ∀ y ∈ Z, col x y = r)
    (back : ∀ x ∈ Z, ∀ y ∈ A, col x y = r)
    (used : r ∈ K) (small : K.card ≤ 2)
    (pa : Palette col A K) (pz : Palette col Z K) : A.card + Z.card ≤ 5 := by
  rw [← card_union_of_disjoint dis]
  apply adm (A ∪ Z) (union_subset left right) K small
  intro x hx y hy xy
  rcases mem_union.mp hx with hxa | hxz <;> rcases mem_union.mp hy with hya | hyz
  · exact pa x hxa y hya xy
  · rw [cross x hxa y hyz]; exact used
  · rw [back x hxz y hya]; exact used
  · exact pz x hxz y hyz xy

/-- Admissibility bounds the sum of two monochromatic clique sizes across a cut. -/
theorem joined_cliques (sym : Symm col) (adm : Admissible col U)
    (left : A ⊆ U) (right : Z ⊆ U) (dis : Disjoint A Z)
    (cross : ∀ x ∈ A, ∀ y ∈ Z, col x y = r)
    (pa : Palette col A {c}) (pz : Palette col Z {c}) : A.card + Z.card ≤ 5 := by
  classical
  rw [← card_union_of_disjoint dis]
  apply adm (A ∪ Z) (union_subset left right) {r,c} card_le_two
  intro x hx y hy xy
  simp only [mem_insert, mem_singleton]
  rcases mem_union.mp hx with hxa | hxz <;> rcases mem_union.mp hy with hya | hyz
  · exact Or.inr (mem_singleton.mp (pa x hxa y hya xy))
  · exact Or.inl (cross x hxa y hyz)
  · exact Or.inl ((sym x y).trans (cross y hya x hxz))
  · exact Or.inr (mem_singleton.mp (pz x hxz y hyz xy))

theorem Partition.disjoint_colours (p : Partition col U I X R)
    (sym : Symm col) (adm : Admissible col U) (S : Finset C) :
    (I : Set V).PairwiseDisjoint (fun i => colours col (X i) S) := by
  intro i hi j hj ij
  apply disjoint_left.mpr
  intro c hci hcj
  obtain ⟨T, ht, nt, pt⟩ := (mem_colours.mp hci).2.clique sym
  obtain ⟨W, hw, nw, pw⟩ := (mem_colours.mp hcj).2.clique sym
  have cross : ∀ x ∈ T, ∀ y ∈ W, col x y = col i j :=
    fun x hx y hy => (p.2.2.2.2.2 i hi j hj ij).2 x (ht hx) y (hw hy)
  have size := joined_cliques sym adm (Subset.trans ht (p.block_subset hi))
    (Subset.trans hw (p.block_subset hj)) (Disjoint.mono ht hw (p.2.2.2.1 hi hj ij))
    cross pt pw
  omega

/-- Replace one representative by any clique in the base palette. -/
theorem Partition.inflate (p : Partition col U I X R) (adm : Admissible col U)
    {i : V} (hi : i ∈ I) (sub : T ⊆ X i) (pal : Palette col T R) :
    T.card + (I.card - 1) ≤ 5 := by
  have rep := p.2.2.2.2.1
  have out : Disjoint T (I.erase i) := by
    apply disjoint_left.mpr
    intro x hx he
    obtain ⟨xi, hxI⟩ := mem_erase.mp he
    exact p.apart hi hxI xi.symm (sub hx) (rep x hxI) rfl
  rw [← card_erase_of_mem hi, ← card_union_of_disjoint out]
  apply adm (T ∪ I.erase i)
    (union_subset (Subset.trans sub (p.block_subset hi))
      (Subset.trans (erase_subset _ _) p.reps)) R p.2.1
  intro x hx y hy xy
  rcases mem_union.mp hx with hxt | hxr <;> rcases mem_union.mp hy with hyt | hyr
  · exact pal x hxt y hyt xy
  · obtain ⟨yi, hyI⟩ := mem_erase.mp hyr
    have edge := p.2.2.2.2.2 i hi y hyI yi.symm
    rw [edge.2 x (sub hxt) y (rep y hyI)]
    exact edge.1
  · obtain ⟨xi, hxI⟩ := mem_erase.mp hxr
    have edge := p.2.2.2.2.2 x hxI i hi xi
    rw [edge.2 x (rep x hxI) y (sub hyt)]
    exact edge.1
  · exact p.reduced x (mem_erase.mp hxr).2 y (mem_erase.mp hyr).2 xy

variable [DecidableEq C]

/-- With five blocks, an internal base-colour edge would give a sixth vertex. -/
theorem Partition.clean (p : Partition col U I X R) (sym : Symm col)
    (adm : Admissible col U) (pal : Palette col U K) (five : I.card = 5)
    {i : V} (hi : i ∈ I) : Palette col (X i) (K \ R) := by
  intro x hx y hy xy
  refine mem_sdiff.mpr ⟨pal.restrict (p.block_subset hi) x hx y hy xy, ?_⟩
  intro used
  have sub : ({x,y} : Finset V) ⊆ X i := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have pair : Palette col {x,y} R := by
    intro a ha b hb ab
    have rev : col y x ∈ R := by rwa [sym]
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | contradiction | assumption
  have size := p.inflate adm hi sub pair
  rw [card_pair xy, five] at size
  omega

/-- The total triangle-colour budget is bounded both by the allowed set
and by the palette remaining after the two external colours are removed. -/
theorem Partition.colour_budget (p : Partition col U I X R) (sym : Symm col)
    (adm : Admissible col U) (pal : Palette col U K) (five : I.card = 5)
    (S : Finset C) :
    ∑ i ∈ I, (colours col (X i) S).card ≤ min S.card (K \ R).card := by
  rw [← card_biUnion (p.disjoint_colours sym adm S)]
  refine le_min (card_le_card ?_) (card_le_card ?_)
  · intro c hc
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hc
    exact (mem_colours.mp h).1
  · intro c hc
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hc
    exact (mem_colours.mp h).2.used (p.clean sym adm pal five hi)

end SixGallai

#print axioms SixGallai.Triangle.used
#print axioms SixGallai.colours
#print axioms SixGallai.mem_colours
#print axioms SixGallai.Allowed.local_colours
#print axioms SixGallai.Triangle.clique
#print axioms SixGallai.joined_pair
#print axioms SixGallai.joined_cliques
#print axioms SixGallai.Partition.disjoint_colours
#print axioms SixGallai.Partition.inflate
#print axioms SixGallai.Partition.clean
#print axioms SixGallai.Partition.colour_budget
