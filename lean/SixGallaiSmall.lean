import SixGallaiFourCore

/-! Four blocks and three available colours. Each ordinary block is
monochromatic. The exceptional block is bounded by its two complements. -/
namespace SixGallai
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {col : V → V → C} {U I T : Finset V} {X : V → Finset V} {K R : Finset C} {r s : C}

/-- Vertices outside the active set, together with any subset of that set
avoiding its colour, still avoid that colour. -/
theorem Partition.append_bound (p : Partition col U I X R) (sym : Symm col)
    (adm : Admissible col U) (pal : Palette col U K) (three : K.card = 3)
    {e i : V} (he : e ∈ I) (hi : i ∈ I) (ei : e ≠ i) (hs : s ∈ R)
    (other : col e i ≠ s) (used : s ∈ K) (pi : Palette col (X i) (K \ R))
    (sub : T ⊆ active col (X e) s) (absent : ¬ Edge col T s) :
    (X e \ active col (X e) s).card + T.card + (X i).card ≤ 5 := by
  let D := X e \ active col (X e) s
  have incl : D ∪ T ⊆ X e := union_subset sdiff_subset (Subset.trans sub active_sub)
  have no : ¬ Edge col (D ∪ T) s := by
    rintro ⟨x, hx, y, hy, xy, h⟩
    obtain ⟨ax, ay⟩ := active_ends sym (incl hx) (incl hy) xy h
    have xt := (mem_union.mp hx).resolve_left fun m => (mem_sdiff.mp m).2 ax
    have yt := (mem_union.mp hy).resolve_left fun m => (mem_sdiff.mp m).2 ay
    exact absent ⟨x, xt, y, yt, xy, h⟩
  have left : Palette col (D ∪ T) (K.erase s) := by
    intro x hx y hy xy
    exact mem_erase.mpr ⟨fun h => no ⟨x,hx,y,hy,xy,h⟩,
      pal.restrict (p.block_subset he) x (incl hx) y (incl hy) xy⟩
  have right : Palette col (X i) (K.erase s) := by
    apply pi.enlarge
    intro c hc
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hc).2 (h.symm ▸ hs), (mem_sdiff.mp hc).1⟩
  have join : col e i ∈ K.erase s :=
    mem_erase.mpr ⟨other, pal e (p.reps he) i (p.reps hi) ei⟩
  have small : (K.erase s).card ≤ 2 := by rw [card_erase_of_mem used, three]
  have dis : Disjoint D T := Disjoint.mono_right sub disjoint_sdiff.symm
  rw [← card_union_of_disjoint dis]
  have cut := p.block_cut he hi ei (Subset.refl _) ⟨e, p.2.2.2.2.1 e he⟩ rfl
  have subset : X e ∪ X i ⊆ U := union_subset (p.block_subset he) (p.block_subset hi)
  exact cut.sum_le sym (adm.restrict subset) incl (Subset.refl _) join small left right

/-- If the exceptional block has size at least five, each active set is
nonempty, so a singleton can be appended to its complement. -/
theorem Partition.complement_bound (p : Partition col U I X R) (sym : Symm col)
    (adm : Admissible col U) (pal : Palette col U K) (three : K.card = 3)
    {e i : V} (he : e ∈ I) (hi : i ∈ I) (ei : e ≠ i) (hs : s ∈ R)
    (other : col e i ≠ s) (used : s ∈ K) (pi : Palette col (X i) (K \ R))
    (big : 5 ≤ (X e).card) :
    (X e \ active col (X e) s).card + (X i).card ≤ 4 := by
  by_cases h : (active col (X e) s).Nonempty
  · obtain ⟨z, hz⟩ := h
    have no : ¬ Edge col {z} s := by
      rintro ⟨x, hx, y, hy, xy, _⟩
      exact xy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
    have m := p.append_bound sym adm pal three he hi ei hs other used pi
      (singleton_subset_iff.mpr hz) no
    rw [card_singleton] at m
    omega
  · have no : ¬ Edge col ∅ s := by
      rintro ⟨x, hx, _⟩
      exact notMem_empty _ hx
    have m := p.append_bound sym adm pal three he hi ei hs other used pi (empty_subset _) no
    have pos := card_pos.mpr (show (X i).Nonempty from ⟨i, p.2.2.2.2.1 i hi⟩)
    rw [not_nonempty_iff_eq_empty.mp h, sdiff_empty, card_empty] at m
    omega

theorem Partition.four_three (p : Partition col U I X R) (sym : Symm col)
    (g : Gallai col U) (adm : Admissible col U) (pal : Palette col U K)
    (three : K.card = 3) (four : I.card = 4) (v : Sees col I R)
    (rs : r ≠ s) (base : R = {r,s}) {e a b d : V}
    (he : e ∈ I) (ha : a ∈ I) (hb : b ∈ I) (hd : d ∈ I)
    (ea : e ≠ a) (eb : e ≠ b) (ed : e ≠ d) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ca : col e a = r) (cb : col e b = s)
    (pa : Palette col (X a) (K \ R)) (pb : Palette col (X b) (K \ R))
    (pd : Palette col (X d) (K \ R))
    (order : U.card = (X e).card + (X a).card + (X b).card + (X d).card) :
    U.card ≤ 11 := by
  have kr := p.used v pal
  have hr : r ∈ R := by simp [base]
  have hs : s ∈ R := by simp [base]
  have one : (K \ R).card = 1 := by
    rw [card_sdiff_of_subset kr, three, base, card_pair rs]
  by_cases big : 5 ≤ (X e).card
  · have sa := p.complement_bound sym adm pal three he ha ea hs
      (fun h => rs (ca.symm.trans h)) (kr hs) pa big
    have sb := p.complement_bound sym adm pal three he hb eb hr
      (fun h => rs.symm (cb.symm.trans h)) (kr hr) pb big
    have dis := p.separate sym g adm four he hr hs rs
    have ra : active col (X e) r ⊆ X e \ active col (X e) s :=
      fun _ hx => mem_sdiff.mpr ⟨active_sub hx, disjoint_left.mp dis hx⟩
    have rb : active col (X e) s ⊆ X e \ active col (X e) r :=
      fun _ hx => mem_sdiff.mpr ⟨active_sub hx, disjoint_left.mp dis.symm hx⟩
    have ar := card_le_card ra
    have as' := card_le_card rb
    have na := card_sdiff_of_subset (active_sub (col := col) (A := X e) (r := s))
    have nb := card_sdiff_of_subset (active_sub (col := col) (A := X e) (r := r))
    have posa : 0 < (X a).card := card_pos.mpr ⟨a, p.2.2.2.2.1 a ha⟩
    have posb : 0 < (X b).card := card_pos.mpr ⟨b, p.2.2.2.2.1 b hb⟩
    have nd : (X d).card ≤ 2 := by
      by_cases er : col e d = r
      · have other : col e d ≠ s := fun h => rs (er.symm.trans h)
        have := p.complement_bound sym adm pal three he hd ed hs other (kr hs) pd big
        omega
      · have := p.complement_bound sym adm pal three he hd ed hr er (kr hr) pd big
        omega
    have sizeE : (X e).card ≤ 5 := by
      by_contra huge
      have mono : Palette col (active col (X e) s) R := by
        intro x hx y hy xy
        by_contra outside
        have sub : ({x,y} : Finset V) ⊆ active col (X e) s := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have no : ¬ Edge col {x,y} s := by
          rintro ⟨u, hu, w, hw, uw, eq⟩
          have m := palette_pair sym (mem_singleton_self (col x y)) u hu w hw uw
          have h : col x y = s := (mem_singleton.mp m).symm.trans eq
          exact outside (h.symm ▸ hs)
        have m := p.append_bound sym adm pal three he ha ea hs
          (fun h => rs (ca.symm.trans h)) (kr hs) pa sub no
        rw [card_pair xy] at m
        omega
      have m := p.inflate adm he active_sub mono
      omega
    omega
  · obtain ⟨h, eq⟩ := card_eq_one.mp one
    rw [eq] at pa pb pd
    have ma := joined_cliques sym adm (p.block_subset ha) (p.block_subset hb)
      (p.2.2.2.1 ha hb ab) (p.2.2.2.2.2 a ha b hb ab).2 pa pb
    have mb := joined_cliques sym adm (p.block_subset ha) (p.block_subset hd)
      (p.2.2.2.1 ha hd ad) (p.2.2.2.2.2 a ha d hd ad).2 pa pd
    have md := joined_cliques sym adm (p.block_subset hb) (p.block_subset hd)
      (p.2.2.2.1 hb hd bd) (p.2.2.2.2.2 b hb d hd bd).2 pb pd
    omega

end SixGallai

#print axioms SixGallai.Partition.append_bound
#print axioms SixGallai.Partition.complement_bound
#print axioms SixGallai.Partition.four_three
