import AnimalSites

/-! The geometric rule is exactly the test on the preceding row labels. -/

namespace DirectedAnimals.Acute

open List
open scoped Classical

variable {A : Shape} {l r : List Site} {p : Site} {y : ℤ} {t w : List ℤ}
variable {n K H : ℕ}

theorem access_iff (w : List ℤ) :
    access [] w ↔ ∀ u y v, w = u++y::v → permit u.reverse y := by
  have aux (t w : List ℤ) :
      access t w ↔ ∀ u y v, w = u++y::v → permit (u.reverse++t) y := by
    constructor
    · intro h u y v eq
      rw [eq,access_append] at h
      exact h.2.1
    · induction w generalizing t with
      | nil => exact fun _ => trivial
      | cons y w ih =>
        intro h
        refine ⟨h [] y w rfl,ih (y::t) ?_⟩
        intro u x v e
        simpa only [reverse_cons,append_assoc,singleton_append] using
          h (y::u) x v (by rw [e,cons_append])
  simpa using aux [] w

theorem earlier_eq (o : ordered (l++p::r)) (hy : near y p.2) :
    earlier (l++p::r).toFinset p y = (labels l).reverse.count y := by
  have d : ordered l := (pairwise_append.mp o).1
  let f : Site → Bool := fun a => a.2 == y
  have m : (l++p::r).toFinset.filter (fun a => a.2 = y ∧ a.1 < p.1) =
      (l.filter f).toFinset := by
    ext a
    simp only [Finset.mem_filter,mem_toFinset,mem_filter,f,beq_iff_eq,mem_append,mem_cons]
    constructor
    · rintro ⟨u,e,h⟩
      refine ⟨?_,e⟩
      rcases u with v|v|v
      · exact v
      · subst a; omega
      · have b := (pairwise_cons.mp (pairwise_append.mp o).2.1).1 a v (e ▸ hy.symm)
        omega
    · rintro ⟨u,e⟩
      exact ⟨.inl u,e,(pairwise_append.mp o).2.2 a u p (by simp) (e ▸ hy)⟩
  rw [earlier,m,toFinset_card_of_nodup (d.nodup.filter f),count_reverse,
    count_eq_countP,labels,countP_map,countP_eq_length_filter]
  rfl

theorem rule_at (o : ordered (l++p::r)) :
    (p.2 = 0 ∨ 2 ≤ earlier (l++p::r).toFinset p (p.2-1) +
                      earlier (l++p::r).toFinset p (p.2+1)) ↔
    permit (labels l).reverse p.2 := by
  rw [earlier_eq o (by unfold near; omega : near (p.2-1) p.2),
      earlier_eq o (by unfold near; omega : near (p.2+1) p.2)]
  rfl

theorem Animal.pile (h : Animal l.toFinset) (o : ordered l) : Pile l :=
  ⟨o,fun q u => h.grid q (mem_toFinset.mpr u),fun q u => h.grow q (mem_toFinset.mpr u)⟩

theorem Animal.access (h : Animal l.toFinset) (o : ordered l) : access [] (labels l) := by
  apply (access_iff _).mpr
  intro u y v eq
  obtain ⟨a,b,rfl,rfl,e⟩ := map_eq_append_iff.mp eq
  obtain ⟨p,r,rfl,rfl,_⟩ := map_eq_cons_iff.mp e
  exact (rule_at o).mp (h.rule p (by simp))

theorem Pile.animal (h : Pile l) (u : l ≠ []) (v : access [] (labels l)) :
    Animal l.toFinset := by
  refine ⟨?_,fun a b => h.grid a (mem_toFinset.mp b),
    fun a b => h.grow a (mem_toFinset.mp b),?_⟩
  · cases l with
    | nil => contradiction
    | cons a l => rw [← h.init]; simp
  · intro p hp
    obtain ⟨a,r,rfl⟩ := mem_iff_append.mp (mem_toFinset.mp hp)
    exact (rule_at h.order).mpr ((access_iff _).mp v (labels a) p.2 (labels r)
      (by simp [labels]))

/-- Prescribe the extents on both sides of the source. -/
def extent (w : List ℤ) (K H : ℕ) : Prop :=
  ∀ y, y ∈ w ↔ -(K:ℤ) ≤ y ∧ y ≤ H

abbrev Shapes (n K H : ℕ) :=
  {A : Shape // A.card = n ∧ Animal A ∧
    ∀ y, (∃ p ∈ A, p.2 = y) ↔ -(K:ℤ) ≤ y ∧ y ≤ H}

abbrev Words (n K H : ℕ) :=
  {w : List ℤ // w.length = n ∧ access [] w ∧ chain 0 w ∧ extent w K H}

theorem extent_iff (l : List Site) :
    extent (labels l) K H ↔
    ∀ y, (∃ p ∈ l.toFinset, p.2 = y) ↔ -(K:ℤ) ≤ y ∧ y ≤ H := by
  simp [extent,labels]

theorem Shapes.list (a : Shapes n K H) :
    ∃ l : List Site, l.toFinset = a.val ∧ ordered l ∧ chain 0 (labels l) :=
  order_exists a.property.2.1.grid a.property.2.1.init

noncomputable def read (a : Shapes n K H) : Words n K H := by
  let l := a.list.choose
  have g : l.toFinset = a.val ∧ ordered l ∧ chain 0 (labels l) := a.list.choose_spec
  have h : Animal l.toFinset := g.1.symm ▸ a.property.2.1
  exact ⟨labels l,by
      rw [labels,length_map,← toFinset_card_of_nodup g.2.1.nodup,g.1,a.property.1],
    h.access g.2.1,g.2.2,(extent_iff l).mpr (g.1.symm ▸ a.property.2.2)⟩

theorem read_spec (a : Shapes n K H) :
    ∃ l : List Site, l.toFinset = a.val ∧ Pile l ∧ chain 0 (labels l) ∧
      labels l = (read a).val := by
  obtain ⟨f,o,c⟩ := a.list.choose_spec
  exact ⟨_,f,Animal.pile (f.symm ▸ a.property.2.1) o,c,rfl⟩

theorem read_bijective (n K H : ℕ) :
    Function.Bijective (read (n := n) (K := K) (H := H)) := by
  constructor
  · intro a b e
    obtain ⟨l,ha,fa,_,u⟩ := read_spec a
    obtain ⟨r,hb,fb,_,v⟩ := read_spec b
    rw [e,← v] at u
    obtain rfl := fa.unique fb u
    exact Subtype.ext (ha.symm.trans hb)
  · rintro ⟨w,hw,a,c,d⟩
    obtain ⟨l,hl,rfl⟩ := pile_exists a
    have ne : l ≠ [] := by
      have u := (d 0).mpr (by omega)
      rintro rfl
      exact not_mem_nil u
    let b : Shapes n K H := ⟨l.toFinset,
      by rw [toFinset_card_of_nodup hl.order.nodup,← hw,labels,length_map],
      hl.animal ne a,(extent_iff l).mp d⟩
    obtain ⟨r,hb,fb,v,e⟩ := read_spec b
    have g := order_unique fb.order hl.order v c hb
    exact ⟨b,Subtype.ext (e.symm.trans (congrArg labels g))⟩

end DirectedAnimals.Acute
