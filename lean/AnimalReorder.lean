import AnimalQuota

/-! Orders on adjacent rows determine the set of coordinates, regardless of the reading order. -/

namespace DirectedAnimals.Quota

open List Acute
open scoped Classical

def agree (u v : List ℤ) : Prop := ∀ c, c ≠ 0 → project c u = project c v

variable {l r a b : List Site} {u v : List ℤ} {c y z : ℤ} {p : Site}

theorem ordered_project (ol : ordered l) (or' : ordered r) (perm : l.Perm r) (c : ℤ) :
    project c (labels l) = project c (labels r) := by
  unfold project labels
  rw [filter_map,filter_map]
  congr 1
  apply (perm.filter _).eq_of_pairwise _ (Pairwise.filter _ ol) (Pairwise.filter _ or')
  intro p q hp hq h g
  have h₁ := (mem_filter.mp hp).2
  have h₂ := (mem_filter.mp hq).2
  simp only [Function.comp_apply,onPair_iff] at h₁ h₂
  have u := par_near c
  have e : near p.2 q.2 := by unfold near at *; omega
  exact False.elim (Nat.lt_asymm (h e) (g e.symm))

theorem joint_pair (h : near y z) :
    ∃ c : ℤ, c ≠ 0 ∧ onPair c y ∧ onPair c z := by
  unfold near at h
  by_cases e : 0 < max y z
  · refine ⟨max y z,by omega,?_⟩
    simp only [onPair_iff,parRow,ite_eq_left e]
    omega
  by_cases f : min y z < 0
  · refine ⟨min y z,by omega,?_⟩
    simp only [onPair_iff,parRow,ite_eq_right (show ¬0 < min y z by omega)]
    omega
  refine ⟨1,by decide,?_⟩
  simp only [onPair_iff,parRow]
  omega

theorem agree.mem (g : agree u v) (a : y ∈ u) : y ∈ v := by
  obtain ⟨c,hc,hy,_⟩ := joint_pair (y:=y) (z:=y) (by unfold near; omega)
  have t : y ∈ project c u := mem_filter.mpr ⟨a,hy⟩
  rw [g c hc] at t
  exact (mem_filter.mp t).1

theorem agree.tail (g : agree (y::u) (y::v)) : agree u v := by
  intro c hc
  have e := g c hc
  by_cases b : onPair c y <;> simpa [project,b] using e

theorem agree.far (g : agree (y::u) (v++y::(labels b))) (hy : y ∉ v)
    (hz : z ∈ v) : ¬near y z := by
  intro h
  obtain ⟨c,hc,e,f⟩ := joint_pair h
  have t := g c hc
  have a : z ∈ project c v := mem_filter.mpr ⟨hz,f⟩
  have m : y ∉ project c v := fun p => hy (mem_filter.mp p).1
  have eq : y::project c u = project c v ++ y::project c (labels b) := by
    simpa [project,e] using t
  cases h' : project c v with
  | nil => simp [h'] at a
  | cons w s =>
    rw [h',cons_append] at eq
    simp [h', (cons.inj eq).1] at m

/-- Move the first occurrence of a prescribed row to the front. -/
theorem pull (o : ordered r) (g : agree (y::u) (labels r)) :
    ∃ p : Site, ∃ t : List Site, p.2 = y ∧ r.Perm (p::t) ∧ ordered (p::t) := by
  obtain ⟨s,t,h,none⟩ := first_split (g.mem (mem_cons_self ..))
  obtain ⟨a,d,rfl,rfl,w⟩ := map_eq_append_iff.mp h
  obtain ⟨p,b,rfl,rfl,rfl⟩ := map_eq_cons_iff.mp w
  have f : agree (p.2::u) (labels a ++ p.2::labels b) := by simpa [labels] using g
  obtain ⟨oa,ob,cross⟩ := pairwise_append.mp o
  have hb := pairwise_cons.mp ob
  refine ⟨p,a++b,rfl,perm_middle,pairwise_cons.mpr ⟨?_,?_⟩⟩
  · intro q hq
    rcases mem_append.mp hq with v|v
    · exact fun e => False.elim (f.far none (mem_map.mpr ⟨q,v,rfl⟩) e)
    exact hb.1 q v
  exact pairwise_append.mpr ⟨oa,hb.2,fun q hq p hp =>
    cross q hq p (mem_cons_of_mem _ hp)⟩

theorem reorder (o : ordered r) (g : agree u (labels r)) :
    ∃ t : List Site, r.Perm t ∧ ordered t ∧ labels t = u := by
  induction u generalizing r with
  | nil =>
    have e : labels r = [] := by
      refine eq_nil_iff_forall_not_mem.mpr (fun a h => ?_)
      have rev : agree (labels r) [] := fun c hc => (g c hc).symm
      exact not_mem_nil (rev.mem h)
    exact ⟨r,Perm.refl _,o,e⟩
  | cons y u ih =>
    obtain ⟨p,t,rfl,f,h⟩ := pull o g
    have b : agree (p.2::u) (p.2::labels t) :=
      fun c hc => (g c hc).trans (ordered_project o h f c)
    obtain ⟨z,j,k,e⟩ := ih (pairwise_cons.mp h).2 b.tail
    refine ⟨p::z,f.trans (j.cons p),pairwise_cons.mpr ⟨?_,k⟩,?_⟩
    · exact fun q hq => (pairwise_cons.mp h).1 q (j.mem_iff.mpr hq)
    change p.2::labels z = _
    rw [e]

theorem perm_shape (e : l.Perm r) : l.toFinset = r.toFinset := by
  ext
  rw [mem_toFinset,mem_toFinset,e.mem_iff]

theorem same_pile (h : Pile l) (g : Pile r) (e : agree (labels l) (labels r)) :
    l.toFinset = r.toFinset := by
  obtain ⟨t,f,o,q⟩ := reorder g.order e
  have u := perm_shape f
  have gt : Pile t :=
    ⟨o,fun p hp => g.grid p (f.mem_iff.mpr hp),
      fun p hp => u ▸ g.grow p (f.mem_iff.mpr hp)⟩
  rw [h.unique gt q.symm,u]

end DirectedAnimals.Quota
