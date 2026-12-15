import OrderGrow

namespace DigraphOrder
open Finset
variable {α : Type*} {D : α → α → Prop} {V : Finset α} {s m : ℕ}

/-- At least s distinct out-neighbours in V at every vertex of V. -/
def degree (D : α → α → Prop) (V : Finset α) (s : ℕ) :=
  ∀ x ∈ V, ∃ T ⊆ V, s ≤ T.card ∧ ∀ y ∈ T, D x y

def graph (D : α → α → Prop) (V : Finset α) (s : ℕ) :=
  (∀ x ∈ V, ¬ D x x) ∧ degree D V s

def forces (V : Finset α) (m s d : ℕ) :=
  ∀ D : α → α → Prop, graph D V s → ∃ X ⊆ V, X.card = m ∧ degree D X d

theorem degree_one : degree D V 1 ↔ live D V := by
  constructor
  · intro h x hx
    obtain ⟨T,tv,tc,neigh⟩ := h x hx
    obtain ⟨y,hy⟩ := card_pos.mp tc
    exact ⟨y,tv hy,neigh y hy⟩
  intro h x hx
  obtain ⟨y,hy,e⟩ := h x hx
  exact ⟨{y},singleton_subset_iff.mpr hy,by simp,fun z hz => (mem_singleton.mp hz).symm ▸ e⟩

theorem degree_two (h : degree D V s) (hs : 2 ≤ s) : two D V := by
  intro x hx
  obtain ⟨T,tv,tc,neigh⟩ := h x hx
  obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp (hs.trans tc)
  exact ⟨a,tv ha,b,tv hb,ne,neigh a ha,neigh b hb⟩

def small (V : Finset α) (m s : ℕ) :=
  ∀ D : α → α → Prop, graph D V s → short D V m

theorem short_necessary (pos : 0 < m) (h : forces V m s 1) : small V m s := by
  intro R g
  obtain ⟨X,xv,sz,dx⟩ := h R g
  exact ⟨X,xv,card_pos.mp (by omega),degree_one.mp dx,sz.le⟩

/-- Redirect all outside vertices into the closed set W. A small live
witness in the redirected graph leaves a nonempty live witness in W. -/
theorem redirect (h : small V m s) (g : graph D V s) : localBound D V m := by
  classical
  intro W wv wn wc
  let R := fun x y => if x ∈ W then D x y else y ∈ W
  have rg : graph R V s := by
    constructor
    · intro x hx
      by_cases hw : x ∈ W
      · simpa [R,hw] using g.1 x hx
      simp [R,hw]
    intro x hx
    obtain ⟨a,ha⟩ := wn
    by_cases hw : x ∈ W
    · obtain ⟨T,tv,tc,arcs⟩ := g.2 x hx
      exact ⟨T,tv,tc,fun y hy => by simpa [R,hw] using arcs y hy⟩
    obtain ⟨T,tv,tc,arcs⟩ := g.2 a (wv ha)
    have tw : T ⊆ W := fun y hy => wc a ha y (tv hy) (arcs y hy)
    exact ⟨W,wv,tc.trans (card_le_card tw),fun y hy => by simp [R,hw,hy]⟩
  obtain ⟨X,xv,⟨x,hx⟩,lx,sz⟩ := h R rg
  have inside : ∀ y ∈ X, ∃ z ∈ X ∩ W, R y z := by
    intro y hy
    obtain ⟨z,hz,e⟩ := lx y hy
    refine ⟨z,mem_inter.mpr ⟨hz,?_⟩,e⟩
    by_cases hw : y ∈ W
    · exact wc y hw z (xv hz) (by simpa [R,hw] using e)
    simpa [R,hw] using e
  obtain ⟨z,hz,_⟩ := inside x hx
  refine ⟨X ∩ W, inter_subset_right, ⟨z,hz⟩, ?_, (card_le_card inter_subset_left).trans sz⟩
  intro u hu
  obtain ⟨ux,uw⟩ := mem_inter.mp hu
  obtain ⟨y,hy,e⟩ := inside u ux
  exact ⟨y,hy,by simpa [R,uw] using e⟩

theorem threshold (pos : 0 < m) (size : m ≤ V.card) (hs : 2 ≤ s) :
    forces V m s 1 ↔ small V m s := by
  refine ⟨short_necessary pos,?_⟩
  intro h R g
  obtain ⟨X,xv,lx,sz⟩ := interpolate (card_pos.mp (pos.trans_le size))
    (degree_two g.2 hs) pos size (redirect h g)
  exact ⟨X,xv,sz,degree_one.mpr lx⟩

theorem half_forces (pos : 0 < m) (size : m ≤ V.card) (hm : V.card ≤ 2*m) :
    forces V m 2 1 := by
  rw [threshold pos size le_rfl]
  intro D g
  obtain ⟨T,tv,tn,lt',st⟩ := half (degree_two g.2 le_rfl) (card_pos.mp (pos.trans_le size))
  exact ⟨T,tv,tn,lt',by omega⟩

end DigraphOrder

#print axioms DigraphOrder.degree
#print axioms DigraphOrder.graph
#print axioms DigraphOrder.forces
#print axioms DigraphOrder.degree_one
#print axioms DigraphOrder.degree_two
#print axioms DigraphOrder.small
#print axioms DigraphOrder.short_necessary
#print axioms DigraphOrder.redirect
#print axioms DigraphOrder.threshold
#print axioms DigraphOrder.half_forces
