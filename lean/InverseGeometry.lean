import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! Diameter coordinates, rooted trees and allocation of children. -/

section
open SimpleGraph

namespace TreeIndex

variable {V : Type*} {G : SimpleGraph V}

/-- Index the unique path from a to b by distance from a. Equality in the
triangle inequality characterizes its vertices. -/
theorem spine (h : G.IsTree) (a b : V) :
    ∃ s : ℕ → V, s 0 = a ∧ s (G.dist a b) = b ∧
      (∀ i, i ≤ G.dist a b → G.dist a (s i) = i ∧ G.dist b (s i) = G.dist a b - i) ∧
      ∀ x, G.dist a x + G.dist b x = G.dist a b → x = s (G.dist a x) := by
  obtain ⟨p, hp, hl⟩ := h.connected.exists_path_of_dist a b
  refine ⟨p.getVert, p.getVert_zero, p.getVert_of_length_le hl.le, ?_, ?_⟩
  · intro i hi
    have hleft := dist_le (p.take i)
    have hright := dist_le (p.drop i)
    rw [Walk.take_length, hl, inf_eq_left.mpr hi] at hleft
    rw [Walk.drop_length, hl] at hright
    have htri : G.dist a b ≤ G.dist a (p.getVert i) + G.dist (p.getVert i) b :=
      h.connected.dist_triangle
    rw [dist_comm (u := b)]
    omega
  · intro x hx
    obtain ⟨q, hq⟩ := h.connected.exists_walk_length_eq_dist a x
    obtain ⟨r, hr⟩ := h.connected.exists_walk_length_eq_dist x b
    have hqr : (q.append r).length = G.dist a b := by
      rw [Walk.length_append, hq, hr, dist_comm (u := x) (v := b), hx]
    have heq : p = q.append r :=
      (h.existsUnique_path a b).unique hp ((q.append r).isPath_of_length_eq_dist hqr)
    rw [heq, ← hq, Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length]

/-- A vertex has at most one neighbor strictly closer to a fixed root. -/
theorem parent_unique (h : G.IsTree) {a x y z : V} (hy : G.Adj x y) (hz : G.Adj x z)
    (hya : G.dist a y < G.dist a x) (hza : G.dist a z < G.dist a x) : y = z := by
  obtain ⟨s, _, _, _, hs⟩ := spine h a x
  have hdy := h.dist_eq_dist_add_one_of_adj a hy
  have hdz := h.dist_eq_dist_add_one_of_adj a hz
  have ey : y = s (G.dist a y) := hs y (by rw [dist_eq_one_iff_adj.mpr hy]; omega)
  have ez : z = s (G.dist a z) := hs z (by rw [dist_eq_one_iff_adj.mpr hz]; omega)
  exact ey.trans ((congrArg s (show G.dist a y = G.dist a z by omega)).trans ez.symm)

/-- Every non-root vertex has a neighbor strictly closer to the root. -/
theorem parent_exists (h : G.IsTree) {a x : V} (hx : x ≠ a) :
    ∃ y, G.Adj x y ∧ G.dist a y < G.dist a x := by
  obtain ⟨s, _, _, hs, _⟩ := spine h x a
  have hpos := h.connected.pos_dist_of_ne hx
  obtain ⟨h1, h2⟩ := hs 1 hpos
  refine ⟨s 1, dist_eq_one_iff_adj.mp h1, ?_⟩
  rw [h2, dist_comm (u := a) (v := x)]
  omega

end TreeIndex
end

section
open SimpleGraph

namespace TreeIndex

variable {V : Type*} {G : SimpleGraph V}

private theorem crossing {a x b u : V} (p : G.Walk a x) (q : G.Walk x b)
    (r : G.Walk u b) (hu : u ∈ p.support) (he : r.edges ⊆ p.edges ++ q.edges) :
    ∃ m ∈ r.support, m ∈ p.support ∧ m ∈ q.support := by
  induction r with
  | nil => exact ⟨_, Walk.nil.start_mem_support, hu, q.end_mem_support⟩
  | @cons u v b huv r ih =>
    rw [Walk.edges_cons, List.cons_subset] at he
    rcases List.mem_append.mp he.1 with hp | hq
    · obtain ⟨m, hm, hmp, hmq⟩ := ih q (p.snd_mem_support_of_mem_edges hp) he.2
      exact ⟨m, r.support_subset_support_cons huv hm, hmp, hmq⟩
    · exact ⟨u, (r.cons huv).start_mem_support, hu, q.fst_mem_support_of_mem_edges hq⟩

private theorem dist_split {u v m : V} {p : G.Walk u v} (hp : p.length = G.dist u v)
    (hm : m ∈ p.support) : G.dist u v = G.dist u m + G.dist m v := by
  obtain ⟨l, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hm
  rw [Walk.length_append] at hp
  have := l.reachable.dist_triangle_left v
  have := dist_le l
  have := dist_le r
  omega

/-- The four-point inequality for the shortest-path metric of a tree. -/
theorem four_point (hG : G.IsTree) (a b x y : V) :
    G.dist a b + G.dist x y ≤ max (G.dist a x + G.dist b y) (G.dist a y + G.dist b x) := by
  classical
  obtain ⟨r, hr, lr⟩ := hG.connected.exists_path_of_dist a b
  obtain ⟨p, _, lp⟩ := hG.connected.exists_path_of_dist a x
  obtain ⟨q, _, lq⟩ := hG.connected.exists_path_of_dist x b
  -- The unique a-b path lies in any a-b walk, including a detour through x or y.
  have unique (w : G.Walk a b) : r = w.bypass :=
    Subtype.mk.inj ((hG.isAcyclic.subsingleton_path a b).elim ⟨r, hr⟩ ⟨_, w.bypass_isPath⟩)
  have he : r.edges ⊆ p.edges ++ q.edges := by
    rw [unique (p.append q), ← Walk.edges_append]
    exact (p.append q).edges_bypass_subset_edges
  obtain ⟨m, hmr, hmp, hmq⟩ := crossing p q r p.start_mem_support he
  have hab := dist_split lr hmr
  have hax := dist_split lp hmp
  have hxb := dist_split lq hmq
  obtain ⟨s, _, ls⟩ := hG.connected.exists_path_of_dist a y
  obtain ⟨t, _, lt⟩ := hG.connected.exists_path_of_dist y b
  rw [unique (s.append t)] at hmr
  have hm := (s.append t).support_bypass_subset_support hmr
  have hxy : G.dist x y ≤ G.dist x m + G.dist m y := hG.connected.dist_triangle
  have hmx : G.dist m x = G.dist x m := dist_comm
  have hmy : G.dist m y = G.dist y m := dist_comm
  have hby : G.dist b y = G.dist y b := dist_comm
  have hbx : G.dist b x = G.dist x b := dist_comm
  rcases (s.mem_support_append_iff t).mp hm with hms | hmt
  · have hay := dist_split ls hms
    omega
  · have hyb := dist_split lt hmt
    omega

/-- From any vertex, one of the two diameter endpoints is a farthest vertex. -/
theorem endpoint_bound (hG : G.IsTree) {a b : V}
    (hmax : ∀ x y, G.dist x y ≤ G.dist a b) (x y : V) :
    G.dist x y ≤ max (G.dist a x) (G.dist b x) := by
  have := four_point hG a b x y
  have := hmax a y
  have := hmax b y
  omega

/-- Across each edge the distance to a fixed target changes by one. -/
theorem adj_dist (hG : G.IsTree) (a : V) {x y : V} (hadj : G.Adj x y) :
    G.dist x a = G.dist y a + 1 ∨ G.dist y a = G.dist x a + 1 := by
  rw [show G.dist x a = G.dist a x from dist_comm, show G.dist y a = G.dist a y from dist_comm]
  exact hG.dist_eq_dist_add_one_of_adj a hadj

end TreeIndex
end

section
open SimpleGraph

namespace TreeIndex

variable {V : Type*} {G : SimpleGraph V}

private theorem rooted_parent (h : G.IsTree) (a : V) :
    ∃ p : V → V, p a = a ∧
      ∀ x, x ≠ a → G.Adj x (p x) ∧ G.dist a (p x) + 1 = G.dist a x := by
  have step (x : V) : ∃ y, (x = a → y = a) ∧
      (x ≠ a → G.Adj x y ∧ G.dist a y + 1 = G.dist a x) := by
    by_cases hx : x = a
    · exact ⟨a, fun _ => rfl, fun hn => (hn hx).elim⟩
    obtain ⟨y, hy, hlt⟩ := parent_exists h hx
    have := h.dist_eq_dist_add_one_of_adj a hy
    exact ⟨y, fun he => (hx he).elim, fun _ => ⟨hy, by omega⟩⟩
  choose p hp using step
  exact ⟨p, (hp a).1 rfl, fun x => (hp x).2⟩

/-- Away from the path between the endpoints, a step toward the first endpoint
also decreases distance to the second one. -/
private theorem toward_both (h : G.IsTree) {a b x y : V}
    (hadj : G.Adj x y) (hstep : G.dist a y + 1 = G.dist a x)
    (hfar : G.dist a b < G.dist a x + G.dist b x) :
    G.dist b y + 1 = G.dist b x := by
  have hf := four_point h a x b y
  rw [dist_eq_one_iff_adj.mpr hadj, dist_comm (u := x) (v := b)] at hf
  have := h.dist_eq_dist_add_one_of_adj b hadj
  omega

/-- A detour through x adds an even number of edges to the endpoint distance. -/
private theorem detour (h : G.IsTree) (a b x : V) :
    ∃ t : ℕ, G.dist a x + G.dist b x = G.dist a b + 2 * t := by
  induction n : G.dist a x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have htri : G.dist a b ≤ G.dist a x + G.dist x b := h.connected.dist_triangle
    rw [dist_comm (u := x) (v := b)] at htri
    rcases htri.eq_or_lt with he | hfar
    · exact ⟨0, by omega⟩
    have hx : x ≠ a := by
      intro he
      subst x
      rw [dist_self, dist_comm (u := b) (v := a)] at hfar
      omega
    obtain ⟨y, hy, hlt⟩ := parent_exists h hx
    have hstep : G.dist a y + 1 = G.dist a x := by
      have := h.dist_eq_dist_add_one_of_adj a hy
      omega
    have := toward_both h hy hstep hfar
    obtain ⟨u, hu⟩ := ih (G.dist a y) (by omega) y rfl
    exact ⟨u + 1, by omega⟩

/-- Coordinates relative to a diameter. The position i is measured from a,
and t counts steps off the diameter. The parent map moves toward a. -/
theorem coordinates (h : G.IsTree) (a b : V) (hmax : ∀ x y, G.dist x y ≤ G.dist a b) :
    ∃ (s : ℕ → V) (i t : V → ℕ) (p : V → V),
      (s 0 = a) ∧ (s (G.dist a b) = b) ∧
      (∀ j, j ≤ G.dist a b → i (s j) = j ∧ t (s j) = 0) ∧
      (∀ x, t x = 0 → x = s (i x)) ∧
      (∀ x, t x ≤ i x ∧ i x + t x ≤ G.dist a b) ∧
      (∀ x, G.dist a x = i x + t x ∧ G.dist b x = G.dist a b - i x + t x) ∧
      (p a = a) ∧
      (∀ x, x ≠ a → G.Adj x (p x) ∧ G.dist a (p x) + 1 = G.dist a x) ∧
      (∀ x, t x = 0 → p x = s (i x - 1)) ∧
      (∀ x, t x ≠ 0 → i (p x) = i x ∧ t (p x) + 1 = t x) := by
  obtain ⟨s, ha, hb, hs, hon⟩ := spine h a b
  obtain ⟨p, hpa, hp⟩ := rooted_parent h a
  choose t ht using detour h a b
  let i (x : V) := G.dist a x - t x
  have hi (x : V) : t x ≤ i x ∧ i x + t x ≤ G.dist a b := by
    have := ht x
    have := hmax a x
    have := hmax b x
    dsimp [i]
    omega
  have hd (x : V) : G.dist a x = i x + t x ∧ G.dist b x = G.dist a b - i x + t x := by
    have := ht x
    have := hmax a x
    have := hmax b x
    dsimp [i]
    omega
  refine ⟨s, i, t, p, ha, hb, ?_, ?_, hi, hd, hpa, hp, ?_, ?_⟩
  · intro j hj
    obtain ⟨hl, hr⟩ := hs j hj
    have := ht (s j)
    have := (hd (s j)).1
    omega
  · intro x hzero
    have := ht x
    have he := (hd x).1
    rw [show i x = G.dist a x by omega]
    exact hon x (by omega)
  · intro x hzero
    by_cases hx : x = a
    · subst x
      have := (hd a).1
      rw [dist_self] at this
      rw [hpa, show i a - 1 = 0 by omega, ha]
    obtain ⟨hadj, hstep⟩ := hp x hx
    have := h.dist_eq_dist_add_one_of_adj b hadj
    have := ht x
    have := ht (p x)
    have := (hd x).1
    rw [show i x - 1 = G.dist a (p x) by omega]
    exact hon (p x) (by omega)
  · intro x hpos
    have hsum := ht x
    have hx : x ≠ a := by
      intro he
      subst x
      rw [dist_self, dist_comm (u := b) (v := a)] at hsum
      omega
    obtain ⟨hadj, hstep⟩ := hp x hx
    have := toward_both (b := b) h hadj hstep (by omega)
    have := ht (p x)
    have := (hd x).1
    have := (hd (p x)).1
    omega

end TreeIndex
end

section
namespace TreeIndex

open SimpleGraph

variable {V : Type*} (p : V → V)

/-- Undirected graph of a parent map, omitting fixed-point loops. -/
def parentGraph : SimpleGraph V where
  Adj x y := x ≠ y ∧ (p x = y ∨ p y = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem parentGraph_adj (x y : V) :
    (parentGraph p).Adj x y ↔ x ≠ y ∧ (p x = y ∨ p y = x) := Iff.rfl

instance instDecidableRelParentGraph [DecidableEq V] : DecidableRel (parentGraph p).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (p x = y ∨ p y = x)))

variable (r : V) (d : V → ℕ)
  (hzero : d r = 0) (hroot : p r = r)
  (hstep : ∀ x, x ≠ r → d (p x) + 1 = d x)

include hstep in
private theorem parent_ne_self (x : V) (hx : x ≠ r) : p x ≠ x := by
  intro h
  have h₁ := hstep x hx
  rw [h] at h₁
  omega

include hzero hstep in
private theorem parent_walk (x : V) : ∃ w : (parentGraph p).Walk x r, w.length = d x := by
  by_cases hx : x = r
  · subst x
    exact ⟨.nil, hzero.symm⟩
  obtain ⟨w, hw⟩ := parent_walk (p x)
  have he : (parentGraph p).Adj x (p x) :=
    ⟨(parent_ne_self p r d hstep x hx).symm, Or.inl rfl⟩
  exact ⟨.cons he w, by rw [Walk.length_cons, hw, hstep x hx]⟩
termination_by d x
decreasing_by have := hstep x hx; omega

include hzero hroot hstep in
theorem parentGraph_dist (x : V) : (parentGraph p).dist r x = d x := by
  rw [dist_comm]
  obtain ⟨w, hw⟩ := parent_walk p r d hzero hstep x
  refine le_antisymm ((dist_le w).trans_eq hw) ?_
  have lower {u v : V} (q : (parentGraph p).Walk u v) : d u ≤ d v + q.length := by
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
      have h : d a ≤ d b + 1 := by
        rcases hab with ⟨hne, h | h⟩
        · have ha : a ≠ r := by grind
          rw [← h, hstep a ha]
        · have hb : b ≠ r := by grind
          have hs := hstep b hb
          rw [h] at hs
          omega
      rw [Walk.length_cons]
      omega
  have hr : (parentGraph p).Reachable x r := ⟨w⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  simpa only [hzero, zero_add, hq] using lower q

include hzero hroot hstep in
theorem parentGraph_isTree [Fintype V] : (parentGraph p).IsTree := by
  classical
  have hc : (parentGraph p).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨r, fun x => ?_⟩
    obtain ⟨w, _⟩ := parent_walk p r d hzero hstep x
    exact ⟨w.reverse⟩
  refine isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  -- Each edge is contributed by a nonroot vertex.
  have hs : (parentGraph p).edgeFinset ⊆
      (Finset.univ.erase r).image (fun x => s(x, p x)) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeFinset, mem_edgeSet, parentGraph_adj] at he
      rcases he with ⟨hne, h | h⟩
      · have ha : a ≠ r := by grind
        exact Finset.mem_image.mpr ⟨a, by simp [ha], by simp [h]⟩
      · have hb : b ≠ r := by grind
        exact Finset.mem_image.mpr ⟨b, by simp [hb], by simp [h, Sym2.eq_swap]⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  exact (Nat.add_le_add_right ((Finset.card_le_card hs).trans Finset.card_image_le) 1).trans_eq
    (by rw [Finset.card_erase_add_one (Finset.mem_univ r), Finset.card_univ])

include hroot hstep in
theorem parentGraph_degree [Fintype V] [DecidableEq V] (x : V) :
    (parentGraph p).degree x = (if x = r then 0 else 1) +
      (Finset.univ.filter fun y => y ≠ r ∧ p y = x).card := by
  let children := Finset.univ.filter fun y => y ≠ r ∧ p y = x
  rw [← card_neighborFinset_eq_degree]
  by_cases hx : x = r
  · have hn : (parentGraph p).neighborFinset x = children := by
      ext y
      simp only [mem_neighborFinset, parentGraph_adj, children, Finset.mem_filter,
        Finset.mem_univ, true_and]
      grind
    rw [hn, ite_eq_left hx, zero_add]
  · have hn : (parentGraph p).neighborFinset x = insert (p x) children := by
      ext y
      simp only [mem_neighborFinset, parentGraph_adj, Finset.mem_insert, children,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have := parent_ne_self p r d hstep x hx
      grind
    have hp : p x ∉ children := by
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨hne, heq⟩
      have h₁ := hstep x hx
      have h₂ := hstep (p x) hne
      rw [heq] at h₂
      omega
    rw [hn, Finset.card_insert_of_notMem hp, ite_eq_right hx, Nat.add_comm]

end TreeIndex
end

section
namespace TreeIndex
open SimpleGraph

/-- Choosing the neighbor toward the root at every nonroot vertex recovers every edge. -/
theorem eq_parentGraph {V : Type*} {G : SimpleGraph V} (h : G.IsTree) (a : V) (p : V → V)
    (hroot : p a = a)
    (hstep : ∀ x, x ≠ a → G.Adj x (p x) ∧ G.dist a (p x) + 1 = G.dist a x) :
    G = parentGraph p := by
  have toward {x y : V} (he : G.Adj x y) (hxy : G.dist a y < G.dist a x) : p x = y := by
    have hx : x ≠ a := by
      rintro rfl
      simp at hxy
    obtain ⟨hp, hd⟩ := hstep x hx
    exact parent_unique h hp he (by omega) hxy
  ext x y
  rw [parentGraph_adj]
  constructor
  · intro he
    refine ⟨he.ne, ?_⟩
    have := h.dist_eq_dist_add_one_of_adj a he
    by_cases hxy : G.dist a y < G.dist a x
    · exact Or.inl (toward he hxy)
    · exact Or.inr (toward he.symm (by omega))
  · rintro ⟨hne, hxy | hyx⟩
    · have hx : x ≠ a := by grind
      rw [← hxy]
      exact (hstep x hx).1
    · have hy : y ≠ a := by grind
      rw [← hyx]
      exact (hstep y hy).1.symm

end TreeIndex
end

section
open scoped BigOperators

namespace TreeIndex

variable {V : Type*} [DecidableEq V]

/-- Allocate a finite set to prescribed fibers of the same total cardinality. -/
theorem allocate (s t : Finset V) (f : V → ℕ)
    (h : ∑ x ∈ s, f x = t.card) :
    ∃ p : V → V, (∀ y ∈ t, p y ∈ s) ∧
      ∀ x ∈ s, (t.filter (fun y => p y = x)).card = f x := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
      have ht : t = ∅ := Finset.card_eq_zero.mp (by simpa using h.symm)
      subst t
      exact ⟨id, by simp⟩
  | @insert a s ha ih =>
      have hsum : f a + ∑ x ∈ s, f x = t.card := by
        simpa only [Finset.sum_insert ha] using h
      have hle : f a ≤ t.card := by
        rw [← hsum]
        exact Nat.le_add_right _ _
      obtain ⟨u, hu, hucard⟩ := Finset.exists_subset_card_eq hle
      have hrest : ∑ x ∈ s, f x = (t \ u).card := by
        rw [Finset.card_sdiff_of_subset hu, hucard, ← hsum]
        simp
      obtain ⟨q, hq_mem, hq_count⟩ := ih (t \ u) hrest
      refine ⟨fun y => if y ∈ u then a else q y, ?_, ?_⟩
      · intro y hy
        by_cases hyu : y ∈ u
        · simp [hyu]
        · simpa [hyu] using
            Finset.mem_insert_of_mem (hq_mem y (Finset.mem_sdiff.mpr ⟨hy, hyu⟩))
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxs
        · subst x
          have hfilter : t.filter (fun y => (if y ∈ u then a else q y) = a) = u := by
            ext y
            constructor
            · intro hy
              obtain ⟨hyt, hya⟩ := Finset.mem_filter.mp hy
              by_contra hyu
              have hqy : q y ∈ s := hq_mem y (Finset.mem_sdiff.mpr ⟨hyt, hyu⟩)
              have hqa : q y = a := by simpa [hyu] using hya
              exact ha (hqa ▸ hqy)
            · intro hyu
              exact Finset.mem_filter.mpr ⟨hu hyu, by simp [hyu]⟩
          rw [hfilter, hucard]
        · have hax : a ≠ x := fun hax => ha (hax ▸ hxs)
          have hfilter : t.filter (fun y => (if y ∈ u then a else q y) = x) =
              (t \ u).filter (fun y => q y = x) := by
            ext y
            by_cases hyu : y ∈ u <;> simp [hyu, hax]
          rw [hfilter]
          exact hq_count x hxs

/-- Allocate all fibers of a partition at once; target sets may overlap. -/
theorem allocate_simultaneous {C : Type*} [DecidableEq C] [Fintype V]
    (g : V → C) (S T : C → Finset V) (f : V → ℕ)
    (hcover : ∀ y, y ∈ T (g y))
    (hclass : ∀ c y, y ∈ T c → g y = c)
    (h : ∀ c, ∑ x ∈ S c, f x = (T c).card) :
    ∃ p : V → V, (∀ y, p y ∈ S (g y)) ∧
      ∀ c x, x ∈ S c → ((T c).filter (fun y => p y = x)).card = f x := by
  classical
  let q : C → V → V := fun c => Classical.choose (allocate (S c) (T c) f (h c))
  have hq (c : C) : (∀ y ∈ T c, q c y ∈ S c) ∧
      ∀ x ∈ S c, ((T c).filter (fun y => q c y = x)).card = f x :=
    Classical.choose_spec (allocate (S c) (T c) f (h c))
  refine ⟨fun y => q (g y) y, ?_, ?_⟩
  · intro y
    exact (hq (g y)).1 y (hcover y)
  · intro c x hx
    have hfilter : (T c).filter (fun y => q (g y) y = x) =
        (T c).filter (fun y => q c y = x) := by
      apply Finset.filter_congr
      intro y hy
      rw [hclass c y hy]
    rw [hfilter]
    exact (hq c).2 x hx

end TreeIndex
end
