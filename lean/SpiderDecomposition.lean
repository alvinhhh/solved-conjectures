import SpiderDecompositionInterface
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Decomposing a tree into its branch hull and labelled arms

Section 1 of the Wang spider threshold proof. Unique paths make the hull
connected. Orient the tree away from a branch vertex. Each edge leaving
the hull starts a chain of increasing depth terminating at a leaf.
Parent uniqueness separates the chains. Lifting incident edges proves
both coverage and reflection of adjacency.
-/

open SimpleGraph Finset

namespace Spider.TreeArms
variable {V : Type} {T : SimpleGraph V} {r x y z : V}

lemma deg [Fintype (T.neighborSet x)] : Nat.card (T.neighborSet x) = T.degree x := by
  rw [Nat.card_eq_fintype_card, T.card_neighborSet_eq_degree]

/-- Without a branch, the degree sum leaves room for at most two leaves. -/
theorem has_branch [Finite V] (ht : T.IsTree)
    (hl : 3 ≤ Nat.card {v // Nat.card (T.neighborSet v) = 1}) :
    ∃ v, 3 ≤ Nat.card (T.neighborSet v) := by
  classical
  let := Fintype.ofFinite V
  by_contra! h
  have bd : (∑ v, (T.degree v + if T.degree v = 1 then 1 else 0)) ≤ ∑ _ : V, 2 := by
    apply sum_le_sum
    intro v _
    have hv := h v
    rw [deg] at hv
    split <;> omega
  simp only [sum_add_distrib, T.sum_degrees_eq_twice_card_edges, sum_boole,
    sum_const, card_univ, smul_eq_mul, Nat.cast_id] at bd
  simp only [deg] at hl
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hl
  have he := ht.card_edgeFinset
  omega

lemma path_closed (ht : T.IsTree) {B : Set V} (hb : (T.induce B).Connected)
    (hx : x ∈ B) (hy : y ∈ B) {p : T.Walk x y} (hp : p.IsPath)
    (hz : z ∈ p.support) : z ∈ B := by
  obtain ⟨q, hq⟩ := hb.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  let f : T.induce B →g T := { toFun := Subtype.val, map_rel' := fun e => e }
  have hf : Function.Injective f := Subtype.val_injective
  have he : p = q.map f :=
    Subtype.mk.inj ((ht.isAcyclic.subsingleton_path _ _).elim ⟨p,hp⟩ ⟨_,hq.map hf⟩)
  rw [he, Walk.support_map] at hz
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
  exact w.property

lemma branch_mem (h : 3 ≤ Nat.card (T.neighborSet r)) : r ∈ branchHull T :=
  fun _ _ hb => hb r h

lemma hull_connected (ht : T.IsTree) (hr : r ∈ branchHull T) :
    (T.induce (branchHull T)).Connected := by
  refine (connected_iff _).mpr ⟨?_, ⟨⟨r,hr⟩⟩⟩
  intro a b
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath a.val b.val
  refine ⟨p.induce (branchHull T) ?_⟩
  intro v hv B hc hB
  exact path_closed ht hc (a.property B hc hB) (b.property B hc hB) hp hv

lemma hull_forced [Finite V] (ht : T.IsTree) (B : Set V) (h : Good T B) :
    branchHull T ⊆ B := by
  classical
  let := Fintype.ofFinite V
  intro v hv
  apply hv B h.connected
  intro x hx
  rw [deg] at hx
  exact h.mem_of_degree_ge_three ht.isAcyclic hx

lemma leaf_outside [Finite V] (ht : T.IsTree) (hl : Nat.card (T.neighborSet x) = 1) :
    x ∉ branchHull T := by
  classical
  let := Fintype.ofFinite V
  intro hx
  have hc := ht.connected.induce_compl_singleton_of_degree_eq_one (v := x) (deg.symm.trans hl)
  exact hx _ hc (fun v hv (he : v = x) => by subst v; omega) rfl

/-- Edges oriented away from the fixed root. -/
structure Child (T : SimpleGraph V) (r x y : V) : Prop where
  adj : T.Adj x y
  depth : T.dist r y = T.dist r x + 1

lemma orient (ht : T.IsTree) (r : V) (h : T.Adj x y) :
    Child T r x y ∨ Child T r y x :=
  (ht.dist_eq_dist_add_one_of_adj r h).elim (fun e => .inr ⟨h.symm,e⟩) (fun e => .inl ⟨h,e⟩)

lemma Child.on_path (h : Child T r x y) (ht : T.IsTree)
    {p : T.Walk r y} (hp : p.IsPath) : x ∈ p.support := by
  obtain ⟨q,hq,eq⟩ := ht.connected.exists_path_of_dist r x
  have he : p = q.concat h.adj := by
    refine Subtype.mk.inj ((ht.isAcyclic.subsingleton_path _ _).elim ⟨p,hp⟩ ⟨_, ?_⟩)
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_concat, eq, h.depth]
  rw [he]
  exact q.support_subset_support_concat _ q.end_mem_support

lemma Child.unique (h : Child T r x z) (ht : T.IsTree) (k : Child T r y z) : x = y := by
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath r z
  exact (ht.isAcyclic.eq_penultimate_of_adj_end hp h.adj.symm (h.on_path ht hp)).trans
    (ht.isAcyclic.eq_penultimate_of_adj_end hp k.adj.symm (k.on_path ht hp)).symm

lemma Child.outside (h : Child T r x y) (ht : T.IsTree) (hr : r ∈ branchHull T)
    (hx : x ∉ branchHull T) : y ∉ branchHull T := by
  intro hy
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath r y
  exact hx (path_closed ht (hull_connected ht hr) hr hy hp (h.on_path ht hp))

lemma boundary_child (ht : T.IsTree) (hr : r ∈ branchHull T) (hx : x ∈ branchHull T)
    (hy : y ∉ branchHull T) (e : T.Adj x y) : Child T r x y :=
  (orient ht r e).resolve_right (fun h => h.outside ht hr hy hx)

/-- Index zero is the first vertex beyond the stem. -/
structure Ray (T : SimpleGraph V) (r x : V) where
  last : ℕ
  f : ℕ → V
  start : f 0 = x
  outside : ∀ i, i ≤ last → f i ∉ branchHull T
  step : ∀ i, i < last → Child T r (f i) (f (i+1))
  leaf : Nat.card (T.neighborSet (f last)) = 1

lemma leaf_iff [Finite V] : Nat.card (T.neighborSet y) = 1 ↔ ∃! v, T.Adj y v := by
  classical
  let := Fintype.ofFinite V
  rw [deg, degree_eq_one_iff_existsUnique_adj]

lemma no_third [Finite V] (hy : y ∉ branchHull T)
    (a : T.Adj y x) (b : T.Adj y z) (ne : x ≠ z) {w : V} (e : T.Adj y w) :
    w = x ∨ w = z := by
  classical
  let := Fintype.ofFinite V
  by_contra! h
  apply hy
  apply branch_mem
  rw [deg, ← T.card_neighborFinset_eq_degree]
  exact Finset.two_lt_card_iff.mpr ⟨w,x,z, (T.mem_neighborFinset _ _).mpr e,
    (T.mem_neighborFinset _ _).mpr a, (T.mem_neighborFinset _ _).mpr b, h.1,h.2,ne⟩

lemma next_or_leaf [Finite V] (ht : T.IsTree) (h : Child T r x y) :
    Nat.card (T.neighborSet y) = 1 ∨ ∃ z, Child T r y z := by
  by_cases hnext : ∃ z, Child T r y z
  · exact .inr hnext
  left
  refine leaf_iff.mpr ⟨x,h.adj.symm,fun z e => ?_⟩
  exact ((orient ht r e).resolve_left (fun hz => hnext ⟨z,hz⟩)).unique ht h

lemma exists_ray [Finite V] (ht : T.IsTree) (hr : r ∈ branchHull T)
    (h : Child T r x y) (hy : y ∉ branchHull T) : Nonempty (Ray T r y) := by
  classical
  let := Fintype.ofFinite V
  let m := univ.sup (T.dist r)
  suffices aux : ∀ n, m < T.dist r y + n → Nonempty (Ray T r y) from
    aux (m+1) (by omega)
  intro n
  induction n generalizing x y with
  | zero =>
    have hle : T.dist r y ≤ m := Finset.le_sup (f := T.dist r) (mem_univ y)
    omega
  | succ n ih =>
    intro hn
    rcases next_or_leaf ht h with hl | ⟨z,hz⟩
    · exact ⟨⟨0,fun _ => y,rfl,fun _ _ => hy,fun i hi => by omega,hl⟩⟩
    obtain ⟨q⟩ := ih hz (hz.outside ht hr hy) (by rw [hz.depth]; omega)
    refine ⟨⟨q.last+1, (fun | 0 => y | i+1 => q.f i), rfl, ?_, ?_, q.leaf⟩⟩
    · rintro (_|i) hi
      · exact hy
      · exact q.outside i (by omega)
    · rintro (_|i) hi
      · exact show Child T r y (q.f 0) from q.start.symm ▸ hz
      · exact q.step i (by omega)

/-- Each stem point indexes its arms by the outgoing boundary edges. -/
abbrev Exit (T : SimpleGraph V) (s : branchHull T) :=
  {v : V // T.Adj s.val v ∧ v ∉ branchHull T}

abbrev Family (T : SimpleGraph V) (r : V) :=
  ∀ s : branchHull T, ∀ a : Exit T s, Ray T r a.val

variable (Q : Family T r)

def len (s : branchHull T) (a : Exit T s) := (Q s a).last + 1

def embed : ArmVertex (len Q) → V
  | .inl s => s.val
  | .inr ⟨s,a,i⟩ => (Q s a).f i.val

lemma first (ht : T.IsTree) (hr : r ∈ branchHull T) (s : branchHull T) (a : Exit T s) :
    Child T r s.val ((Q s a).f 0) := by
  rw [(Q s a).start]
  exact boundary_child ht hr s.property a.property.2 a.property.1

lemma same_parent {x y u v : V} (ht : T.IsTree) (h : Child T r x u)
    (k : Child T r y v) (he : u = v) : x = y := by
  subst v
  exact h.unique ht k

/-- Trace a coincidence back to the two initial edges. A stem point
cannot coincide with a preceding arm vertex. -/
lemma disjoint_rays (ht : T.IsTree) (hr : r ∈ branchHull T)
    {s t : branchHull T} {a : Exit T s} {b : Exit T t}
    {i j : ℕ} (hi : i ≤ (Q s a).last) (hj : j ≤ (Q t b).last)
    (he : (Q s a).f i = (Q t b).f j) :
    s.val = t.val ∧ a.val = b.val ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      refine ⟨same_parent ht (first Q ht hr s a) (first Q ht hr t b) he, ?_, rfl⟩
      rwa [(Q s a).start, (Q t b).start] at he
    | succ j =>
      have e := same_parent ht (first Q ht hr s a) ((Q t b).step j hj) he
      exact ((Q t b).outside j (Nat.le_of_lt hj) (e ▸ s.property)).elim
  | succ i ih =>
    cases j with
    | zero =>
      have e := same_parent ht ((Q s a).step i hi) (first Q ht hr t b) he
      exact ((Q s a).outside i (Nat.le_of_lt hi) (e.symm ▸ t.property)).elim
    | succ j =>
      have e := same_parent ht ((Q s a).step i hi) ((Q t b).step j hj) he
      obtain ⟨hs,ha,ij⟩ := ih (Nat.le_of_lt hi) (Nat.le_of_lt hj) e
      exact ⟨hs,ha,congrArg Nat.succ ij⟩

lemma injective (ht : T.IsTree) (hr : r ∈ branchHull T) : Function.Injective (embed Q) := by
  rintro (s|⟨s,a,i⟩) (t|⟨t,b,j⟩) he
  · exact congrArg Sum.inl (Subtype.ext he)
  · exact ((Q t b).outside j.val (Nat.le_of_lt_succ j.isLt)
      ((show s.val = (Q t b).f j.val from he) ▸ s.property)).elim
  · exact ((Q s a).outside i.val (Nat.le_of_lt_succ i.isLt)
      ((show (Q s a).f i.val = t.val from he).symm ▸ t.property)).elim
  · obtain ⟨hs,ha,hij⟩ := disjoint_rays Q ht hr (s := s) (t := t) (a := a) (b := b)
      (i := i.val) (j := j.val) (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) he
    obtain rfl : s = t := Subtype.ext hs
    obtain rfl : a = b := Subtype.ext ha
    obtain rfl : i = j := Fin.ext hij
    rfl

abbrev model := armGraph (len Q) (T.induce (branchHull T))

lemma forward {u v : ArmVertex (len Q)} (h : (model Q).Adj u v) :
    T.Adj (embed Q u) (embed Q v) := by
  change ArmAdj _ _ u v at h
  cases h with
  | stem e => exact e
  | @attach s a i hi =>
    change T.Adj s.val ((Q s a).f i.val)
    rw [hi, (Q s a).start]
    exact a.property.1
  | @detach s a i hi =>
    change T.Adj ((Q s a).f i.val) s.val
    rw [hi, (Q s a).start]
    exact a.property.1.symm
  | @step s a i j h =>
    change T.Adj ((Q s a).f i.val) ((Q s a).f j.val)
    have hi : i.val ≤ (Q s a).last := Nat.le_of_lt_succ i.isLt
    have hj : j.val ≤ (Q s a).last := Nat.le_of_lt_succ j.isLt
    rcases h with h|h
    · rw [← h]
      exact ((Q s a).step i.val (by omega)).adj
    · rw [← h]
      exact ((Q s a).step j.val (by omega)).adj.symm

lemma predecessor (ht : T.IsTree) (hr : r ∈ branchHull T)
    (s : branchHull T) (a : Exit T s) (i : Fin (len Q s a)) :
    ∃ u, (model Q).Adj (armV (len Q) s a i) u ∧
      Child T r (embed Q u) ((Q s a).f i.val) := by
  rcases i with ⟨_|j,h⟩
  · exact ⟨stemV (len Q) s, ArmAdj.detach rfl, first Q ht hr s a⟩
  · refine ⟨armV (len Q) s a ⟨j, Nat.lt_of_succ_lt h⟩, ArmAdj.step (.inr rfl), ?_⟩
    exact (Q s a).step j (Nat.lt_of_succ_lt_succ h)

lemma parent_ne_child {x y z : V} (h : Child T r x y) (k : Child T r y z) :
    x ≠ z := by
  rintro rfl
  have := h.depth
  have := k.depth
  omega

/-- Lift any edge starting at an image point. At an internal arm vertex
the predecessor and successor already exhaust its degree. -/
lemma lift_edge [Finite V] (ht : T.IsTree) (hr : r ∈ branchHull T)
    (u : ArmVertex (len Q)) {y : V} (e : T.Adj (embed Q u) y) :
    ∃ v, (model Q).Adj u v ∧ embed Q v = y := by
  rcases u with s|⟨s,a,i⟩
  · by_cases hy : y ∈ branchHull T
    · exact ⟨stemV (len Q) ⟨y,hy⟩, ArmAdj.stem e, rfl⟩
    · let a : Exit T s := ⟨y,e,hy⟩
      exact ⟨armV (len Q) s a ⟨0,Nat.succ_pos _⟩, ArmAdj.attach rfl, (Q s a).start⟩
  · change T.Adj ((Q s a).f i.val) y at e
    obtain ⟨u,hu,hp⟩ := predecessor Q ht hr s a i
    have hi : i.val ≤ (Q s a).last := Nat.le_of_lt_succ i.isLt
    rcases hi.eq_or_lt with hi|hi
    · have hl : Nat.card (T.neighborSet ((Q s a).f i.val)) = 1 := hi.symm ▸ (Q s a).leaf
      exact ⟨u,hu,(leaf_iff.mp hl).unique hp.adj.symm e⟩
    · have hn := (Q s a).step i.val hi
      rcases no_third ((Q s a).outside _ hi.le) hp.adj.symm hn.adj
          (parent_ne_child hp hn) e with he|he
      · exact ⟨u,hu,he.symm⟩
      · exact ⟨armV (len Q) s a ⟨i.val+1, Nat.succ_lt_succ hi⟩,
          ArmAdj.step (.inl rfl), he.symm⟩

lemma surjective [Finite V] (ht : T.IsTree) (hr : r ∈ branchHull T) :
    Function.Surjective (embed Q) := by
  intro y
  have h := (reachable_iff_reflTransGen r y).mp (ht.connected r y)
  induction h with
  | refl => exact ⟨stemV (len Q) ⟨r,hr⟩,rfl⟩
  | tail _ e ih =>
    obtain ⟨u,rfl⟩ := ih
    obtain ⟨v,_,he⟩ := lift_edge Q ht hr u e
    exact ⟨v,he⟩

noncomputable def iso [Finite V] (ht : T.IsTree) (hr : r ∈ branchHull T) :
    model Q ≃g T where
  toEquiv := Equiv.ofBijective (embed Q) ⟨injective Q ht hr, surjective Q ht hr⟩
  map_rel_iff' := by
    intro u v
    change T.Adj (embed Q u) (embed Q v) ↔ (model Q).Adj u v
    refine ⟨fun e => ?_, forward Q⟩
    obtain ⟨w,hw,he⟩ := lift_edge Q ht hr u e
    exact (injective Q ht hr he) ▸ hw

def tip : Sigma (Exit T) → {v // Nat.card (T.neighborSet v) = 1}
  | ⟨s,a⟩ => ⟨(Q s a).f (Q s a).last, (Q s a).leaf⟩

lemma tip_injective (ht : T.IsTree) (hr : r ∈ branchHull T) : Function.Injective (tip Q) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ e
  obtain ⟨hs,ha,_⟩ := disjoint_rays Q ht hr (s := s) (t := t) (a := a) (b := b)
    le_rfl le_rfl (congrArg Subtype.val e)
  obtain rfl : s = t := Subtype.ext hs
  obtain rfl : a = b := Subtype.ext ha
  rfl

lemma tip_surjective [Finite V] (ht : T.IsTree) (hr : r ∈ branchHull T) :
    Function.Surjective (tip Q) := by
  rintro ⟨v,hv⟩
  obtain ⟨u,rfl⟩ := surjective Q ht hr v
  rcases u with s|⟨s,a,i⟩
  · exact (leaf_outside ht hv s.property).elim
  · have hi : i.val ≤ (Q s a).last := Nat.le_of_lt_succ i.isLt
    rcases hi.eq_or_lt with he|hlt
    · refine ⟨⟨s,a⟩, Subtype.ext ?_⟩
      exact congrArg (Q s a).f he.symm
    · obtain ⟨u,_,hp⟩ := predecessor Q ht hr s a i
      have hn := (Q s a).step i.val hlt
      exact (parent_ne_child hp hn ((leaf_iff.mp hv).unique hp.adj.symm hn.adj)).elim

noncomputable def package [Finite V] (ht : T.IsTree) (hr : r ∈ branchHull T) :
    Decomposition T where
  S := branchHull T
  hull := rfl
  connected := hull_connected ht hr
  forced := hull_forced ht
  A := Exit T
  finiteA := fun _ => by unfold Exit; infer_instance
  d := len Q
  pos := fun _ _ => Nat.succ_pos _
  iso := iso Q ht hr
  stem_eq := fun _ => rfl
  leaves := Equiv.ofBijective (tip Q) ⟨tip_injective Q ht hr, tip_surjective Q ht hr⟩
  tip_eq := fun _ _ => rfl

end Spider.TreeArms

namespace Spider
open TreeArms
variable {V : Type} {T : SimpleGraph V}

/-- The construction needs only one branch vertex. -/
theorem decompose_of_branch [Finite V] (ht : T.IsTree) {r : V}
    (hb : 3 ≤ Nat.card (T.neighborSet r)) : Nonempty (Decomposition T) := by
  have hr := branch_mem hb
  have rays (s : branchHull T) (a : Exit T s) : Nonempty (Ray T r a.val) :=
    exists_ray ht hr (boundary_child ht hr s.property a.property.2 a.property.1) a.property.2
  exact ⟨package (fun s a => Classical.choice (rays s a)) ht hr⟩

theorem decompose_of_three_leaves [Finite V] (ht : T.IsTree)
    (hl : 3 ≤ Nat.card {v // Nat.card (T.neighborSet v) = 1}) :
    Nonempty (Decomposition T) := by
  obtain ⟨_,hr⟩ := has_branch ht hl
  exact decompose_of_branch ht hr

/-- The tree decomposition in §1 of the spider threshold proof. -/
theorem decompose_tree [Finite V] (ht : T.IsTree)
    (hl : 5 ≤ Nat.card {v // Nat.card (T.neighborSet v) = 1}) :
    Nonempty (Decomposition T) :=
  decompose_of_three_leaves ht (le_trans (by decide : 3 ≤ 5) hl)

theorem decompose_tree_degree [Finite V] [T.LocallyFinite] (ht : T.IsTree)
    (hl : 5 ≤ Nat.card {v // T.degree v = 1}) : Nonempty (Decomposition T) := by
  apply decompose_tree ht
  simpa only [deg] using hl

/-- A direct form for use without unpacking the structure. The isomorphism
maps the tree into arm coordinates and sends each good set to a stem-containing set. -/
theorem exists_armGraph [Finite V] (ht : T.IsTree)
    (hl : 5 ≤ Nat.card {v // Nat.card (T.neighborSet v) = 1}) :
    ∃ (S : Type) (A : S → Type) (d : ∀ s, A s → ℕ) (H : SimpleGraph S)
      (e : T ≃g armGraph d H),
      Finite S ∧ Nonempty S ∧ H.Connected ∧ (∀ s, Finite (A s)) ∧
      (∀ s a, 0 < d s a) ∧
      Nat.card (Sigma A) = Nat.card {v // Nat.card (T.neighborSet v) = 1} ∧
      (∀ B, Good T B → ContainsStem d (e '' B)) ∧
      (∀ B, Good (armGraph d H) B → ContainsStem d B) := by
  obtain ⟨D⟩ := decompose_tree ht hl
  exact ⟨D.S, D.A, D.d, T.induce D.S, D.iso.symm, inferInstance, D.connected.nonempty,
    D.connected, D.finiteA, D.pos, D.card_arms, fun _ h => D.containsStem (h.map D.iso.symm),
    fun _ h => D.containsStem h⟩

end Spider

#print axioms Spider.exists_armGraph
#print axioms Spider.decompose_of_three_leaves
#print axioms Spider.decompose_tree
#print axioms Spider.decompose_tree_degree
#print axioms Spider.Decomposition.containsStem
#print axioms Spider.Decomposition.card_arms
