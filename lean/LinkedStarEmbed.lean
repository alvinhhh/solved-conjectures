import LinkedExtend

/-! The rooted-path case of the opposite-centers argument for even-linked double stars. -/
namespace LinkedStar
open Finset
variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
variable {X Y P : Finset α} {a x r : α} {d j n m k t : ℕ}

/-- A simple spine from r to a with two disjoint sets of new leaves. -/
def Copy (R : α → α → Prop) (r a : α) (len n m : ℕ) : Prop :=
  ∃ P L M : Finset α, Path R r P a ∧ P.card = len ∧
    L.card = n ∧ M.card = m ∧ Disjoint P L ∧ Disjoint P M ∧ Disjoint L M ∧
    (∀ v ∈ L, R r v) ∧ (∀ v ∈ M, R a v)

variable [DecidableRel R]

/-- Prepend the root to a reversed path and select the two sets of leaves. -/
theorem attach_leaves
    (sym : ∀ u v, R u v → R v u) (hd : Disjoint X Y)
    (hr : r ∉ X ∪ Y) (adj : ∀ v ∈ X, R r v)
    (p : Path R a P x) (hp : P ⊆ X ∪ Y) (hx : x ∈ X)
    (cx : (P ∩ X).card = d) (cy : (P ∩ Y).card = j)
    (left : X.card = n + d) (right : m + j ≤ (Y.filter (R a)).card) :
    Copy R r a (d + j + 1) n m := by
  have hnr : r ∉ P := fun h => hr (hp h)
  have cp : P.card = d + j := by
    have union : P ∩ X ∪ P ∩ Y = P := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hp]
    have dis : Disjoint (P ∩ X) (P ∩ Y) := by
      exact hd.mono inter_subset_right inter_subset_right
    have cc := card_union_of_disjoint dis
    rw [union,cx,cy] at cc
    exact cc
  have prv := (Path.point r).join (p.rev sym) (disjoint_singleton_left.mpr hnr) (adj x hx)
  rw [singleton_union] at prv
  have space : m ≤ ((Y.filter (R a)) \ P).card := by
    have h := card_le_card
      (show P ∩ Y.filter (R a) ⊆ P ∩ Y from inter_subset_inter (Subset.refl _) (filter_subset _ _))
    rw [card_sdiff]
    omega
  obtain ⟨M,hm,cm⟩ := exists_subset_card_eq space
  refine ⟨insert r P,X \ P,M,prv,?_,?_,cm,?_,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem hnr,cp]
  · rw [card_sdiff,left,cx,Nat.add_sub_cancel]
  · refine disjoint_insert_left.mpr ⟨?_,disjoint_left.mpr fun _ hv hs => (mem_sdiff.mp hs).2 hv⟩
    exact fun h => hr (mem_union_left _ (mem_sdiff.mp h).1)
  · refine disjoint_insert_left.mpr ⟨?_,disjoint_left.mpr fun _ hv hs => (mem_sdiff.mp (hm hs)).2 hv⟩
    exact fun h => hr (mem_union_right _ (mem_filter.mp (mem_sdiff.mp (hm h)).1).1)
  · exact disjoint_left.mpr fun _ h h' => disjoint_left.mp hd (mem_sdiff.mp h).1
      (mem_filter.mp (mem_sdiff.mp (hm h')).1).1
  · exact fun v hv => adj v (mem_sdiff.mp hv).1
  · exact fun _ h => (mem_filter.mp (mem_sdiff.mp (hm h)).1).2

/-- A general two-set sufficient condition for a copy with prescribed centers. -/
theorem rooted_copy
    (sym : ∀ u v, R u v → R v u) (irr : ∀ u, ¬ R u u)
    (hd : Disjoint X Y) (hr : r ∉ X ∪ Y) (adj : ∀ v ∈ X, R r v)
    (hj : 0 < j) (bound : 2 * j ≤ Y.card + 1)
    (hdj : j < d) (ha : a ∈ X) (left : X.card = n + d)
    (right : m + j ≤ (Y.filter (R a)).card)
    (internal : ∀ u ∈ X, d ≤ (X.filter (R u)).card + 1)
    (cross : ∀ u ∈ Y, d ≤ (X.filter (R u)).card)
    (total : ∀ u ∈ Y, X.card + j ≤ d + 1 + (X.filter (R u)).card + (Y.filter (R u)).card) :
    Copy R r a (d + j + 1) n m := by
  obtain ⟨P,y,p,hP,hy,cy⟩ := rooted_path sym irr hd hj bound hdj.le ha
    (by omega) cross total
  have le := unmarked_le hd p hy
  obtain ⟨Q,u,q,hQ,hu,cx,hY⟩ := extend_from_marked hd irr cross internal
    p.forget hP hy (by omega)
  exact attach_leaves sym hd hr adj q hQ hu cx (by rw [hY,cy]) left right

/-- In the intermediate range of the degree split an arbitrary high starting vertex
in X can serve as the m-leaf center of a red even-linked double star. -/
theorem intermediate_copy
    (sym : ∀ u v, R u v → R v u) (irr : ∀ u, ¬ R u u)
    (hd : Disjoint X Y) (hr : r ∉ X ∪ Y) (adj : ∀ v ∈ X, R r v)
    (ns : n ≤ 2 * m + k) (ht : 1 ≤ t) (htk : t ≤ k)
    (hx : X.card = n + k + t) (hy : Y.card + t = 2 * (m + k))
    (ha : a ∈ X) (high : m + k + 1 ≤ (Y.filter (R a)).card + t)
    (internal : ∀ u ∈ X, k + t ≤ (X.filter (R u)).card + 1)
    (cross : ∀ u ∈ Y, k + t ≤ (X.filter (R u)).card)
    (total : ∀ u ∈ Y, Y.card ≤ (X.filter (R u)).card + (Y.filter (R u)).card) :
    Copy R r a (2 * (k + 1)) n m := by
  have len : 2 * (k + 1) = k + t + (k + 1 - t) + 1 := by omega
  rw [len]
  apply rooted_copy sym irr hd hr adj (by omega) (by omega) (by omega)
    ha (by omega) (by omega) internal cross
  intro u hu
  have := total u hu
  omega

#print axioms intermediate_copy
end LinkedStar
