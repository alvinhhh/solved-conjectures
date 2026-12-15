import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Push

/-! Finite directed graphs with arcs given by a relation. -/
namespace DigraphOrder
open Finset
variable {α : Type*}

def live (D : α → α → Prop) (X : Finset α) :=
  ∀ x ∈ X, ∃ y ∈ X, D x y

def short (D : α → α → Prop) (V : Finset α) (m : ℕ) :=
  ∃ X ⊆ V, X.Nonempty ∧ live D X ∧ X.card ≤ m

def two (D : α → α → Prop) (V : Finset α) :=
  ∀ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, y ≠ z ∧ D x y ∧ D x z

def closed (D : α → α → Prop) (V A : Finset α) :=
  ∀ x ∈ A, ∀ y ∈ V, D x y → y ∈ A

def narrow (D : α → α → Prop) (V A : Finset α) :=
  ∃ v, ∀ x ∈ A, ∀ y ∈ V, D x y → y ∈ A ∨ y = v

variable {D : α → α → Prop} {V A : Finset α}

theorem min_set (p : Finset α → Prop) (h : ∃ X, p X) :
    ∃ A, p A ∧ ∀ B, p B → A.card ≤ B.card := by
  classical
  have ex : ∃ n, ∃ X, p X ∧ X.card = n := by
    obtain ⟨X,hX⟩ := h
    exact ⟨_,X,hX,rfl⟩
  obtain ⟨Y,hY,e⟩ := Nat.find_spec ex
  exact ⟨Y,hY,fun B hB => e.le.trans (Nat.find_min' ex ⟨B,hB,rfl⟩)⟩

theorem closed_two (h : two D V) (sub : A ⊆ V) (hc : closed D V A) : two D A := by
  intro x hx
  obtain ⟨y,hy,z,hz,hne,he,hf⟩ := h x (sub hx)
  exact ⟨y,hc x hx y hy he,z,hc x hx z hz hf,hne,he,hf⟩

theorem narrow_live (h : two D V) (sub : A ⊆ V) (ht : narrow D V A) : live D A := by
  obtain ⟨v,hv⟩ := ht
  intro x hx
  obtain ⟨y,hy,z,hz,hne,he,hf⟩ := h x (sub hx)
  rcases hv x hx y hy he with hin|rfl
  · exact ⟨y,hin,he⟩
  rcases hv x hx z hz hf with hin|hez
  · exact ⟨z,hin,hf⟩
  exact False.elim (hne hez.symm)

private theorem target (h : two D V) (sub : A ⊆ V) (ne : A.Nonempty)
    (ht : narrow D V A) :
    ∃ v ∈ V, (∃ x ∈ A, D x v) ∧
      ∀ x ∈ A, ∀ y ∈ V, D x y → y ∈ A ∨ y = v := by
  by_cases hc : closed D V A
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,_,_,_,he,_⟩ := h x (sub hx)
    exact ⟨y,hy,⟨x,hx,he⟩, fun u hu z hz g => Or.inl (hc u hu z hz g)⟩
  unfold closed at hc
  push Not at hc
  obtain ⟨x,hx,v,hv,e,out⟩ := hc
  obtain ⟨w,hw⟩ := ht
  obtain rfl := (hw x hx v hv e).resolve_left out
  exact ⟨_,hv,⟨x,hx,e⟩,hw⟩

/-- If no live set takes at most half (rounded up), some vertex receives
an arc from every nonempty set having at most one external target. -/
theorem pivot (h : two D V) (hne : V.Nonempty)
    (bad : ¬ short D V ((V.card+1)/2)) :
    ∃ v ∈ V, ∀ S ⊆ V, S.Nonempty → narrow D V S → ∃ x ∈ S, D x v := by
  classical
  let p (S : Finset α) := S ⊆ V ∧ S.Nonempty ∧ narrow D V S
  obtain ⟨w,hw⟩ := hne
  obtain ⟨T,⟨ht,nt,bt⟩,small⟩ := min_set p
    ⟨V, Subset.rfl, ⟨w,hw⟩, w, fun _ _ _ hy _ => Or.inl hy⟩
  obtain ⟨v,hv,⟨a,ha,ea⟩,reach⟩ := target h ht nt bt
  have large (X : Finset α) (sx : X ⊆ V) (nx : X.Nonempty) (bx : narrow D V X) :
      (V.card+1)/2 < X.card :=
    lt_of_not_ge fun hx => bad ⟨X,sx,nx,narrow_live h sx bx,hx⟩
  refine ⟨v,hv,?_⟩
  intro S hs ns bs
  by_contra no
  have inter : (T ∩ S).Nonempty := by
    apply card_pos.mp
    have := card_le_card (union_subset ht hs)
    have := card_union_add_card_inter T S
    have := large T ht nt bt
    have := large S hs ns bs
    omega
  have bn : narrow D V (T ∩ S) := by
    obtain ⟨z,hz⟩ := bs
    refine ⟨z,?_⟩
    intro x hx y hy e
    obtain ⟨xt,xs⟩ := mem_inter.mp hx
    have yt := (reach x xt y hy e).resolve_right (fun he => no ⟨x,xs,he ▸ e⟩)
    exact (hz x xs y hy e).imp_left (fun ys => mem_inter.mpr ⟨yt,ys⟩)
  have incl : T ∩ S ⊆ T := inter_subset_left
  have eq := eq_of_subset_of_card_le incl (small _ ⟨incl.trans ht, inter,bn⟩)
  have ha' : a ∈ T ∩ S := by rw [eq]; exact ha
  exact no ⟨a,(mem_inter.mp ha').2,ea⟩

end DigraphOrder

#print axioms DigraphOrder.live
#print axioms DigraphOrder.short
#print axioms DigraphOrder.two
#print axioms DigraphOrder.closed
#print axioms DigraphOrder.narrow
#print axioms DigraphOrder.min_set
#print axioms DigraphOrder.closed_two
#print axioms DigraphOrder.narrow_live
#print axioms DigraphOrder.pivot
