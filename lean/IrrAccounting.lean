import IrrThreshold
import IrrLosses
import IrrCut

/-! A deletion graph and its complement have the same degree classes. -/
noncomputable section
open scoped Classical
namespace Irr
open Finset

variable {V : Type} [Fintype V]

theorem valence_eq_degree (G : SimpleGraph V) (x : V) :
    valence G x = (G.degree x : ℤ) := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp [valence, arc, Finset.sum_boole]

theorem edge_sum (G : SimpleGraph V) :
    (∑ x, valence G x) = 2 * (G.edgeFinset.card : ℤ) := by
  simp_rw [valence_eq_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

def Good (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y → G.degree x ≠ G.degree y

theorem admissible_iff (G : SimpleGraph V) : Admissible G ↔ Good Gᶜ := by
  constructor
  · intro h x y he hd
    rw [G.degree_compl, G.degree_compl] at hd
    have hx := G.degree_lt_card_verts x
    have hy := G.degree_lt_card_verts y
    exact he.2 (h x y he.1 (by rw [valence_eq_degree, valence_eq_degree]; omega))
  · intro h x y hne he
    rw [valence_eq_degree, valence_eq_degree] at he
    by_contra hn
    apply h x y ⟨hne,hn⟩
    rw [G.degree_compl, G.degree_compl]
    omega

theorem required {l t D : ℕ} (ht : 1 ≤ t) (hd : 2*t < D) (hl : l+1 = t+D)
    (hn : Fintype.card V = (l+1).choose 2 + t)
    (G : SimpleGraph V) (ha : Admissible G) :
    finalSum l t D ≤ 2 * (G.edgeFinset.card : ℤ) := by
  obtain ⟨s,X,v,hv,hs,hn',he,hc⟩ := cut G ha l
  obtain ⟨hf,hw⟩ := from_cut l t D X v s hl hs (hn.symm.trans hn') hc
  have eq := (edge_sum G).symm.trans (he.trans hw)
  rw [eq]
  exact step_lower ht hd _ (hv.trans hf) _ hv (by omega)

theorem sum_parts {I : Type} [Fintype I] (C : I → Finset V) (hp : Parts C) (f : V → ℤ) :
    (∑ x, f x) = ∑ i, ∑ x ∈ C i, f x := by
  have e : ∀ i, ∑ x ∈ C i, f x = ∑ x, if x ∈ C i then f x else 0 := by
    intro i
    rw [← sum_filter]
    simp
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨i,hi,hu⟩ := hp x
  rw [sum_eq_single i, ite_eq_left hi]
  · exact fun j _ hne => ite_eq_right fun hx => hne (hu j hx)
  · simp

end Irr

#print axioms Irr.valence_eq_degree
#print axioms Irr.edge_sum
#print axioms Irr.Good
#print axioms Irr.admissible_iff
#print axioms Irr.required
#print axioms Irr.sum_parts
