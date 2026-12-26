import ChainSweepGeometry
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ChainSweep.Config

variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V] (F : Config k V)

/-- The two lower witnesses lie strictly below both upper witnesses, precisely
positive-length overlap of the two coordinate hulls. A shared endpoint does not count. -/
def Edge (X : Finset V) (i j : Fin k) : Prop :=
  ∃ x ∈ X, F.chain x = i ∧ ∃ y ∈ X, F.chain y = i ∧
  ∃ z ∈ X, F.chain z = j ∧ ∃ w ∈ X, F.chain w = j ∧
    F.p i j x < F.p i j y ∧ F.p i j x < F.p i j w ∧
    F.p i j z < F.p i j y ∧ F.p i j z < F.p i j w

def edges (X : Finset V) : Finset (Finset (Fin k)) := by
  classical
  exact (Finset.univ.powersetCard 2).filter fun s =>
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F.Edge X i j

def Proper (X : Finset V) (c : Fin k → Bool) :=
  ∀ ⦃i j⦄, F.Edge X i j → c i ≠ c j

variable {F} {X U W : Finset V} {i j : Fin k} {c : Fin k → Bool}

theorem Edge.mono (e : F.Edge U i j) (h : U ⊆ X) : F.Edge X i j := by
  obtain ⟨x, hx, xi, y, hy, yi, z, hz, zj, w, hw, wj, hlt⟩ := e
  exact ⟨x, h hx, xi, y, h hy, yi, z, h hz, zj, w, h hw, wj, hlt⟩

theorem Edge.ne (e : F.Edge X i j) : i ≠ j := by
  rintro rfl
  obtain ⟨x, _, _, y, _, _, z, _, _, w, _, _, h, _⟩ := e
  simp [p] at h

theorem Edge.symm (e : F.Edge X i j) : F.Edge X j i := by
  obtain ⟨x, hx, xi, y, hy, yi, z, hz, zj, w, hw, wj, hxy, hxw, hzy, hzw⟩ := e
  refine ⟨w, hw, wj, z, hz, zj, y, hy, yi, x, hx, xi, ?_⟩
  unfold p at *
  exact ⟨by linarith only [hzw], by linarith only [hxw],
    by linarith only [hzy], by linarith only [hxy]⟩

theorem Edge.mem (e : F.Edge X i j) : {i, j} ∈ F.edges X := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by simp [e.ne]⟩, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact e
  · exact e.symm
  · exact (hab rfl).elim

theorem edges_mono (h : U ⊆ X) : F.edges U ⊆ F.edges X := by
  classical
  intro s hs
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hs, fun i hi j hj hij => (he i hi j hj hij).mono h⟩

theorem edges_card (F : Config k V) (X : Finset V) : (F.edges X).card ≤ k.choose 2 := by
  classical
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])

theorem Proper.shrink (hc : F.Proper X c) (h : U ⊆ X) : F.Proper U c :=
  fun _ _ e => hc (e.mono h)

/-- Two equal directions preclude the same overlapping pair in both children. -/
theorem equal_directions (hi : F.Before U W i) (hj : F.Before U W j)
    (eu : F.Edge U i j) (ew : F.Edge W i j) : False := by
  obtain ⟨_, _, _, y, hy, yi, z, hz, zj, _, _, _, _, _, hzy, _⟩ := eu
  obtain ⟨x, hx, xi, _, _, _, _, _, _, w, hw, wj, _, hxw, _⟩ := ew
  have h₁ := F.own_mono yi xi (hi hy yi hx xi).le j
  have h₂ := F.own_mono zj wj (hj hz zj hw wj).le i
  unfold p at h₁ h₂ hzy hxw
  linarith only [h₁, h₂, hzy, hxw]

/-- Opposite directions force a genuine parent edge. The proof uses the
maximizing own coordinate and charges two within-child distances on each side. -/
theorem opposite_directions (a : F.Apart U W) (hu : U ⊆ X) (hw : W ⊆ X)
    (hi : F.Before U W i) (hj : F.Before W U j)
    (ui : F.Meets U i) (wi : F.Meets W i) (uj : F.Meets U j) (wj : F.Meets W j) :
    F.Edge X i j := by
  obtain ⟨x, hx, xi⟩ := ui
  obtain ⟨y, hy, yi⟩ := wi
  obtain ⟨z, hz, zj⟩ := uj
  obtain ⟨w, hv, vj⟩ := wj
  obtain ⟨t, ht⟩ := F.own_attained xi yi (hi hx xi hy yi).le
  have hm := F.own_mono vj zj (hj hv vj hz zj).le t
  have shift : F.d x y - F.d x z - F.d w y ≤ F.p i j y - F.p i j x := by
    have h₁ := F.p_le_d j t x z
    have h₂ := F.p_le_d j t w y
    unfold p at hm ht h₁ h₂ ⊢
    linarith only [hm, ht, h₁, h₂]
  have gap : F.p i j x + F.d x z + F.d w y < F.p i j y := by
    linarith only [shift, a.left hx hy hx hz, a.right hx hy hv hy, F.d_nonneg x z]
  have ux := F.p_le_d i j x z
  have wy := F.p_le_d i j w y
  refine ⟨x, hu hx, xi, y, hw hy, yi, z, hu hz, zj, w, hw hv, vj, ?_⟩
  exact ⟨by linarith only [gap, F.d_nonneg x z, F.d_nonneg w y],
    by linarith only [gap, wy, F.d_nonneg x z],
    by linarith only [gap, ux, F.d_nonneg w y], by linarith only [gap, ux, wy]⟩

/-- If neither child loses an unordered pair, directions provide a proper coloring. -/
theorem edge_drop (a : F.Apart U W) (hu : U ⊆ X) (hw : W ⊆ X)
    (hn : ¬ ∃ c, F.Proper X c) :
    (F.edges U).card < (F.edges X).card ∨ (F.edges W).card < (F.edges X).card := by
  classical
  by_contra! h
  have hU := Finset.eq_of_subset_of_card_le (edges_mono (F := F) hu) h.1
  have hW := Finset.eq_of_subset_of_card_le (edges_mono (F := F) hw) h.2
  let c : Fin k → Bool := fun i => decide (F.Before U W i)
  apply hn
  refine ⟨c, ?_⟩
  intro i j e hij
  have eu : F.Edge U i j := by
    have hm := e.mem
    rw [← hU] at hm
    exact (Finset.mem_filter.mp hm).2 i (by simp) j (by simp) e.ne
  have ew : F.Edge W i j := by
    have hm := e.mem
    rw [← hW] at hm
    exact (Finset.mem_filter.mp hm).2 i (by simp) j (by simp) e.ne
  have heq : F.Before U W i ↔ F.Before U W j := by simpa [c] using hij
  by_cases hi : F.Before U W i
  · exact equal_directions hi (heq.mp hi) eu ew
  · exact equal_directions ((a.direction i).resolve_left hi)
      ((a.direction j).resolve_left (mt heq.mpr hi)) ew eu

/-- A direction shared by all the indices of a single color that meet both sides. -/
theorem coherent (a : F.Apart U W) (hu : U ⊆ X) (hw : W ⊆ X)
    (hc : F.Proper X c) (S : Finset (Fin k)) (mono : ∀ i ∈ S, ∀ j ∈ S, c i = c j)
    (cover : ∀ i ∈ S, F.Meets U i ∧ F.Meets W i) :
    (∀ i ∈ S, F.Before U W i) ∨ (∀ i ∈ S, F.Before W U i) := by
  by_cases h : ∀ i ∈ S, F.Before U W i
  · exact .inl h
  push Not at h
  obtain ⟨j, hj, hnj⟩ := h
  right
  intro i hi
  refine (a.direction i).resolve_left (fun ha => ?_)
  exact hc (opposite_directions a hu hw ha ((a.direction j).resolve_left hnj)
    (cover i hi).1 (cover i hi).2 (cover j hj).1 (cover j hj).2) (mono i hi j hj)

end ChainSweep.Config

#print axioms ChainSweep.Config.edges_card
#print axioms ChainSweep.Config.equal_directions
#print axioms ChainSweep.Config.opposite_directions
#print axioms ChainSweep.Config.edge_drop
#print axioms ChainSweep.Config.coherent
