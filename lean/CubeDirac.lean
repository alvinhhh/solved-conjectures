import CubeCover
import Mathlib.Data.Finset.Max

/-! Adjacent centers in a layer of a graph with chordal complement. -/

namespace CubeLayer

open Finset
open scoped Classical

variable {α : Type} {F : α → α → Prop}

private def CenterOn (F : α → α → Prop) (S : Finset α) (v : α) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, F y z → F v y ∨ F v z

private theorem CenterOn.neighbor {S : Finset α} {v : α} (hv : CenterOn F S v)
    (he : ∃ y ∈ S, ∃ z ∈ S, F y z) : ∃ w ∈ S, F v w := by
  obtain ⟨y, hy, z, hz, e⟩ := he
  rcases hv y hy z hz e with h | h
  · exact ⟨y, hy, h⟩
  · exact ⟨z, hz, h⟩

/-- A vertex of minimum rank has independent nonneighbors in the set. -/
private theorem exists_center (hs : ∀ x y, F x y → F y x) (hc : CoChordal F)
    (S : Finset α) (hS : S.Nonempty) : ∃ v ∈ S, CenterOn F S v := by
  obtain ⟨rank, hinj, horder⟩ := hc
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image rank hS
  have later (y : α) (hy : y ∈ S) (hne : y ≠ v) : rank v < rank y :=
    lt_of_le_of_ne (hmin y hy) (fun h => hne (hinj h.symm))
  refine ⟨v, hv, ?_⟩
  intro y hy z hz e
  by_cases ey : y = v
  · subst y
    exact Or.inr e
  by_cases ez : z = v
  · subst z
    exact Or.inl (hs _ _ e)
  by_cases h : F v y
  · exact Or.inl h
  right
  by_contra h'
  exact horder v y z (later y hy ey) (later z hz ez) h h' e

/-- A proper independent set in an induced subgraph misses some center. -/
private theorem center_outside (hs : ∀ x y, F x y → F y x) (hl : ∀ x, ¬F x x)
    (hc : CoChordal F) (S : Finset α) (K : α → Prop)
    (hind : ∀ x ∈ S, ∀ y ∈ S, K x → K y → ¬F x y)
    (hproper : ∃ x ∈ S, ¬K x) : ∃ u ∈ S, ¬K u ∧ CenterOn F S u := by
  induction S using Finset.strongInductionOn generalizing K with
  | _ S ih =>
    obtain ⟨x, hx, hxK⟩ := hproper
    by_cases he : ∃ y ∈ S, ∃ z ∈ S, F y z
    · obtain ⟨v, hv, hvC⟩ := exists_center hs hc S ⟨x, hx⟩
      by_cases hvK : K v
      · -- In the smaller graph, avoid all nonneighbors of v.
        obtain ⟨w, hw, hvw⟩ := hvC.neighbor he
        have hw' : w ∈ S.erase v :=
          mem_erase.mpr ⟨fun h => hl v (h ▸ hvw), hw⟩
        obtain ⟨u, hu, hu', huC⟩ := ih (S.erase v) (erase_ssubset hv) (fun t => ¬F v t)
          (fun y hy z hz hny hnz e =>
            (hvC y (mem_of_mem_erase hy) z (mem_of_mem_erase hz) e).elim hny hnz)
          ⟨w, hw', fun hn => hn hvw⟩
        have hvu : F v u := not_not.mp hu'
        have huS := mem_of_mem_erase hu
        refine ⟨u, huS, fun h => hind v hv u huS hvK h hvu, ?_⟩
        -- Adjacency to v covers every edge restored with v.
        intro y hy z hz e
        by_cases ey : y = v
        · exact Or.inl (ey.symm ▸ hs _ _ hvu)
        by_cases ez : z = v
        · exact Or.inr (ez.symm ▸ hs _ _ hvu)
        exact huC y (mem_erase.mpr ⟨ey, hy⟩) z (mem_erase.mpr ⟨ez, hz⟩) e
      · exact ⟨v, hv, hvK, hvC⟩
    · exact ⟨x, hx, hxK, fun y hy z hz e => (he ⟨y, hy, z, hz, e⟩).elim⟩

variable {n : ℕ}

theorem layer_centers {F : Vertex n → Vertex n → Prop}
    (hs : ∀ x y, F x y → F y x) (hl : ∀ x, ¬F x x) (hc : CoChordal F)
    (i : Fin n) (b : Bool)
    (he : ∃ x y : Vertex n, x i = b ∧ y i = b ∧ F x y) :
    ∃ u v : Vertex n, u i = b ∧ v i = b ∧ F u v ∧ Center F i u ∧ Center F i v := by
  let S := OnLayer i b
  have mem (x : Vertex n) : x ∈ S ↔ x i = b := by simp [S, OnLayer]
  have lift (x : Vertex n) (hx : x ∈ S) (h : CenterOn F S x) : Center F i x := by
    intro y z hy hz
    have hxb := (mem x).mp hx
    exact h y ((mem y).mpr (hy.trans hxb)) z ((mem z).mpr (hz.trans hxb))
  obtain ⟨x, y, hx, hy, e⟩ := he
  have hxS := (mem x).mpr hx
  obtain ⟨u, hu, _, huC⟩ := center_outside hs hl hc S (fun _ => False)
    (fun _ _ _ _ h => h.elim) ⟨x, hxS, id⟩
  obtain ⟨w, hw, huw⟩ := huC.neighbor ⟨x, hxS, y, (mem y).mpr hy, e⟩
  -- The nonneighbors of u, including u itself, form a proper independent set.
  obtain ⟨v, hv, huv, hvC⟩ := center_outside hs hl hc S (fun t => ¬F u t)
    (fun a ha d hd hna hnd edge => (huC a ha d hd edge).elim hna hnd)
    ⟨w, hw, fun hn => hn huw⟩
  exact ⟨u, v, (mem u).mp hu, (mem v).mp hv, not_not.mp huv, lift u hu huC, lift v hv hvC⟩

end CubeLayer
