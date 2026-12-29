import CubeCover
import CubeLong
import CubeFaceSize
import CubeFoldClique
import CubeSaturation

namespace CubeLayer

open Finset
open scoped Classical

variable {n r : ℕ}

section
variable {C : Type} {E : Edges n C} {i : Fin n} {x y : Vertex n}

private theorem reverse_near (h : Near i x y) : Near i y x := by
  rcases h with rfl | rfl | ⟨k, hk, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (partner_involution x i none).symm)
  · exact Or.inr (Or.inr ⟨k, hk, Or.inl (flip_twice x k).symm⟩)
  · exact Or.inr (Or.inr ⟨k, hk, Or.inr (partner_involution x i (some k)).symm⟩)

private theorem flip_antipode (x : Vertex n) {k : Fin n} (hk : k ≠ i) :
    flip (antipode x i) k = mate x i k := by
  funext a
  by_cases ha : a = i
  · subst a
    simp [flip, mate, antipode, Ne.symm hk]
  by_cases hb : a = k
  · subst a
    simp [flip, mate, antipode, hk]
  simp [flip, mate, antipode, ha, hb]

/-- Either end of a diagonal gives the same folded neighborhood. -/
private theorem drop_antipode (h : Near i (antipode x i) y) : Near i x y := by
  rcases h with rfl | rfl | ⟨k, hk, rfl | rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (partner_involution x i none)
  · exact Or.inr (Or.inr ⟨k, hk, Or.inr (flip_antipode x hk)⟩)
  · refine Or.inr (Or.inr ⟨k, hk, Or.inl ?_⟩)
    rw [← flip_antipode (antipode x i) hk,
      show antipode (antipode x i) i = x from partner_involution x i none]

private theorem near_of_hit (hn : n = r + 3) (h : Cover r E) {c : C}
    (hy : y i = x i) (he : E c x y ∨ E c x (antipode y i)) : Near i x y := by
  have edge {z : Vertex n} (hz : z i = x i) (e : E c x z) : Near i x z := by
    rcases long_edge hn hz ((h.edges x z).mp ⟨c, e⟩) with heq | ⟨k, hk, heq⟩
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr ⟨k, hk, Or.inr heq⟩)
  rcases he with e | e
  · exact edge hy e
  · have hne : Near i x (antipode y i) := edge ((partner_fixed y i none).trans hy) e
    exact reverse_near (drop_antipode (reverse_near hne))

private theorem owners_near (hn : n = r + 3) (h : Cover r E) {c : C}
    (hy : y i = x i) (ex : Owns E i c x) (ey : Owns E i c y) : Near i x y := by
  unfold Owns at ex ey
  have cross := cross_edge (h.symm c) (h.co c) ex ey
  rcases cross with e | e | e
  · exact near_of_hit hn h hy (Or.inl e)
  · exact near_of_hit hn h hy (Or.inr e)
  · have hy' : y i = antipode x i i := hy.trans (partner_fixed x i none).symm
    exact drop_antipode (near_of_hit hn h hy' e)

end

variable {E : Edges n (Fin (2 ^ r))}

private theorem mem_owners {i : Fin n} {b : Bool} {c : Fin (2 ^ r)} {x : Vertex n} :
    x ∈ (OnLayer i b).filter (Owns E i c) ↔ x i = b ∧ Owns E i c x := by
  simp [OnLayer]

/-- The layer has exactly enough room for four endpoints of every color. -/
private theorem layer_owners (hr : 2 ≤ r) (hn : n = r + 3) (h : Cover r E)
    (i : Fin n) (b : Bool) :
    (∀ c, ((OnLayer i b).filter (Owns E i c)).card = 4) ∧
    (∀ x ∈ OnLayer i b, ∀ c d, Owns E i c x → Owns E i d x → c = d) := by
  apply saturate (OnLayer i b) (Owns E i) 4
  · rw [Fintype.card_fin, layer_size hn]
  · intro x _
    apply (h.edges x (antipode x i)).mpr
    rw [hamming_antipode]
    omega
  · intro c
    apply folded_cap (show 5 ≤ n by omega) i
    intro x hx y hy
    obtain ⟨hx, ex⟩ := mem_owners.mp hx
    obtain ⟨hy, ey⟩ := mem_owners.mp hy
    exact owners_near hn h (hy.trans hx.symm) ex ey

theorem diagonal_facts (hr : 2 ≤ r) (hn : n = r + 3) (h : Cover r E) :
    (∀ i b c, ∃ x : Vertex n, x i = b ∧ Owns E i c x) ∧
    (∀ i x c d, Owns E i c x → Owns E i d x → c = d) ∧
    (∀ i x c, Center (E c) i x → Owns E i c x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i b c
    have hpos : 0 < ((OnLayer i b).filter (Owns E i c)).card := by
      rw [(layer_owners hr hn h i b).1 c]
      decide
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact ⟨x, mem_owners.mp hx⟩
  · intro i x
    exact (layer_owners hr hn h i (x i)).2 x (by simp [OnLayer])
  · intro i x c hc
    let s := (OnLayer i (x i)).filter (Owns E i c)
    have full : s.card = 4 := (layer_owners hr hn h i (x i)).1 c
    have spec (y : Vertex n) (hy : y ∈ s) : y i = x i ∧ Owns E i c y :=
      mem_owners.mp hy
    -- A center meets every diagonal of its color, so adjoining it preserves nearness.
    have hits (y : Vertex n) (hy : y ∈ s) : Near i x y := by
      obtain ⟨he, ey⟩ := spec y hy
      exact near_of_hit hn h he (hc y (antipode y i) he ((partner_fixed y i none).trans he) ey)
    have cap : (insert x s).card ≤ 4 := by
      apply folded_cap (show 5 ≤ n by omega) i
      intro y hy z hz
      rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with rfl | hz
      · exact Or.inl rfl
      · exact hits _ hz
      · exact reverse_near (hits _ hy)
      · obtain ⟨he, ey⟩ := spec y hy
        obtain ⟨hf, ez⟩ := spec z hz
        exact owners_near hn h (hf.trans he.symm) ey ez
    by_cases hx : x ∈ s
    · exact (spec x hx).2
    · rw [card_insert_of_notMem hx, full] at cap
      omega

end CubeLayer
