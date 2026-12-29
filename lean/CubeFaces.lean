import CubeLong
import CubeFaceSize
import CubeSaturation

namespace CubeLayer

open Finset
open scoped Classical

variable {n r : ℕ}

section
variable {C : Type} {E : Edges n C}

/-- An edge in a face changes every free coordinate. -/
private theorem face_edge (hn : n = r + 3) (h : Cover r E)
    {i j : Fin n} {x y : Vertex n} {c : C} (hij : i ≠ j)
    (hi : y i = x i) (hj : y j = x j) (he : E c x y) : y = mate x i j := by
  have ne : ∀ b : Bool, (!b) ≠ b := by decide
  rcases long_edge hn hi ((h.edges x y).mp ⟨c, he⟩) with rfl | ⟨k, _, rfl⟩
  · rw [antipode, ite_eq_right hij.symm] at hj
    exact (ne _ hj).elim
  · by_cases hjk : j = k
    · rw [hjk]
    · rw [mate, ite_eq_right (not_or.mpr ⟨hij.symm, hjk⟩)] at hj
      exact (ne _ hj).elim

/-- A cross edge between two pairs of one color forces the pairs to coincide. -/
private theorem unique_pair (hn : n = r + 3) (h : Cover r E) : FaceUnique E := by
  intro x y i j c hij hi hj ex ey
  have inv (z : Vertex n) : mate (mate z i j) i j = z :=
    partner_involution z i (some j)
  have yi : mate y i j i = x i := by simp [mate, hi]
  have yj : mate y i j j = x j := by simp [mate, hj]
  have xi : mate x i j i = x i := by simp [mate]
  have xj : mate x i j j = x j := by simp [mate]
  rcases cross_edge (h.symm c) (h.co c) ex ey with e | e | e | e
  · exact Or.inr (face_edge hn h hij hi hj e)
  · have eq := face_edge hn h hij yi yj e
    left
    rw [← inv y, eq, inv]
  · have eq := face_edge hn h hij (hi.trans xi.symm) (hj.trans xj.symm) e
    exact Or.inl (eq.trans (inv x))
  · have eq := face_edge hn h hij (yi.trans xi.symm) (yj.trans xj.symm) e
    right
    rw [← inv y, eq, inv]

end

variable {E : Edges n (Fin (2 ^ r))}

/-- The face has exactly two vertices per color, so every pair has a unique color. -/
private theorem face_count (hn : n = r + 3) (h : Cover r E) (hu : FaceUnique E)
    {i j : Fin n} (hij : i ≠ j) (x : Vertex n) :
    (∀ c, ∃ y : Vertex n, y i = x i ∧ y j = x j ∧ E c y (mate y i j)) ∧
    (∀ c d, E c x (mate x i j) → E d x (mate x i j) → c = d) := by
  let s := OnFace i j (x i) (x j)
  let p := fun c (y : Vertex n) => E c y (mate y i j)
  have hs : s.card = 2 * Fintype.card (Fin (2 ^ r)) := by
    rw [Fintype.card_fin]
    exact face_size hn hij _ _
  have hc : ∀ y ∈ s, ∃ c, p c y := by
    intro y _
    apply (h.edges y (mate y i j)).mpr
    rw [hamming_mate y hij]
    omega
  have hb : ∀ c, (s.filter (p c)).card ≤ 2 := by
    intro c
    by_cases ht : (s.filter (p c)).Nonempty
    · obtain ⟨u, hu'⟩ := ht
      obtain ⟨us, eu⟩ := mem_filter.mp hu'
      obtain ⟨ui, uj⟩ := (mem_filter.mp us).2
      have sub : s.filter (p c) ⊆ {u, mate u i j} := by
        intro v hv
        obtain ⟨vs, ev⟩ := mem_filter.mp hv
        obtain ⟨vi, vj⟩ := (mem_filter.mp vs).2
        rw [mem_insert, mem_singleton]
        exact hu u v i j c hij (vi.trans ui.symm) (vj.trans uj.symm) eu ev
      exact (card_le_card sub).trans (by simpa using card_insert_le u {mate u i j})
    · simp [not_nonempty_iff_eq_empty.mp ht]
  obtain ⟨full, unique⟩ := saturate s p 2 hs hc hb
  refine ⟨?_, unique x (by simp [s, OnFace])⟩
  intro c
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (s.filter (p c)).card by rw [full]; decide)
  obtain ⟨ys, ey⟩ := mem_filter.mp hy
  obtain ⟨yi, yj⟩ := (mem_filter.mp ys).2
  exact ⟨y, yi, yj, ey⟩

theorem face_facts (hn : n = r + 3) (h : Cover r E) :
    FaceUnique E ∧ EdgeUnique E ∧
    (∀ (i j : Fin n) (x : Vertex n) (c : Fin (2 ^ r)), i ≠ j →
      Center (E c) i x → E c x (mate x i j)) := by
  have hu := unique_pair hn h
  refine ⟨hu, ?_, ?_⟩
  · intro x i j c d hij
    exact (face_count hn h hu hij x).2 c d
  · intro i j x c hij hx
    obtain ⟨y, hi, hj, ey⟩ := (face_count hn h hu hij x).1 c
    have yi : mate y i j i = x i := by simp [mate, hi]
    have yj : mate y i j j = x j := by simp [mate, hj]
    -- The center meets the color's pair, and its only possible neighbor is its mate.
    rcases hx y (mate y i j) hi yi ey with e | e
    · exact (face_edge hn h hij hi hj e) ▸ e
    · exact (face_edge hn h hij yi yj e) ▸ e

end CubeLayer
