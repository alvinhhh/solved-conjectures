import CubeCover
import Mathlib.Data.Fintype.BigOperators

namespace CubeLayer

open Finset

variable {n r : ℕ}

/-- Flipping a free coordinate pairs the two halves of a set of vertices. -/
private theorem split_size (s : Finset (Vertex n)) (i : Fin n) (b : Bool)
    (closed : ∀ x ∈ s, flip x i ∈ s) :
    (s.filter fun x => x i = b).card * 2 = s.card := by
  have swap (x : Vertex n) : flip x i i = b ↔ x i ≠ b := by
    rw [flip_self]
    cases x i <;> cases b <;> decide
  have halves : (s.filter fun x => x i = b).card =
      (s.filter fun x => x i ≠ b).card := by
    refine card_bij' (fun x _ => flip x i) (fun x _ => flip x i) ?_ ?_
      (fun x _ => flip_twice x i) (fun x _ => flip_twice x i)
    · intro x hx
      obtain ⟨hs, hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨closed x hs, fun h => (swap x).mp h hb⟩
    · intro x hx
      obtain ⟨hs, hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨closed x hs, (swap x).mpr hb⟩
  rw [Nat.mul_two]
  conv_lhs => rhs; rw [halves]
  apply card_filter_add_card_filter_not

theorem layer_size (hn : n = r + 3) (i : Fin n) (b : Bool) :
    (OnLayer i b).card = 4 * 2 ^ r := by
  have h := split_size univ i b (fun _ _ => mem_univ _)
  have total : (univ : Finset (Vertex n)).card = 8 * 2 ^ r := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hn,
      pow_add, show (2 : ℕ) ^ 3 = 8 by decide, Nat.mul_comm]
  unfold OnLayer
  omega

theorem face_size (hn : n = r + 3) {i j : Fin n} (hij : i ≠ j) (b d : Bool) :
    (OnFace i j b d).card = 2 * 2 ^ r := by
  -- Flipping j preserves the layer at i.
  have h := split_size (OnLayer i b) j d (by
    intro x hx
    simpa only [OnLayer, mem_filter, flip_other x hij, mem_univ, true_and] using hx)
  rw [layer_size hn, OnLayer, filter_filter] at h
  unfold OnFace
  omega

end CubeLayer
