import CubeCover
import Mathlib.Data.Fintype.EquivFin

namespace CubeLayer

open Finset

variable {m n r q : ℕ}

/-- Embed a face by fixing all trailing coordinates to false. -/
private def pad (_hm : m ≤ n) (x : Vertex m) : Vertex n :=
  fun i => if hi : i.val < m then x ⟨i.val, hi⟩ else false

private theorem pad_cast (hm : m ≤ n) (x : Vertex m) (i : Fin m) :
    pad hm x (Fin.castLE hm i) = x i :=
  dite_eq_left i.isLt

private theorem pad_injective (hm : m ≤ n) : Function.Injective (pad hm) := by
  intro x y h
  funext i
  simpa only [pad_cast] using congrFun h (Fin.castLE hm i)

private theorem hamming_pad (hm : m ≤ n) (x y : Vertex m) :
    hamming (pad hm x) (pad hm y) = hamming x y := by
  symm
  unfold hamming
  refine card_bij (fun i _ => Fin.castLE hm i) ?_ ?_ ?_
  · intro i hi
    simpa only [mem_filter, mem_univ, pad_cast] using hi
  · intro i _ j _ hij
    exact Fin.ext (congrArg (fun k : Fin n => k.val) hij)
  · intro j hj
    have hne := (mem_filter.mp hj).2
    by_cases hjm : j.val < m
    · refine ⟨⟨j.val, hjm⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      simpa only [pad, dite_eq_left hjm] using hne
    · simp [pad, hjm] at hne

private theorem co_empty (m : ℕ) : CoChordal (fun _ _ : Vertex m => False) := by
  let e := Fintype.equivFin (Vertex m)
  refine ⟨fun x => (e x).val, fun _ _ h => e.injective (Fin.ext h), ?_⟩
  exact fun _ _ _ _ _ _ _ h => h

/-- Restrict each elimination order to a face and fill unused colors with empty graphs. -/
theorem restrict_cover (hn : r + 3 ≤ n) (hq : q ≤ 2 ^ r)
    {E : Edges n (Fin q)} (h : Cover r E) :
    ∃ E' : Edges (r + 3) (Fin (2 ^ r)), Cover r E' := by
  let E' : Edges (r + 3) (Fin (2 ^ r)) := fun c =>
    if hc : c.val < q then fun x y => E ⟨c.val, hc⟩ (pad hn x) (pad hn y)
    else fun _ _ => False
  refine ⟨E', ?_, ?_, ?_⟩
  · intro c x y hxy
    by_cases hc : c.val < q
    · simp only [E', dite_eq_left hc] at hxy ⊢
      exact h.symm _ _ _ hxy
    · simp [E', hc] at hxy
  · intro c
    by_cases hc : c.val < q
    · simp only [E', dite_eq_left hc]
      obtain ⟨rank, hinj, helim⟩ := h.co ⟨c.val, hc⟩
      refine ⟨rank ∘ pad hn, hinj.comp (pad_injective hn), ?_⟩
      exact fun x y z => helim (pad hn x) (pad hn y) (pad hn z)
    · simpa only [E', dite_eq_right hc] using co_empty (r + 3)
  · intro x y
    rw [← hamming_pad hn x y, ← h.edges]
    constructor
    · rintro ⟨c, hxy⟩
      by_cases hc : c.val < q
      · exact ⟨⟨c.val, hc⟩, by simpa only [E', dite_eq_left hc] using hxy⟩
      · simp [E', hc] at hxy
    · rintro ⟨c, hxy⟩
      refine ⟨⟨c.val, lt_of_lt_of_le c.isLt hq⟩, ?_⟩
      simp only [E', dite_eq_left c.isLt]
      exact hxy

end CubeLayer
