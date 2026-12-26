import CubeLayerColors

/-! The index count really is the number of distinct incident endpoints
at distance `n - 2` on the chosen side. -/

namespace CubeLayer

open Finset

variable {n : ℕ} {C : Type*}

theorem mate_injective_at (x : Vertex n) (i : Fin n) {j k : Fin n} (hj : j ≠ i)
    (e : mate x i j = mate x i k) : j = k := by
  by_contra h
  have he := congrFun e j
  simp [mate, hj, h] at he

theorem endpoint_as_mate (hn : 2 ≤ n) {x y : Vertex n} {i : Fin n}
    (hi : x i = y i) (hd : hamming x y = n - 2) :
    ∃! j : Fin n, j ≠ i ∧ mate x i j = y := by
  let diff := univ.filter fun a => x a ≠ y a
  let fixed := univ \ diff
  have hh : diff.card = n - 2 := hd
  have hc : fixed.card = 2 := by
    unfold fixed
    rw [card_sdiff_of_subset (subset_univ _), hh, card_univ, Fintype.card_fin]
    omega
  have hfixed (a : Fin n) : a ∈ fixed ↔ x a = y a := by simp [fixed, diff]
  have hm := (hfixed i).mpr hi
  have hf : (fixed.erase i).card = 1 := by rw [card_erase_of_mem hm, hc]
  obtain ⟨j, hj⟩ := card_eq_one.mp hf
  have ej : j ∈ fixed.erase i := by rw [hj]; exact mem_singleton_self _
  have hji := (mem_erase.mp ej).1
  have he : mate x i j = y := by
    funext a
    by_cases ha : a = i ∨ a = j
    · rw [mate, ite_eq_left ha]
      apply (hfixed a).mp
      rcases ha with rfl | rfl
      · exact hm
      exact (mem_erase.mp ej).2
    rw [mate, ite_eq_right ha]
    have hne : y a ≠ x a := by
      intro e
      have hmem : a ∈ fixed.erase i :=
        mem_erase.mpr ⟨fun eq => ha (Or.inl eq), (hfixed a).mpr e.symm⟩
      rw [hj, mem_singleton] at hmem
      exact ha (Or.inr hmem)
    exact (Bool.eq_not_of_ne hne).symm
  exact ⟨j, ⟨hji, he⟩, fun k h => mate_injective_at x i h.1 (h.2.trans he.symm)⟩

noncomputable def endpoints (E : Edges n C) (x : Vertex n) (i : Fin n) (c : C) :
    Finset (Vertex n) := by
  classical
  exact (degreeIndices E x i c).image (mate x i)

theorem endpoints_card (E : Edges n C) (x : Vertex n) (i : Fin n) (c : C) :
    (endpoints E x i c).card = (degreeIndices E x i c).card := by
  classical
  unfold endpoints
  apply card_image_of_injOn
  intro j hj k _ e
  exact mate_injective_at x i (mem_degreeIndices.mp hj).1 e

theorem mem_endpoints (hn : 2 ≤ n) {E : Edges n C} {x y : Vertex n} {i : Fin n} {c : C} :
    y ∈ endpoints E x i c ↔ x i = y i ∧ hamming x y = n - 2 ∧ E c x y := by
  classical
  rw [endpoints, mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hji, he⟩ := mem_degreeIndices.mp hj
    exact ⟨by simp [mate], hamming_mate x hji.symm, he⟩
  rintro ⟨hi, hd, he⟩
  obtain ⟨j, ⟨hji, eq⟩, _⟩ := endpoint_as_mate hn hi hd
  exact ⟨j, mem_degreeIndices.mpr ⟨hji, eq.symm ▸ he⟩, eq⟩

end CubeLayer

#print axioms CubeLayer.mate_injective_at
#print axioms CubeLayer.endpoint_as_mate
#print axioms CubeLayer.endpoints
#print axioms CubeLayer.endpoints_card
#print axioms CubeLayer.mem_endpoints
