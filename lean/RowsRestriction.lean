import RowsMachine
import Mathlib.Data.Set.Finite.List

/-! Increasing relabellings preserve the full pattern profile. Even if
the ambient alphabet is larger, the letter counts rule out extra
symbols in every competing representative. -/

namespace BinomialRows

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ}

theorem occ_map (e : α ↪o β) (p w : List α) :
    occ (p.map e) (w.map e) = occ p w := by
  induction w generalizing p with
  | nil => cases p <;> rfl
  | cons a w ih =>
    cases p with
    | nil => simp only [List.map_nil, occ]
    | cons x p =>
      have hi := ih (x::p)
      rw [List.map_cons] at hi
      simp only [List.map_cons, occ, hi, ih p, e.eq_iff_eq]

private theorem occ_support (p w : List α) (h : 0 < occ p w) : ∀ x ∈ p, x ∈ w := by
  induction w generalizing p with
  | nil =>
    cases p with
    | nil => simp
    | cons => simp [occ] at h
  | cons a w ih =>
    cases p with
    | nil => simp
    | cons x p =>
      rw [occ] at h
      by_cases hp : 0 < occ (x::p) w
      · exact fun z hz => List.mem_cons_of_mem _ (ih (x::p) hp z hz)
      by_cases hx : x = a
      · subst x
        rw [ite_eq_left rfl] at h
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih p (by omega) z hz)
      · rw [ite_eq_right hx] at h
        omega

private theorem outside (e : α ↪o β) {p : List β}
    (h : ¬ ∀ x ∈ p, x ∈ Set.range e) (w : List α) : occ p (w.map e) = 0 := by
  by_contra hn
  apply h
  intro x hx
  obtain ⟨a, _, ha⟩ := List.mem_map.mp (occ_support _ _ (Nat.pos_of_ne_zero hn) x hx)
  exact ⟨a, ha⟩

private theorem pullback (e : α ↪o β) {v : List β} (h : ∀ x ∈ v, x ∈ Set.range e) :
    ∃ u, v = List.map e u := by
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons a v ih =>
    obtain ⟨b, rfl⟩ := h a (by simp)
    obtain ⟨u, rfl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b::u, rfl⟩

theorem equivalent_map (e : α ↪o β) (k : ℕ) (v w : List α) :
    Equivalent k (v.map e) (w.map e) ↔ Equivalent k v w := by
  constructor
  · intro h p hp
    simpa only [occ_map] using h (p.map e) (by simpa only [List.length_map] using hp)
  · intro h p hp
    by_cases hs : ∀ x ∈ p, x ∈ Set.range e
    · obtain ⟨r, rfl⟩ := pullback e hs
      rw [List.length_map] at hp
      rw [occ_map, occ_map, h r hp]
    · rw [outside e hs, outside e hs]

private theorem lex_map (e : α ↪o β) (v w : List α) :
    List.Lex (· < ·) (v.map e) (w.map e) ↔ List.Lex (· < ·) v w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => simp [List.not_lex_nil]
    | cons => exact iff_of_true .nil .nil
  | cons a v ih =>
    cases w with
    | nil => simp [List.not_lex_nil]
    | cons b w =>
      simp only [List.map_cons, List.cons_lex_cons_iff, e.lt_iff_lt, e.eq_iff_eq, ih]

theorem least_map (e : α ↪o β) (hk : 1 ≤ k) (w : List α) :
    Least k (w.map e) ↔ Least k w := by
  constructor
  · intro h v hv hl
    exact h (v.map e) ((equivalent_map e k v w).mpr hv) ((lex_map e v w).mpr hl)
  · intro h v hv hl
    have hs : ∀ x ∈ v, x ∈ Set.range e := by
      intro x hx
      have he := hv [x] hk
      rw [occ_one, occ_one] at he
      have hm := List.count_pos_iff.mpr hx
      rw [he] at hm
      obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.count_pos_iff.mp hm)
      exact ⟨a, ha⟩
    obtain ⟨u, rfl⟩ := pullback e hs
    exact h u ((equivalent_map e k u w).mp hv) ((lex_map e u w).mp hl)

theorem restrict_residual (e : α ↪o β) (hk : 1 ≤ k) (H t : ℕ) (w : List α) :
    List.map e ⁻¹' residual k H t (w.map e) = residual k H t w := by
  ext z
  change ((z.map e).length ≤ H-t ∧ Least k (w.map e ++ z.map e)) ↔
    (z.length ≤ H-t ∧ Least k (w ++ z))
  rw [List.length_map, ← List.map_append, least_map e hk]

theorem row_mono [Fintype β] (e : α ↪o β) (hk : 1 ≤ k) (H t : ℕ) :
    rowCount α k H t ≤ rowCount β k H t := by
  let restrict : Set (List β) → Set (List α) := fun s => List.map e ⁻¹' s
  let rows := residual k H t '' {w : List β | w.length ≤ t}
  have hf : rows.Finite := (List.finite_length_le β t).image (residual k H t)
  have hs : residual k H t '' {w : List α | w.length ≤ t} ⊆ restrict '' rows := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨residual k H t (w.map e), ⟨w.map e, ?_, rfl⟩, restrict_residual e hk H t w⟩
    change (w.map e).length ≤ t
    rw [List.length_map]
    exact hw
  exact (Set.ncard_le_ncard hs (hf.image restrict)).trans (Set.ncard_image_le hf)

end BinomialRows
