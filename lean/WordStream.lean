import WordDefs

namespace WordsLower
open List
variable {α β : Type}

def At (w : ℕ → α) (s : ℕ) (L : List α) : Prop :=
  ∀ i < L.length, L[i]? = some (w (s+i))

theorem At.split {w : ℕ → α} {s : ℕ} {L R : List α} (h : At w s (L++R)) :
    At w s L ∧ At w (s+L.length) R := by
  constructor
  · intro i hi
    have t := h i (by simp; omega)
    rwa [getElem?_append_left hi] at t
  · intro i hi
    have t := h (L.length+i) (by simp [hi])
    rwa [getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at t

def accum (f : ℕ → List α) : ℕ → List α
  | 0 => []
  | k+1 => accum f k ++ f k

theorem accum_le (f : ℕ → List α) (hf : ∀ n, 0 < (f n).length) (n : ℕ) :
    n ≤ (accum f n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [accum, length_append]
    exact Nat.add_le_add ih (hf n)

theorem accum_prefix (f : ℕ → List α) {n m : ℕ} (h : n ≤ m) : accum f n <+: accum f m := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | step _ ih => exact ih.trans ⟨_, by rw [accum]⟩

theorem stream_exists [Nonempty α] (f : ℕ → List α) (hf : ∀ n, 0 < (f n).length) :
    ∃ w, ∀ n, At w 0 (accum f n) := by
  classical
  let a := Classical.choice (inferInstance : Nonempty α)
  refine ⟨fun i => (accum f (i+1))[i]?.getD a, ?_⟩
  intro n i hi
  rw [Nat.zero_add]
  have hj : i < (accum f (i+1)).length := accum_le f hf (i+1)
  have helper : ∀ j : ℕ, i < (accum f j).length →
      (accum f j)[i]? = (accum f (max n (i+1)))[i]? ∨ max n (i+1) < j := by
    intro j hj'
    by_cases le : j ≤ max n (i+1)
    · left
      obtain ⟨R, h⟩ := accum_prefix f le
      rw [← h, getElem?_append_left hj']
    · exact Or.inr (by omega)
  have e := (helper n hi).resolve_right (by omega)
  have e' := (helper (i+1) hj).resolve_right (by omega)
  change _ = some ((accum f (i+1))[i]?.getD a)
  rw [e.trans e'.symm, getElem?_eq_getElem hj]
  rfl

theorem At.take_range {w : ℕ → α} {L : List α} (h : At w 0 L) {n : ℕ} (hn : n ≤ L.length) :
    (range n).map w = L.take n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have e := h i (by omega)
    simp only [Nat.zero_add] at e
    rw [getElem?_take]
    simp [hi, e]
  · rw [getElem?_eq_none_iff.mpr (by simp; omega), getElem?_eq_none_iff.mpr (by simp; omega)]

theorem streams {f : ℕ → List α} {h : α → List β} {w : ℕ → α} {v : ℕ → β}
    (hf : ∀ n, 0 < (f n).length) (hw : ∀ n, At w 0 (accum f n))
    (hv : ∀ n, At v 0 (accum (fun k => (f k).flatMap h) n)) : Image h w v := by
  intro n i hi
  have e : accum (fun k => (f k).flatMap h) n = (accum f n).flatMap h := by
    clear hi
    induction n with
    | zero => rfl
    | succ n ih => rw [accum, accum, flatMap_append, ih]
  have a := hv n
  rw [e, ← take_append_drop n (accum f n), flatMap_append,
    ← (hw n).take_range (accum_le f hf n)] at a
  simpa only [Nat.zero_add] using a.split.1 i (by
    by_contra h'
    exact hi (getElem?_eq_none_iff.mpr (by omega)))

end WordsLower
