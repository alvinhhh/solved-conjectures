import CubicRanks

/-! Realization and lexicographic comparison of zero ranks. -/
namespace BinomialRows.Cubic

private theorem zero_block (n : ℕ) :
    occ [0] (List.replicate n (0 : Fin 2)) = n ∧
    occ [1] (List.replicate n (0 : Fin 2)) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp +decide [List.replicate_succ, occ, ih.1, ih.2]

private theorem mono {r N : ℕ} {P : ℕ → ℕ} (h : Fits r N P)
    {i j : ℕ} (hij : i ≤ j) (hj : j < r) : P i ≤ P j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.2 j hj)

theorem realize {r N : ℕ} {P : ℕ → ℕ} (h : Fits r N P) :
    ∃ w : Bits, Ranks w r N P := by
  induction r generalizing N with
  | zero =>
    exact ⟨List.replicate N 0, (zero_block N).1, (zero_block N).2, fun i hi => by omega⟩
  | succ r ih =>
    have hb := h.1 r (by omega)
    have hpre : Fits r (P r) P :=
      ⟨fun _ hi => mono h hi.le (by omega), fun i hi => h.2 i (by omega)⟩
    obtain ⟨w,hz,ho,hr⟩ := ih hpre
    let z : Bits := 1 :: List.replicate (N - P r) 0
    have h0 : occ [0] z = N - P r := by simp +decide [z, occ, (zero_block _).1]
    have h1 : occ [1] z = 1 := by simp +decide [z, occ, (zero_block _).2]
    refine ⟨w ++ z, ?_, ?_, ?_⟩
    · rw [counts_append, hz, h0]; omega
    · rw [counts_append, ho, h1]
    · intro i hi
      rw [rank_append, hz, ho]
      by_cases he : i < r
      · rw [ite_eq_left he, hr _ he]
      · have : i = r := by omega
        subst i
        simp +decide [z, rank]

private theorem first_difference {v w : Bits}
    (hz : occ [0] v = occ [0] w) (ho : occ [1] v = occ [1] w)
    (hl : List.Lex (· < ·) v w) :
    ∃ i, i < occ [1] w ∧ (∀ k, k < i → rank v k = rank w k) ∧ rank w i < rank v i := by
  induction v generalizing w with
  | nil =>
    have he := (word_length w).trans (congrArg₂ (· + ·) hz.symm ho.symm)
    have : w = [] := List.length_eq_zero_iff.mp he
    subst w
    cases hl
  | cons a v ih =>
    cases w with
    | nil => cases hl
    | cons b w =>
      rcases List.cons_lex_cons_iff.mp hl with hab | ⟨rfl,h⟩
      · have ha : a = 0 := by omega
        have hb : b = 1 := by omega
        subst a b
        refine ⟨0, ?_, fun _ h' => by omega, ?_⟩ <;> simp +decide [occ, rank]
      · have x : occ [0] v = occ [0] w := by
          simp only [occ] at hz
          exact Nat.add_right_cancel hz
        have y : occ [1] v = occ [1] w := by
          simp only [occ] at ho
          exact Nat.add_right_cancel ho
        obtain ⟨i,hi,hk,he⟩ := ih x y h
        rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) a with rfl | rfl
        · refine ⟨i, ?_, ?_, ?_⟩
          · simpa +decide [occ]
          · intro k hki
            simp [rank, hk k hki]
          · simpa [rank]
        · refine ⟨i+1, ?_, ?_, ?_⟩
          · simpa +decide [occ]
          · intro k hki
            cases k with
            | zero => rfl
            | succ k => simpa +decide [rank] using hk k (by omega)
          · simpa +decide [rank]

theorem ranks_ext {v w : Bits} {r N : ℕ} {P : ℕ → ℕ}
    (hv : Ranks v r N P) (hw : Ranks w r N P) : v = w := by
  have no (a b : Bits) (ha : Ranks a r N P) (hb : Ranks b r N P) :
      ¬ List.Lex (· < ·) a b := by
    intro hl
    obtain ⟨i,hi,_,hlt⟩ := first_difference (ha.1.trans hb.1.symm)
      (ha.2.1.trans hb.2.1.symm) hl
    rw [hb.2.1] at hi
    rw [ha.2.2 i hi, hb.2.2 i hi] at hlt
    exact lt_irrefl _ hlt
  exact Std.Trichotomous.trichotomous (r := List.Lex (· < ·)) _ _ (no _ _ hv hw) (no _ _ hw hv)

theorem ranks_lex {v w : Bits} {r N : ℕ} {P Q : ℕ → ℕ}
    (hv : Ranks v r N P) (hw : Ranks w r N Q)
    {i : ℕ} (hi : i < r) (hp : ∀ k, k < i → P k = Q k) (hlt : P i < Q i) :
    List.Lex (· < ·) w v := by
  by_contra hn
  have h : List.Lex (· < ·) v w := by
    by_contra h'
    have eq := Std.Trichotomous.trichotomous (r := List.Lex (· < ·)) _ _ h' hn
    have := hv.2.2 i hi
    rw [eq, hw.2.2 i hi] at this
    omega
  obtain ⟨j,hj,hk,he⟩ := first_difference (hv.1.trans hw.1.symm)
    (hv.2.1.trans hw.2.1.symm) h
  rw [hw.2.1] at hj
  rw [hv.2.2 j hj, hw.2.2 j hj] at he
  rcases lt_trichotomy i j with hh | rfl | hh
  · have := hk i hh
    rw [hv.2.2 i hi, hw.2.2 i hi] at this
    omega
  · omega
  · exact (ne_of_lt he) (hp _ hh).symm

end BinomialRows.Cubic
