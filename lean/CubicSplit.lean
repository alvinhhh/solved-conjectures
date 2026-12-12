import CubicWords

namespace BinomialRows.Cubic

private theorem bounded_mono {r N : ℕ} {P : ℕ → ℕ} (hf : Fits r N P)
    {i j : ℕ} (hij : i ≤ j) (hj : j < r) : P i ≤ P j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hf.2 j hj)

theorem split_ranks {r N k U : ℕ} {P : ℕ → ℕ} (hf : Fits r N P)
    (hk : k < r) (hu : P k = U) :
    ∃ x y : Bits, Ranks x (k + 1) U P ∧
      Ranks y (r - (k + 1)) (N - U) (fun i => P (i + (k + 1)) - U) := by
  have hpre : Fits (k + 1) U P := by
    constructor
    · intro i hi
      rw [← hu]
      exact bounded_mono hf (by omega) hk
    · intro i hi
      exact hf.2 i (by omega)
  have hsuf : Fits (r - (k + 1)) (N - U) (fun i => P (i + (k + 1)) - U) := by
    constructor
    · intro i hi
      exact Nat.sub_le_sub_right (hf.1 (i + (k + 1)) (by omega)) U
    · intro i hi
      apply Nat.sub_le_sub_right
      exact bounded_mono hf (by omega) (by omega)
  obtain ⟨x, hx⟩ := realize hpre
  obtain ⟨y, hy⟩ := realize hsuf
  exact ⟨x, y, hx, hy⟩

theorem cross_ranks {r N k U : ℕ} {P Q : ℕ → ℕ} {x y : Bits}
    (hq : Fits r N Q) (hk : k < r) (hu : Q k = U)
    (hx : Ranks x (k + 1) U P)
    (hy : Ranks y (r - (k + 1)) (N - U) (fun i => Q (i + (k + 1)) - U)) :
    Ranks (x ++ y) r N (fun i => if i ≤ k then P i else Q i) := by
  have hUN : U ≤ N := by rw [← hu]; exact hq.1 k hk
  refine ⟨?_, ?_, ?_⟩
  · rw [counts_append, hx.1, hy.1]
    omega
  · rw [counts_append, hx.2.1, hy.2.1]
    omega
  · intro i hi
    dsimp only
    rw [rank_append, hx.1, hx.2.1]
    by_cases hik : i ≤ k
    · have hi' : i < k + 1 := by omega
      rw [ite_eq_left hi', hx.2.2 i hi', ite_eq_left hik]
    · have hi' : ¬i < k + 1 := by omega
      rw [ite_eq_right hi', ite_eq_right hik,
        hy.2.2 (i - (k + 1)) (by omega)]
      dsimp only
      have hshift : i - (k + 1) + (k + 1) = i := by omega
      rw [hshift]
      have hUi : U ≤ Q i := by
        rw [← hu]
        exact bounded_mono hq (by omega) hi
      omega

end BinomialRows.Cubic
