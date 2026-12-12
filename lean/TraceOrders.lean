import TraceAnswer
import TraceLeast

/-! Rank and disappearance from endpoint windows in a finite word. -/
namespace RationalPower.Circuits

open Finset

variable {α : Type*} [LinearOrder α]

theorem endpoint_visible (w X : ℕ → α) (n p e j : ℕ) (hp : 0 < p)
    (hx : ∀ i, X (i+p) = X i) (he : ∀ a < p, block X a e ∈ Fac w n e)
    (hj : j < e) : Visible w n j X := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < p
    · obtain ⟨s, hs, hblock⟩ := (mem_fac w n e _).mp (he i hi)
      apply (mem_fac w n (j+1) _).mpr
      refine ⟨s, by omega, ?_⟩
      apply (block_agree _ _ _ _ _).mpr
      intro t ht
      exact (block_agree _ _ _ _ _).mp hblock t (by omega)
    · have h : block X i (j+1) = block X (i-p) (j+1) := by
        apply (block_agree _ _ _ _ _).mpr
        intro t _
        rw [show i+t = i-p+t+p by omega, hx]
      rw [h]
      exact ih (i-p) (by omega)

theorem order_bounds (w : ℕ → α) (n : ℕ) (ps : List (ℕ × ℕ))
    (X : Fin ps.length → ℕ → α)
    (hper : ∀ i, 0 < (ps.get i).1 ∧
      (∀ t, X i (t+(ps.get i).1) = X i t) ∧
      ∀ q, 0 < q → q < (ps.get i).1 → ∃ t, X i (t+q) ≠ X i t)
    (hd : ∀ i k, i ≠ k → ∀ a b, ∃ t, X i (a+t) ≠ X k (b+t))
    (hend : ∀ i, ∀ a < (ps.get i).1, block (X i) a (ps.get i).2 ∈
      Fac w n (ps.get i).2) :
    (∀ j ∈ Ico 0 (n+1), multiplicity ps j ≤
      1 + (((Fac w n (j+1)).card : ℝ) - (Fac w n j).card)) ∧
    (∀ i ∈ Ico 0 (n+1), ((Fac w n (i+1)).card : ℝ) - (Fac w n i).card < 0 →
      ∀ j ∈ Ico i (n+1), multiplicity ps j = 0) := by
  refine rank_and_disappearance w n ps X ⟨?_, hd, ?_⟩
  · intro i
    exact primitive_of_least _ _ (hper i).1 (hper i).2.1 (hper i).2.2
  · intro i j hj
    exact endpoint_visible w (X i) n _ _ j (hper i).1 (hper i).2.1 (hend i) hj

end RationalPower.Circuits
