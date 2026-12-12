import CubicWords
import CubicMoments
import CubicDiagonal
import CubicPerturb

/-! A floor of an affine function is rigid. A drop of two between equal
length increments instead permits a lexicographically earlier word. -/
namespace BinomialRows.Cubic

def Single {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  ∀ v, Equivalent 3 v w → v = w

theorem single_least {α : Type*} [LinearOrder α] {w : List α} (h : Single w) :
    Least 3 w := by
  intro v hv hl
  rw [h v hv] at hl
  exact lt_irrefl w hl

theorem single_of_linear {r N : ℕ} {P : ℕ → ℕ} {w : Bits} {s t d : ℤ}
    (hw : Ranks w r N P) (hd : 0 < d)
    (hr : ∀ i, i < r → d * (P i : ℤ) ≤ s * (i : ℤ) + t ∧
      s * (i : ℤ) + t < d * ((P i : ℤ) + 1)) : Single w := by
  intro v h
  have hv : Ranks v r N (rank v) :=
    ⟨(h [0] (by decide)).trans hw.1, (h [1] (by decide)).trans hw.2.1, fun _ _ => rfl⟩
  have hm := (moments_iff hw hv).mp (fun p hp => (h p hp).symm)
  exact ranks_ext ⟨hv.1, hv.2.1, fun i hi => (diagonal hd hr hm i hi).symm⟩ hw

theorem reject_of_jump {r N : ℕ} {P : ℕ → ℕ} {w : Bits}
    (hw : Ranks w r N P) (hs : Spaced r N P)
    {i j e : ℕ} (he : 0 < e) (hij : i + e < j) (hj : j + e < r)
    (hgap : P (i + e) + P j = P i + P (j + e) + 2) : ¬ Least 3 w := by
  obtain ⟨Q,hfit,hm,hp,hlt⟩ := perturb hs he hij hj hgap
  obtain ⟨v,hv⟩ := realize hfit
  have hvw := (moments_iff hw hv).mpr hm
  intro h
  exact h v (fun p hp' => (hvw p hp').symm) (ranks_lex hw hv (by omega) hp hlt)

end BinomialRows.Cubic
