import BinaryTileCharacter
import Mathlib.Tactic.Ring

/-! Pointwise divisibility of autocorrelations. The subtraction of one
linear Fourier identity turns the two signs of a nonzero coefficient
into a multiple of the square of the cardinality. -/

namespace BinaryTile

variable {V W I : Type} [AddCommGroup V] [Fintype V] [Fintype W] [Zero W]
    [Fintype I] [DecidableEq V] {P : Table V W} {a : I → V} {m : ℤ}

def Table.Half (P : Table V W) (a : I → V) (m : ℤ) : Prop :=
  ∀ s, s ≠ 0 → P.wal a s = 0 ∨ P.wal a s = m ∨ P.wal a s = -m

omit [AddCommGroup V] [Fintype V] in
theorem hits_point (ha : Function.Injective a) (i : I) : hits a (a i) = 1 := by
  classical
  simp [hits,ha.eq_iff]

omit [Fintype V] in
theorem pairs_origin (ha : Function.Injective a) : pairs a 0 = (Fintype.card I : ℤ) := by
  simp [pairs,hits_point ha]

theorem sign_difference (h : P.Half a m) (s : W) (v : V) :
    2*m*(2*m) ∣ (P.eval s 0 * P.wal a s * P.wal a s -
                  P.eval s v * P.wal a s * P.wal a s) -
          m * (P.eval s 0 * P.wal a s - P.eval s v * P.wal a s) := by
  rw [P.origin]
  rcases P.sign s v with e|e
  · simp [e]
  have nz : s ≠ 0 := by
    rintro rfl
    rw [P.unit] at e
    contradiction
  rw [e]
  rcases h s nz with u|u|u
  · rw [u]
    exact ⟨0,by ring⟩
  · rw [u]
    exact ⟨0,by ring⟩
  · rw [u]
    exact ⟨1,by ring⟩

theorem difference_dvd (h : P.Half a m) (v : V) :
    2*m*(2*m) ∣ ((Fintype.card V : ℤ) * pairs a 0 -
             (Fintype.card V : ℤ) * pairs a v) -
      m * ((Fintype.card V : ℤ) * hits a 0 - (Fintype.card V : ℤ) * hits a v) := by
  rw [← P.correlation,← P.correlation,← P.inversion,← P.inversion,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum (fun s _ => sign_difference h s v)

theorem correlation_dvd (h : P.Half a m) (ha : Function.Injective a)
    (size : (Fintype.card I : ℤ) = 2*m) {r : ℤ}
    (ratio : (Fintype.card V : ℤ) = (Fintype.card I : ℤ) * (2*r)) (v : V) :
    (Fintype.card I : ℤ) * Fintype.card I ∣ (Fintype.card V : ℤ) * pairs a v := by
  obtain ⟨q,eq⟩ := difference_dvd h v
  rw [pairs_origin ha,ratio,size] at eq
  rw [ratio,size]
  refine ⟨2*r - r * (hits a 0 - hits a v) - q,?_⟩
  calc
    _ = 2*m*(2*m) * (2*r - r * (hits a 0 - hits a v)) -
        ((2*m*(2*r) * (2*m) - 2*m*(2*r) * pairs a v) -
         m*(2*m*(2*r) * hits a 0 - 2*m*(2*r) * hits a v)) := by ring
    _ = _ := by rw [eq]; ring


end BinaryTile
