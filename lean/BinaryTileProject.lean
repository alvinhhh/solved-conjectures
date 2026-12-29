import BinaryTileAverage
import BinaryTileLift

/-! A set whose nonprincipal Walsh coefficients are zero or signed
half-cardinalities has a linear tiling complement. The proof iterates
doubling by disjoint translations inside the original space. -/

namespace BinaryTile

variable {V W I : Type} [AddCommGroup V] [Fintype V] [Fintype W] [Zero W]
    [Fintype I] [DecidableEq V] {P : Table V W} {a : I → V} {m : ℤ} {v : V}

omit [Fintype V] in
theorem disjoint_layer (ha : Function.Injective a) (missing : pairs a v = 0) :
    Function.Injective (layer a v) := by
  have sep (i j : I) : a i ≠ a j + v := by
    intro h
    have bound : hits a (v+a j) ≤ pairs a v :=
      Finset.single_le_sum (f := fun u => hits a (v + a u))
        (fun _ _ => hits_nonneg _ _) (Finset.mem_univ j)
    rw [add_comm v,← h,hits_point ha,missing] at bound
    contradiction
  intro x y
  cases x <;> cases y
  · intro e
    exact congrArg Sum.inl (ha e)
  · intro e
    exact (sep _ _ e).elim
  · intro e
    exact (sep _ _ e.symm).elim
  · intro e
    exact congrArg Sum.inr (ha (add_right_cancel e))

theorem Table.wal_layer (P : Table V W) (a : I → V) (v : V) (s : W) :
    P.wal (layer a v) s = P.wal a s + P.wal a s * P.eval s v := by
  rw [Table.wal,Fintype.sum_sum_type]
  simp only [layer,Sum.elim_inl,Sum.elim_inr,P.mult,← Finset.sum_mul,Table.wal]

theorem Table.Half.layered (h : P.Half a m) (v : V) : P.Half (layer a v) (m+m) := by
  intro s hs
  rw [P.wal_layer]
  rcases P.sign s v with e|e
  · rw [e,mul_one]
    rcases h s hs with hc|hc|hc <;> omega
  · left
    rw [e,mul_neg_one,add_neg_cancel]

theorem half_tile (P : Table V W) (j : ℕ) {I : Type} [Fintype I]
    (a : I → V) {m : ℤ} (ha : Function.Injective a)
    (pos : 0 < Fintype.card I) (size : (Fintype.card I : ℤ) = 2*m)
    (ratio : Fintype.card V = Fintype.card I * 2^j)
    (h : P.Half a m) : LinearTile a := by
  induction j generalizing I m with
  | zero =>
    rw [pow_zero,mul_one] at ratio
    exact full_tile (P := P) ha ratio.symm
  | succ j ih =>
    rw [pow_succ] at ratio
    have grow : Fintype.card I ≤ Fintype.card I * 2^j :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have small : Fintype.card I < Fintype.card V := by
      rw [← Nat.mul_assoc] at ratio
      omega
    have times : (Fintype.card V : ℤ) = (Fintype.card I : ℤ) * (2 * (2^j : ℤ)) := by
      rw [ratio,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (2^j : ℤ)]
    obtain ⟨v,missing⟩ := missing_shift h ha size times small pos
    apply lift_layer (P.double v)
    apply ih (layer a v) (m := m+m) (disjoint_layer ha missing) _ _ _ (h.layered v)
    · rw [Fintype.card_sum]
      omega
    · rw [Fintype.card_sum]
      omega
    · rw [ratio,Fintype.card_sum]
      ring


end BinaryTile
