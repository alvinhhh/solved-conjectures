import BinaryTileRank
import BinaryTileDiagonal
import BinaryTileMoment
import BinaryTileProject

/-! Triply even evaluation words on an affinely spanning set of
32 points give a linear complement in eight binary dimensions. -/

namespace BinaryTile

variable {V W I : Type} [AddCommGroup V] [Fintype V] [Fintype W] [Zero W]
    [Fintype I] [DecidableEq V]

def Table.weight (P : Table V W) (a : I → V) (s : W) : ℕ :=
  (Finset.univ.filter (fun i => P.eval s (a i) = -1)).card

theorem Table.wal_weight (P : Table V W) (a : I → V) (s : W) :
    P.wal a s = (Fintype.card I : ℤ) - 2*P.weight a s := by
  have e (i : I) : P.eval s (a i) = 1 - 2*(if P.eval s (a i) = -1 then 1 else 0) := by
    rcases P.sign s (a i) with h|h <;> simp [h]
  unfold Table.wal
  calc
    _ = ∑ i, (1 - 2*(if P.eval s (a i) = -1 then (1 : ℤ) else 0)) :=
      Finset.sum_congr rfl (fun i _ => e i)
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_boole]
      rfl

theorem triply_even_tile (P : Table V W) (a : I → V)
    (inj : Function.Injective a) (ambient : Fintype.card V = 256)
    (size : Fintype.card I = 32) (div : ∀ s, 8 ∣ P.weight a s)
    (spans : ∀ s, s ≠ 0 → 0 < P.weight a s ∧ P.weight a s < 32) :
    LinearTile a := by
  apply half_tile P 3 a (m := 16) inj (by omega) (by omega) (by omega)
  intro s hs
  rw [P.wal_weight]
  have u := div s
  have v := spans s hs
  omega


end BinaryTile
