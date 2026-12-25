import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.End
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FiveWindow

/-- A permutation of `Fin m` has exactly `a, b, c, d, e` points with
displacement `p i - i` equal to `-2, -1, 0, 1, 2` respectively (and no other displacement),
phrased as an identity of displacement sums against every test function. -/
def Hits (m a b c d e : ℕ) : Prop :=
  ∃ p : Equiv.Perm (Fin m), ∀ f : ℤ → ℝ,
    (∑ i, f (((p i).val : ℤ) - (i.val : ℤ))) =
      a * f (-2) + b * f (-1) + c * f 0 + d * f 1 + e * f 2

/-! ### Gluing two blocks side by side -/

/-- In the block sum `p` acts on the first `m` points, `q` on the last `n`. -/
private def blockPerm {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr p q)).trans finSumFinEquiv

private theorem blockPerm_castAdd {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n))
    (i : Fin m) : blockPerm p q (Fin.castAdd n i) = Fin.castAdd n (p i) := by
  simp [blockPerm]

private theorem blockPerm_natAdd {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n))
    (i : Fin n) : blockPerm p q (Fin.natAdd m i) = Fin.natAdd m (q i) := by
  simp [blockPerm]

theorem glue {m a b c d e n a' b' c' d' e' : ℕ}
    (h : Hits m a b c d e) (g : Hits n a' b' c' d' e') :
    Hits (m+n) (a+a') (b+b') (c+c') (d+d') (e+e') := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  refine ⟨blockPerm p q, fun f => ?_⟩
  have hL : ∀ i : Fin m,
      f (((blockPerm p q (Fin.castAdd n i)).val : ℤ) - ((Fin.castAdd n i).val : ℤ))
        = f (((p i).val : ℤ) - (i.val : ℤ)) := by
    intro i
    calc f (((blockPerm p q (Fin.castAdd n i)).val : ℤ) - ((Fin.castAdd n i).val : ℤ))
        = f (((Fin.castAdd n (p i)).val : ℤ) - ((Fin.castAdd n i).val : ℤ)) := by
          rw [blockPerm_castAdd]
      _ = f (((p i).val : ℤ) - (i.val : ℤ)) := rfl
  have hR : ∀ i : Fin n,
      f (((blockPerm p q (Fin.natAdd m i)).val : ℤ) - ((Fin.natAdd m i).val : ℤ))
        = f (((q i).val : ℤ) - (i.val : ℤ)) := by
    intro i
    have key : ((m + (q i).val : ℕ) : ℤ) - ((m + i.val : ℕ) : ℤ)
        = ((q i).val : ℤ) - (i.val : ℤ) := by
      omega
    calc f (((blockPerm p q (Fin.natAdd m i)).val : ℤ) - ((Fin.natAdd m i).val : ℤ))
        = f (((Fin.natAdd m (q i)).val : ℤ) - ((Fin.natAdd m i).val : ℤ)) := by
          rw [blockPerm_natAdd]
      _ = f (((q i).val : ℤ) - (i.val : ℤ)) := congrArg f key
  calc ∑ i : Fin (m + n), f (((blockPerm p q i).val : ℤ) - (i.val : ℤ))
      = (∑ i : Fin m,
            f (((blockPerm p q (Fin.castAdd n i)).val : ℤ) - ((Fin.castAdd n i).val : ℤ)))
          + (∑ i : Fin n,
            f (((blockPerm p q (Fin.natAdd m i)).val : ℤ) - ((Fin.natAdd m i).val : ℤ))) :=
        Fin.sum_univ_add _
    _ = (∑ i : Fin m, f (((p i).val : ℤ) - (i.val : ℤ)))
          + (∑ i : Fin n, f (((q i).val : ℤ) - (i.val : ℤ))) :=
        congrArg₂ (fun x y : ℝ => x + y)
          (Finset.sum_congr rfl (fun i _ => hL i))
          (Finset.sum_congr rfl (fun i _ => hR i))
    _ = ((a : ℝ) * f (-2) + (b : ℝ) * f (-1) + (c : ℝ) * f 0 + (d : ℝ) * f 1 + (e : ℝ) * f 2)
          + ((a' : ℝ) * f (-2) + (b' : ℝ) * f (-1) + (c' : ℝ) * f 0 + (d' : ℝ) * f 1
              + (e' : ℝ) * f 2) := by
        rw [hp f, hq f]
    _ = ((a + a' : ℕ) : ℝ) * f (-2) + ((b + b' : ℕ) : ℝ) * f (-1) + ((c + c' : ℕ) : ℝ) * f 0
          + ((d + d' : ℕ) : ℝ) * f 1 + ((e + e' : ℕ) : ℝ) * f 2 := by
        push_cast
        ring

/-! ### Explicit witnesses

Each witness is a product of transpositions. The comment lists its values `p 0, p 1, …`. -/

/-- `[0]` -/
private def fixedPerm : Equiv.Perm (Fin 1) := Equiv.refl (Fin 1)

/-- `[1, 0]` -/
private def adjacentPerm : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- `[1, 2, 0]` -/
private def triLPerm : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- `[2, 0, 1]` -/
private def triRPerm : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

/-- `[2, 3, 0, 1]` -/
private def doublePerm : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

/-- `[2, 1, 0]` -/
private def withFixedPerm : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- `[2, 0, 3, 1]` -/
private def withAdjacentPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1

/-- `[1, 3, 0, 4, 2]` -/
private def withTriLPerm : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 4 * Equiv.swap 4 2

/-- `[2, 0, 4, 1, 3]` -/
private def withTriRPerm : Equiv.Perm (Fin 5) :=
  Equiv.swap 4 2 * Equiv.swap 3 4 * Equiv.swap 1 3 * Equiv.swap 0 1

theorem empty : Hits 0 0 0 0 0 0 := by
  refine ⟨Equiv.refl (Fin 0), fun f => ?_⟩
  simp

theorem fixed : Hits 1 0 0 1 0 0 := by
  refine ⟨fixedPerm, fun f => ?_⟩
  have h0 : ((fixedPerm 0).val : ℤ) - ((0 : Fin 1).val : ℤ) = 0 := by decide
  rw [Fin.sum_univ_one, h0]
  push_cast
  ring

theorem adjacent : Hits 2 0 1 0 1 0 := by
  refine ⟨adjacentPerm, fun f => ?_⟩
  have h0 : ((adjacentPerm 0).val : ℤ) - ((0 : Fin 2).val : ℤ) = 1 := by decide
  have h1 : ((adjacentPerm 1).val : ℤ) - ((1 : Fin 2).val : ℤ) = -1 := by decide
  rw [Fin.sum_univ_two, h0, h1]
  push_cast
  ring

theorem triL : Hits 3 1 0 0 2 0 := by
  refine ⟨triLPerm, fun f => ?_⟩
  have h0 : ((triLPerm 0).val : ℤ) - ((0 : Fin 3).val : ℤ) = 1 := by decide
  have h1 : ((triLPerm 1).val : ℤ) - ((1 : Fin 3).val : ℤ) = 1 := by decide
  have h2 : ((triLPerm 2).val : ℤ) - ((2 : Fin 3).val : ℤ) = -2 := by decide
  rw [Fin.sum_univ_three, h0, h1, h2]
  push_cast
  ring

theorem triR : Hits 3 0 2 0 0 1 := by
  refine ⟨triRPerm, fun f => ?_⟩
  have h0 : ((triRPerm 0).val : ℤ) - ((0 : Fin 3).val : ℤ) = 2 := by decide
  have h1 : ((triRPerm 1).val : ℤ) - ((1 : Fin 3).val : ℤ) = -1 := by decide
  have h2 : ((triRPerm 2).val : ℤ) - ((2 : Fin 3).val : ℤ) = -1 := by decide
  rw [Fin.sum_univ_three, h0, h1, h2]
  push_cast
  ring

theorem double : Hits 4 2 0 0 0 2 := by
  refine ⟨doublePerm, fun f => ?_⟩
  have h0 : ((doublePerm 0).val : ℤ) - ((0 : Fin 4).val : ℤ) = 2 := by decide
  have h1 : ((doublePerm 1).val : ℤ) - ((1 : Fin 4).val : ℤ) = 2 := by decide
  have h2 : ((doublePerm 2).val : ℤ) - ((2 : Fin 4).val : ℤ) = -2 := by decide
  have h3 : ((doublePerm 3).val : ℤ) - ((3 : Fin 4).val : ℤ) = -2 := by decide
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  push_cast
  ring

theorem withFixed : Hits 3 1 0 1 0 1 := by
  refine ⟨withFixedPerm, fun f => ?_⟩
  have h0 : ((withFixedPerm 0).val : ℤ) - ((0 : Fin 3).val : ℤ) = 2 := by decide
  have h1 : ((withFixedPerm 1).val : ℤ) - ((1 : Fin 3).val : ℤ) = 0 := by decide
  have h2 : ((withFixedPerm 2).val : ℤ) - ((2 : Fin 3).val : ℤ) = -2 := by decide
  rw [Fin.sum_univ_three, h0, h1, h2]
  push_cast
  ring

theorem withAdjacent : Hits 4 1 1 0 1 1 := by
  refine ⟨withAdjacentPerm, fun f => ?_⟩
  have h0 : ((withAdjacentPerm 0).val : ℤ) - ((0 : Fin 4).val : ℤ) = 2 := by
    decide
  have h1 : ((withAdjacentPerm 1).val : ℤ) - ((1 : Fin 4).val : ℤ) = -1 := by
    decide
  have h2 : ((withAdjacentPerm 2).val : ℤ) - ((2 : Fin 4).val : ℤ) = 1 := by
    decide
  have h3 : ((withAdjacentPerm 3).val : ℤ) - ((3 : Fin 4).val : ℤ) = -2 := by
    decide
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  push_cast
  ring

theorem withTriL : Hits 5 2 0 0 2 1 := by
  refine ⟨withTriLPerm, fun f => ?_⟩
  have h0 : ((withTriLPerm 0).val : ℤ) - ((0 : Fin 5).val : ℤ) = 1 := by decide
  have h1 : ((withTriLPerm 1).val : ℤ) - ((1 : Fin 5).val : ℤ) = 2 := by decide
  have h2 : ((withTriLPerm 2).val : ℤ) - ((2 : Fin 5).val : ℤ) = -2 := by decide
  have h3 : ((withTriLPerm 3).val : ℤ) - ((3 : Fin 5).val : ℤ) = 1 := by decide
  have h4 : ((withTriLPerm 4).val : ℤ) - ((4 : Fin 5).val : ℤ) = -2 := by decide
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  push_cast
  ring

theorem withTriR : Hits 5 1 2 0 0 2 := by
  refine ⟨withTriRPerm, fun f => ?_⟩
  have h0 : ((withTriRPerm 0).val : ℤ) - ((0 : Fin 5).val : ℤ) = 2 := by decide
  have h1 : ((withTriRPerm 1).val : ℤ) - ((1 : Fin 5).val : ℤ) = -1 := by decide
  have h2 : ((withTriRPerm 2).val : ℤ) - ((2 : Fin 5).val : ℤ) = 2 := by decide
  have h3 : ((withTriRPerm 3).val : ℤ) - ((3 : Fin 5).val : ℤ) = -2 := by decide
  have h4 : ((withTriRPerm 4).val : ℤ) - ((4 : Fin 5).val : ℤ) = -1 := by decide
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  push_cast
  ring


end FiveWindow

#print axioms FiveWindow.Hits
#print axioms FiveWindow.glue
#print axioms FiveWindow.empty
#print axioms FiveWindow.fixed
#print axioms FiveWindow.adjacent
#print axioms FiveWindow.triL
#print axioms FiveWindow.triR
#print axioms FiveWindow.double
#print axioms FiveWindow.withFixed
#print axioms FiveWindow.withAdjacent
#print axioms FiveWindow.withTriL
#print axioms FiveWindow.withTriR
