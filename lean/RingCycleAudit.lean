import RingCycleModel
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fin.VecNotation

/-! The cycle predicate agrees with the usual descriptions. -/
namespace RingCycle
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

private theorem sub_one_iff {m u v : ℕ} (hm : 2 ≤ m) (hu : u < m) (hv : v < m) :
    (m - v + u) % m = 1 ↔ u = (v + 1) % m := by
  have h1 : (v + 1) % m = if v + 1 = m then 0 else v + 1 := by
    split
    · next h => rw [h, Nat.mod_self]
    · next h => exact Nat.mod_eq_of_lt (by omega)
  have h2 : (m - v + u) % m = if v ≤ u then u - v else m - v + u := by
    split
    · next h =>
      rw [show m - v + u = m + (u - v) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · next h => exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  split <;> split <;> omega

private theorem cycle_adj_iff {m : ℕ} (hm : 2 ≤ m) (u v : Fin m) :
    (cycleGraph m).Adj u v ↔ u.val = (v.val + 1) % m ∨ v.val = (u.val + 1) % m := by
  rw [cycleGraph_adj', Fin.sub_def, Fin.sub_def]
  exact or_congr (sub_one_iff hm u.isLt v.isLt) (sub_one_iff hm v.isLt u.isLt)

/-- The predicate says exactly that the induced subgraph on A contains a copy of the
standard cycle graph. -/
theorem containsCycle_iff_copy (A : Set V) {m : ℕ} (hm : 3 ≤ m) :
    ContainsCycle G A m ↔ (cycleGraph m).IsContained (G.induce A) := by
  constructor
  · rintro ⟨c, hinj, hA, hc⟩
    refine ⟨⟨⟨fun i => ⟨c i, hA i⟩, ?_⟩, ?_⟩⟩
    · intro u v h
      rcases (cycle_adj_iff (by omega) u v).mp h with h | h
      · exact (hc v u h).symm
      · exact hc u v h
    · intro u v h
      exact hinj (congrArg Subtype.val h)
  · rintro ⟨f⟩
    refine ⟨fun i => (f.toHom i).val, ?_, fun i => (f.toHom i).property, ?_⟩
    · intro u v h
      exact f.injective' (Subtype.ext h)
    · intro u v h
      exact f.toHom.map_rel ((cycle_adj_iff (by omega) u v).mpr (Or.inr h))

/-- At length six: six distinct vertices of A, five consecutive edges and the closing edge. -/
theorem containsCycle_six (A : Set V) : ContainsCycle G A 6 ↔
    ∃ a b c d e f : V, [a, b, c, d, e, f].Nodup ∧
      (a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧ e ∈ A ∧ f ∈ A) ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e f ∧ G.Adj f a := by
  constructor
  · rintro ⟨c, hinj, hA, hc⟩
    refine ⟨c 0, c 1, c 2, c 3, c 4, c 5, ?_, ⟨hA 0, hA 1, hA 2, hA 3, hA 4, hA 5⟩,
      hc 0 1 rfl, hc 1 2 rfl, hc 2 3 rfl, hc 3 4 rfl, hc 4 5 rfl, hc 5 0 rfl⟩
    exact (List.nodup_ofFn (f := c)).mpr hinj
  · rintro ⟨a, b, c, d, e, f, hn, ⟨ha, hb, hc, hd, he, hf⟩, h1, h2, h3, h4, h5, h6⟩
    refine ⟨![a, b, c, d, e, f], (List.nodup_ofFn (f := ![a, b, c, d, e, f])).mp hn, ?_, ?_⟩
    · intro i
      match i with
      | 0 => exact ha
      | 1 => exact hb
      | 2 => exact hc
      | 3 => exact hd
      | 4 => exact he
      | 5 => exact hf
    · intro i j hij
      obtain rfl : j = ⟨(i.val + 1) % 6, Nat.mod_lt _ (Nat.succ_pos 5)⟩ := Fin.ext hij
      match i with
      | 0 => exact h1
      | 1 => exact h2
      | 2 => exact h3
      | 3 => exact h4
      | 4 => exact h5
      | 5 => exact h6

end RingCycle

#print axioms RingCycle.containsCycle_iff_copy
#print axioms RingCycle.containsCycle_six
