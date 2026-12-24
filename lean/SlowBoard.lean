import SlowClaw
import Mathlib.Combinatorics.SimpleGraph.Prod

/-! Rook boards as vertex subsets of a Cartesian product of two cliques. -/
namespace Slow
open Finset SimpleGraph

theorem budget_of_le {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (h : G ≤ H) (S : Finset V) (b : ℕ) (hb : Budget H S b) : Budget G S b := by
  induction hn : S.card using Nat.strong_induction_on generalizing S b with
  | _ n ih =>
    subst hn
    rw [Budget] at hb ⊢
    intro M hM hn
    obtain ⟨I, c, hI, hp, hf, hc, hnext⟩ := hb M hM hn
    exact ⟨I, c, hI, hp, fun x hx y hy he => hf x hx y hy (h he), hc,
      fun hs => ih _ hs _ _ (hnext hs) rfl⟩

theorem cost_mono {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
    (h : G ≤ H) (S : Finset V) : cost G S ≤ cost H S :=
  Nat.sInf_le (show Budget G S (cost H S) from budget_of_le h S _ (attained H S))

/-- The rectangular board on all row and column labels. -/
def board (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  (⊤ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph (Fin n))

theorem board_adj {m n : ℕ} {x y : Fin m × Fin n} :
    (board m n).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2) := by
  constructor
  · intro h
    refine ⟨h.ne, ?_⟩
    rcases boxProd_adj.mp h with ⟨_,he⟩ | ⟨_,he⟩
    · exact Or.inr he
    · exact Or.inl he
  · rintro ⟨hn, he | he⟩
    · exact boxProd_adj.mpr (Or.inr ⟨fun h => hn (Prod.ext he h), he⟩)
    · exact boxProd_adj.mpr (Or.inl ⟨fun h => hn (Prod.ext h he), he⟩)

theorem board_free (m n : ℕ) : ClawFree (board m n) := by
  intro z A hA hz
  let R := A.filter (fun a => z.1 = a.1)
  let C := A.filter (fun a => z.2 = a.2)
  have hr : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xa,xr⟩ := mem_filter.mp hx
    obtain ⟨ya,yr⟩ := mem_filter.mp hy
    exact Classical.byContradiction fun h => hA x xa y ya
      (board_adj.mpr ⟨h, Or.inl (xr.symm.trans yr)⟩)
  have hc : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xa,xc⟩ := mem_filter.mp hx
    obtain ⟨ya,yc⟩ := mem_filter.mp hy
    exact Classical.byContradiction fun h => hA x xa y ya
      (board_adj.mpr ⟨h, Or.inr (xc.symm.trans yc)⟩)
  have hsub : A ⊆ R ∪ C := by
    intro x hx
    rcases (board_adj.mp (hz x hx)).2 with he | he
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx, he⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx, he⟩))
  exact (card_le_card hsub).trans ((card_union_le R C).trans (Nat.add_le_add hr hc))

/-- A row of length zero contributes no squares. -/
def squares {m : ℕ} (n : ℕ) (width : Fin m → ℕ) : Finset (Fin m × Fin n) :=
  univ.filter fun x => x.2.val < width x.1

end Slow

#print axioms Slow.budget_of_le
#print axioms Slow.cost_mono
#print axioms Slow.board
#print axioms Slow.board_adj
#print axioms Slow.board_free
#print axioms Slow.squares
