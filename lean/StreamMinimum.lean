import StreamLog
import StreamRows
import StreamLayers

/-! Automata correct through a finite horizon. Only accepted words of
length at most H enter the definition of the minimum. -/
noncomputable section
namespace BinomialRows.Stream
open Weighted
open scoped Classical

universe u
variable {α : Type u} [LinearOrder α] {k H t : ℕ}

def sizes (α : Type u) [LinearOrder α] (k H : ℕ) : Set ℕ :=
  {s | ∃ (σ : Type u) (_ : Fintype σ) (M : DFA α σ), Fintype.card σ = s ∧
    ∀ w : List α, w.length ≤ H → (w ∈ M.accepts ↔ Least k w)}

def minimum (α : Type u) [LinearOrder α] (k H : ℕ) := sInf (sizes α k H)

theorem rows_le_states {σ : Type*} [Fintype σ] (ht : t ≤ H) (M : DFA α σ)
    (hm : ∀ w : List α, w.length ≤ H → (w ∈ M.accepts ↔ Least k w)) :
    rowCount α k H t ≤ Fintype.card σ := by
  let f (s : σ) := {z : List α | z.length ≤ H-t ∧ M.evalFrom s z ∈ M.accept}
  have h : residual k H t '' {v : List α | v.length ≤ t} ⊆ f '' Set.univ := by
    rintro _ ⟨v,hv,rfl⟩
    change v.length ≤ t at hv
    refine ⟨M.eval v,Set.mem_univ _,?_⟩
    ext z
    change (_ ∧ M.evalFrom (M.eval v) z ∈ M.accept) ↔ (_ ∧ Least k (v ++ z))
    refine and_congr_right fun hz => ?_
    rw [← hm _ (by rw [List.length_append]; omega),DFA.mem_accepts]
    unfold DFA.eval
    rw [DFA.evalFrom_of_append]
  refine (Set.ncard_le_ncard h (Set.finite_univ.image _)).trans ?_
  simpa only [Set.ncard_univ,Nat.card_eq_fintype_card] using
    (Set.ncard_image_le (f:=f) Set.finite_univ)

variable [Fintype α] [Nonempty α]

theorem attained (hk : 1 ≤ k) (H : ℕ) : minimum α k H ∈ sizes α k H := by
  obtain ⟨σ,inst,M,hm,_⟩ := state_upper α hk H
  exact Nat.sInf_mem (show (sizes α k H).Nonempty from
    ⟨Fintype.card σ,σ,inst,M,rfl,hm⟩)

theorem minimum_upper (hk : 1 ≤ k) (H : ℕ) :
    minimum α k H ≤ 1 + capacity (Fintype.card α) k H := by
  obtain ⟨σ,inst,M,hm,hb⟩ := state_upper α hk H
  exact le_trans (Nat.sInf_le (s:=sizes α k H) ⟨σ,inst,M,rfl,hm⟩) hb

theorem row_minimum (hk : 1 ≤ k) (ht : t ≤ H) : rowCount α k H t ≤ minimum α k H := by
  obtain ⟨σ,_,M,hc,hm⟩ := attained (α:=α) hk H
  exact (rows_le_states ht M hm).trans hc.le

/-- Uniform with the same two constants for the state and row bounds.
The polynomial upper bounds also apply below the cutoff. -/
theorem higher_orders {d : ℕ} (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      (∀ H, minimum α (d+2) H ≤ 1 + capacity (Fintype.card α) (d+2) H) ∧
      (∀ H t, t ≤ H → rowCount α (d+2) H t ≤ minimum α (d+2) H ∧
        rowCount α (d+2) H t ≤ 1 + capacity (Fintype.card α) (d+2) t) ∧
      (∀ H, N ≤ H → growth (Fintype.card α) d H ≤ C * minimum α (d+2) H) ∧
      (∀ H t, N ≤ min t (H-t) → growth (Fintype.card α) d (min t (H-t)) ≤
          C * rowCount α (d+2) H t) := by
  let q := Fintype.card α
  let γ := profile_degree q (d+2)
  have hk : 1 ≤ d+2 := by omega
  refine ⟨factor q d γ,factor_pos _ _ _ hd,max 2 (threshold q d),minimum_upper hk,
    fun H t ht => ⟨row_minimum hk ht,row_upper α hk H t⟩,?_,?_⟩
  · intro H hH
    obtain ⟨σ,_,M,hc,hm⟩ := attained (α:=α) hk H
    rw [← hc]
    exact lower_log ((le_max_left _ _).trans hH)
      (automaticity hq hd ((le_max_right _ _).trans hH) M hm)
  · intro H t ht
    exact lower_log ((le_max_left _ _).trans ht)
      (rows hq hd H t ((le_max_right _ _).trans ht))

end BinomialRows.Stream

#print axioms BinomialRows.Stream.sizes
#print axioms BinomialRows.Stream.minimum
#print axioms BinomialRows.Stream.rows_le_states
#print axioms BinomialRows.Stream.attained
#print axioms BinomialRows.Stream.minimum_upper
#print axioms BinomialRows.Stream.row_minimum
#print axioms BinomialRows.Stream.higher_orders
