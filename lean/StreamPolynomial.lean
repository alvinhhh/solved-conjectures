import StreamMinimum

/-! Uniform estimates for every language containing the singleton classes
and with at most polynomially many words of each length. -/
noncomputable section
namespace BinomialRows.Stream
open Cubic
universe u v

variable {α : Type u} [LinearOrder α] [Fintype α]

theorem polynomial {L : List α → Prop} {d A M n₀ : ℕ}
    (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d)
    (hs : ∀ w, UniqueClass (d+2) w → L w)
    (hg : ∀ n, n₀ ≤ n → (sectionWords L n).card ≤ M*(n+1)^A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      (∀ (σ : Type v) (_ : Fintype σ) (P : NFA α σ),
        (∀ w : List α, w.length = n → (w ∈ P.accepts ↔ L w)) →
        growth (Fintype.card α) d n ≤ C * Fintype.card σ) ∧
      (∀ (σ : Type v) (edge : ℕ → σ → α → σ → Prop) (start finish : Set σ)
        (V : ℕ → Finset σ) (S : ℕ),
        (∀ w : List α, w.length = n → (LayerAccepts edge start finish w ↔ L w)) →
        (∀ a ∈ start, ∀ w : List α, w.length ≤ n → ∀ b, Walk edge 0 a w b → b ∈ V w.length) →
        (∀ i, i ≤ n → (V i).card ≤ S) → growth (Fintype.card α) d n ≤ C * S) ∧
      (∀ H t, min t (H-t) = n → growth (Fintype.card α) d n ≤ C * rowNumber L H t) := by
  let q := Fintype.card α
  refine ⟨factor q d (A+1),factor_pos _ _ _ hd,max (threshold q d) (max n₀ (max M 2)),?_⟩
  intro n hn
  obtain ⟨hth,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₀,hm⟩ := max_le_iff.mp hn'
  obtain ⟨hM,hn₂⟩ := max_le_iff.mp hm
  have hL : Thin (d+2) n (A+1) L := by
    apply thin_of_card (fun w _ => hs w)
    refine (hg n hn₀).trans ?_
    rw [Nat.pow_succ,Nat.mul_comm M]
    exact Nat.mul_le_mul_left _ (hM.trans (Nat.le_succ _))
  refine ⟨?_,?_,?_⟩
  · intro σ _ P hp
    exact lower_log hn₂ (thin_nfa hq hd hth hL P hp)
  · intro σ edge start finish V S hp hv hsize
    exact lower_log hn₂ (layers edge start finish hq hd hth hL hp V hsize hv)
  · intro H t ht
    subst n
    exact lower_log hn₂ (thin_rows hq hd H t hth hL)

end BinomialRows.Stream

#print axioms BinomialRows.Stream.polynomial
