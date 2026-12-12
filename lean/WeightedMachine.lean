import WeightedRows

namespace BinomialRows.Weighted

open Finset

/-- A deterministic machine need only agree with the target at the terminal
length. Its reached states determine exactly the completions used by the bound. -/
theorem machine_path {ι α σ : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α]
    [Fintype α] [Fintype σ] (r k n : ℕ) (p w : ℕ → ι → List α) (M : DFA α σ)
    (hM : ∀ v : List α, v.length = n → (v ∈ M.accepts ↔ Least k v))
    (hp : ∀ b, b < r → ∀ i, p (b+1) i = p b i ++ w b i)
    (hf : ∀ i, (p r i).length = n ∧ Least k (p r i))
    (hlen : ∀ b, b ≤ r → ∀ i j, (p b i).length = (p b j).length) :
    Fintype.card ι ^ (Fintype.card ι * r) ≤
      Fintype.card σ ^ (Fintype.card ι * r) *
        capacity (Fintype.card α) k n ^ Fintype.card ι *
          (∏ b ∈ range r, ∏ i, freq (w b) i) := by
  classical
  refine colored_path r k n (Fintype.card σ) p w M.eval hp hf hlen ?_ ?_
  · exact fun _ _ _ => card_le_univ _
  · intro a a' hlen' heq z hz
    have hz' : (a' ++ z).length = n := by
      rw [List.length_append, ← hlen', ← List.length_append]
      exact hz
    rw [← hM _ hz, ← hM _ hz', DFA.mem_accepts, DFA.mem_accepts]
    unfold DFA.eval at heq ⊢
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, heq]

end BinomialRows.Weighted
