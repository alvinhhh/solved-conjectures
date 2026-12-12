import WeightedMachine
import WeightedEstimate
import WeightedRun
import WeightedAccept

/-! Conditional estimates for any indexed samples of least representatives.
The degree d corresponds to order d+2. The initial prefixes precede the r
blocks in w. The heights need only satisfy the stated joint tail bound. -/
namespace BinomialRows.Weighted

variable {ι α σ : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α] [Fintype α]
variable {r n d ℓ K u A : ℕ} {p w : ℕ → ι → List α} {h : ℕ → ι → ℕ}

def Samples {ι α : Type*} [Fintype ι] [LinearOrder α] [Fintype α]
    (p w : ℕ → ι → List α) (h : ℕ → ι → ℕ) (r n d ℓ K u A : ℕ) : Prop :=
  0 < n ∧ n+1 ≤ 2^r ∧ n ≤ A*ℓ ∧
  (∀ b, b < r → ∀ i, p (b+1) i = p b i ++ w b i) ∧
  (∀ i, (p r i).length = n ∧ Least (d+2) (p r i)) ∧
  (∀ b, b ≤ r → ∀ i j, (p b i).length = (p b j).length) ∧
  LocalBound (fun b => freq (w b)) h r n d (Fintype.card α - 1) ℓ K ∧ HighTail r u h

theorem higher_rows (hs : Samples p w h r n d ℓ K u A)
    {H t : ℕ} (hl : n ≤ t) (hr : n ≤ H - t) :
    n ^ ((2*d+1)*(Fintype.card α - 1)) ≤
      2 ^ profile_degree (Fintype.card α) (d+2) * rowCount α (d+2) H t *
        loss d (Fintype.card α - 1) A K u := by
  obtain ⟨hn,hr',hsize,hp,hf,hlen,hm,ht⟩ := hs
  exact estimate _ h _ _ _ A hn hr' hsize hm ht
    (rows_path r _ n H t p w hl hr hp hf hlen)

theorem higher_dfa [Fintype σ] (hs : Samples p w h r n d ℓ K u A)
    (M : DFA α σ) (hM : ∀ v : List α, v.length = n → (v ∈ M.accepts ↔ Least (d+2) v)) :
    n ^ ((2*d+1)*(Fintype.card α - 1)) ≤
      2 ^ profile_degree (Fintype.card α) (d+2) * Fintype.card σ *
        loss d (Fintype.card α - 1) A K u := by
  obtain ⟨hn,hr,hsize,hp,hf,hlen,hm,ht⟩ := hs
  exact estimate _ h _ _ _ A hn hr hsize hm ht
    (machine_path r _ n p w M hM hp hf hlen)

theorem higher_nfa [Fintype σ] (hs : Samples p w h r n d ℓ K u A)
    (M : NFA α σ) (hM : ∀ v : List α, v.length = n → (v ∈ M.accepts ↔ Least (d+2) v)) :
    n ^ ((2*d+1)*(Fintype.card α - 1)) ≤
      2 ^ profile_degree (Fintype.card α) (d+2) * Fintype.card σ *
        loss d (Fintype.card α - 1) A K u := by
  obtain ⟨hn,hr,hsize,hp,hf,hlen,hm,ht⟩ := hs
  obtain ⟨c,hc,hstep,hend⟩ := split_run M r p w hp
    (fun i => (hM _ (hf i).1).mpr (hf i).2)
  exact estimate _ h _ _ _ A hn hr hsize hm ht
    (run_bound r _ n p w M hM hp (fun i => (hf i).1) hlen c hc hstep hend)

end BinomialRows.Weighted
