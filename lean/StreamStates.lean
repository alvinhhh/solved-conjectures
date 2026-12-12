import StreamPaths

/-! Width bounds need only control the reachable states separately at
each input length. The ambient state set may be infinite. -/
noncomputable section
namespace BinomialRows.Stream
open Finset Weighted
open scoped Classical

private theorem extend {α σ : Type*} (M : NFA α σ) {S : Set σ} {q : σ}
    {v z : List α} (hw : q ∈ M.evalFrom S v) (h : z ∈ M.acceptsFrom {q}) :
    v ++ z ∈ M.acceptsFrom S := by
  obtain ⟨t,ht,hz⟩ := M.mem_acceptsFrom.mp h
  rw [M.append_mem_acceptsFrom]
  exact M.mem_acceptsFrom.mpr ⟨t,ht,M.mem_evalFrom_iff_exists.mpr ⟨q,hw,hz⟩⟩

variable {α σ : Type*} [LinearOrder α] [Fintype α] {L : List α → Prop}
variable {n d γ S : ℕ}

theorem reachable (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d)
    (hn : threshold (Fintype.card α) d ≤ n) (hL : Thin (d+2) n γ L)
    (M : NFA α σ) (hm : ∀ v : List α, v.length = n → (v ∈ M.accepts ↔ L v))
    (V : ℕ → Finset σ) (hV : ∀ b, b ≤ n → (V b).card ≤ S)
    (hr : ∀ v : List α, v.length ≤ n → ∀ q ∈ M.eval v, q ∈ V v.length) :
    Lower (Fintype.card α) d γ n S := by
  obtain ⟨ι,_,_,ℓ,p,w,f,hs,hu⟩ := samples_exist hq hd hn
  have hp := hs.2.2.2.1
  have hf := hs.2.2.2.2.1
  have hlen := hs.2.2.2.2.2.1
  obtain ⟨c,hc,hstep,hend⟩ := split_run M _ p w hp
    (fun i => (hm _ (hf i).1).mpr (hL.1 _ (hf i).1 (hu i)))
  refine lower_of_weighted (continuation hs hL.2 c
    (fun _ a z => z ∈ M.acceptsFrom {a}) ?_ ?_ ?_ ?_)
  · intro b hb
    obtain ⟨j⟩ : Nonempty ι := inferInstance
    have short := prefix_len hp (fun i => (hf i).1) b hb.le
    refine ⟨V (p b j).length,hV _ (short j),fun i => ?_⟩
    rw [hlen b hb.le j i]
    exact hr (p b i) (short i) _ (hc b hb.le i)
  · intro b hb i z hz h
    exact (hm _ (by rw [List.length_append,hz])).mp (extend M (hc b hb i) h)
  · exact fun b hb i _ _ h => extend M (hstep b hb i) h
  · exact fun i => M.nil_mem_acceptsFrom.mpr ⟨c _ i, Set.mem_singleton _, hend i⟩

theorem thin_nfa [Fintype σ] (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d)
    (hn : threshold (Fintype.card α) d ≤ n) (hL : Thin (d+2) n γ L)
    (M : NFA α σ) (hm : ∀ v : List α, v.length = n → (v ∈ M.accepts ↔ L v)) :
    Lower (Fintype.card α) d γ n (Fintype.card σ) :=
  reachable hq hd hn hL M hm (fun _ => univ)
    (fun _ _ => card_univ.le) (fun _ _ q _ => mem_univ q)

end BinomialRows.Stream

#print axioms BinomialRows.Stream.reachable
#print axioms BinomialRows.Stream.thin_nfa
