import StreamSample
import Mathlib.Data.Nat.Prime.Infinite

/-! Uniform quantitative automaticity estimates for every order d+2 ≥ 3.
The only size condition is a fixed cutoff depending on d and the alphabet. -/
noncomputable section
namespace BinomialRows.Stream
open Weighted
universe u

def threshold (q d : ℕ) := cutoff (multiplier (q-1) d) (d+1)

def constant (q d γ : ℕ) :=
  2^γ * loss d (q-1) (multiplier (q-1) d) (packFactor (q-1) d) (tailPower (q-1) d)

def Lower (q d γ n S : ℕ) : Prop :=
  n^((2*d+1)*(q-1)) ≤ constant q d γ * S * (n.log2+1)^(upper_degree d*(q-1))

theorem constant_pos (q d γ : ℕ) (hd : 1 ≤ d) : 0 < constant q d γ := by
  unfold constant loss multiplier packFactor shiftFactor gapSize
  positivity

theorem lower_of_weighted {q d γ n S : ℕ}
    (h : n^((2*d+1)*(q-1)) ≤ 2^γ * S *
      loss d (q-1) (multiplier (q-1) d*(n.log2+1)) (packFactor (q-1) d)
        (tailPower (q-1) d)) :
    Lower q d γ n S := by
  unfold Lower
  apply h.trans
  unfold constant loss
  rw [Nat.mul_pow (multiplier _ _),← mul_assoc _ _ ((n.log2+1)^_),
    Nat.mul_pow _ ((n.log2+1)^_), Nat.pow_mul (n.log2+1)]
  exact le_of_eq (by ring)

variable {α : Type u} [LinearOrder α] [Fintype α] {σ : Type*} {n d : ℕ}

theorem samples_exist (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d)
    (hn : threshold (Fintype.card α) d ≤ n) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : Nonempty ι) (ℓ : ℕ)
      (p w : ℕ → ι → List α) (h : ℕ → ι → ℕ),
      Samples p w h (n.log2+1) n d ℓ (packFactor (Fintype.card α-1) d)
        (tailPower (Fintype.card α-1) d) (multiplier (Fintype.card α-1) d*(n.log2+1)) ∧
      ∀ i, UniqueClass (d+2) (p (n.log2+1) i) := by
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  unfold threshold at hn
  rw [← other_size z] at hn
  obtain ⟨ℓ,h⟩ := layout_exists hd hn
  obtain ⟨P,hp,hpr⟩ := Nat.exists_infinite_primes (n^(d+1)+1)
  let _ : Fact P.Prime := ⟨hpr⟩
  obtain ⟨p,w,f,hs,hu⟩ := make_samples h (show n^(d+1) < P from hp)
  exact ⟨Grid z d P,inferInstance,inferInstance,ℓ,p,w,f,hs,hu⟩

theorem rows (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d) (H t : ℕ)
    (hn : threshold (Fintype.card α) d ≤ min t (H-t)) :
    Lower (Fintype.card α) d (profile_degree (Fintype.card α) (d+2))
      (min t (H-t)) (rowCount α (d+2) H t) := by
  obtain ⟨ι,_,_,ℓ,p,w,f,hs,_⟩ := samples_exist hq hd hn
  exact lower_of_weighted (higher_rows hs (min_le_left _ _) (min_le_right _ _))

theorem exact_dfa [Fintype σ] (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d)
    (hn : threshold (Fintype.card α) d ≤ n) (M : DFA α σ)
    (hm : ∀ v : List α, v.length = n → (v ∈ M.accepts ↔ Least (d+2) v)) :
    Lower (Fintype.card α) d (profile_degree (Fintype.card α) (d+2)) n (Fintype.card σ) := by
  obtain ⟨ι,_,_,ℓ,p,w,f,hs,_⟩ := samples_exist hq hd hn
  exact lower_of_weighted (higher_dfa hs M hm)

theorem automaticity [Fintype σ] (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d)
    (hn : threshold (Fintype.card α) d ≤ n) (M : DFA α σ)
    (hm : ∀ v : List α, v.length ≤ n → (v ∈ M.accepts ↔ Least (d+2) v)) :
    Lower (Fintype.card α) d (profile_degree (Fintype.card α) (d+2)) n (Fintype.card σ) :=
  exact_dfa hq hd hn M (fun v hv => hm v hv.le)

theorem exact_nfa [Fintype σ] (hq : 2 ≤ Fintype.card α) (hd : 1 ≤ d)
    (hn : threshold (Fintype.card α) d ≤ n) (M : NFA α σ)
    (hm : ∀ v : List α, v.length = n → (v ∈ M.accepts ↔ Least (d+2) v)) :
    Lower (Fintype.card α) d (profile_degree (Fintype.card α) (d+2)) n (Fintype.card σ) := by
  obtain ⟨ι,_,_,ℓ,p,w,f,hs,_⟩ := samples_exist hq hd hn
  exact lower_of_weighted (higher_nfa hs M hm)

end BinomialRows.Stream

#print axioms BinomialRows.Stream.threshold
#print axioms BinomialRows.Stream.constant
#print axioms BinomialRows.Stream.Lower
#print axioms BinomialRows.Stream.constant_pos
#print axioms BinomialRows.Stream.lower_of_weighted
#print axioms BinomialRows.Stream.samples_exist
#print axioms BinomialRows.Stream.rows
#print axioms BinomialRows.Stream.exact_dfa
#print axioms BinomialRows.Stream.automaticity
#print axioms BinomialRows.Stream.exact_nfa
