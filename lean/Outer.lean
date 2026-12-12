import Counts
open Finset
namespace TernaryWitness

variable {K H : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup H] [Fintype H] [DecidableEq H]

private def fill (F : Finset K) (b : K) (R : Finset H) (k : K) : Finset H :=
  if k ∈ F then univ else if k = b then R else ∅

omit [AddCommGroup K] [AddCommGroup H] [DecidableEq H] in
private theorem fill_sum (F : Finset K) (b : K) (hb : b ∉ F) (R : Finset H)
    (f : Finset H → ℕ) (hf : f ∅ = 0) :
    (∑ k, f (fill F b R k)) = F.card * f univ + f R := by
  calc
    _ = ∑ k, ((if k ∈ F then f univ else 0) + if k = b then f R else 0) := by
      apply sum_congr rfl
      intro k _
      by_cases h : k = b
      · simp [fill, h, hb]
      · by_cases hk : k ∈ F <;> simp [fill, h, hk, hf]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_mem univ F (fun _ => f univ)]
      simp

omit [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H] in
private def horizontal (K : Type*) [AddCommGroup K] (H : Type*) : H ↪ K × H :=
  ⟨fun v => (0,v), fun _ _ h => congrArg Prod.snd h⟩

theorem outer (K : Type*) [AddCommGroup K] [Fintype K] [DecidableEq K]
    (A R : Finset H) {q : ℕ} (hq : q < Fintype.card K) :
    ∃ C B : Finset (K × H), C.card = A.card ∧
      B.card = q * Fintype.card H + R.card ∧
      triples C B = A.card * (q * Fintype.card H) + triples A R := by
  obtain ⟨F, _, hF⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := q)
    (by rw [card_univ]; exact hq.le)
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card
    (s := F) (t := univ) (by rw [card_univ, hF]; exact hq)
  refine ⟨A.map (horizontal K H), slices (fill F b R), card_map _, ?_, ?_⟩
  · rw [card_slices, fill_sum F b hb R Finset.card card_empty, hF, card_univ]
  have hv (v : H) : nB (slices (fill F b R)) (0,v) =
      q * Fintype.card H + nB R v := by
    rw [count_slices]
    simp only [add_zero]
    rw [fill_sum F b hb R (fun X => cross X X v) (by simp), hF]
    rw [cross_univ, card_univ]
    rfl
  rw [triples, sum_map]
  change (∑ v ∈ A, nB (slices (fill F b R)) (0,v)) = _
  simp only [hv, sum_add_distrib, sum_const, smul_eq_mul, triples]

omit [Fintype K] [Fintype H] in
theorem transport (e : H ≃+ K) (A B : Finset H) :
    triples (A.map e.toEquiv.toEmbedding) (B.map e.toEquiv.toEmbedding) = triples A B := by
  rw [triples, triples, sum_map]
  apply sum_congr rfl
  intro v _
  rw [nB, nB, filter_map, card_map]
  congr 1
  ext x
  simp [← map_add]

end TernaryWitness
