import InverseTransfer
import InverseCandidates
import InverseAllocation

/-! All maximizing diameters for the inverse connective eccentricity index. -/

section
/-! Exact classification of all maximizing diameters. -/
namespace InverseIndex
open TreeIndex Finset

variable {V : Type*} [Fintype V] {N c K : ℕ}

/-- The canonical score is attained at every feasible leaf count. -/
theorem attainable (hcard : Fintype.card V = N+1) (hc : 2 ≤ c) (h : feasible N c K) :
    ∃ G : SimpleGraph V, TreeAt G (c+2) ∧ diameter G = N-K ∧ index G = score N c K := by
  classical
  obtain ⟨hsize, hcap⟩ := feasible_diameter hc h
  have hD : 2 ≤ N-K := by omega
  have hcard' : Fintype.card V = N-K+K+1 := by omega
  have had := fill_admissible hc hD h.1 hcap
  obtain ⟨P, s, hf, hs, hcat, hd, hk⟩ := build_cat hcard' hD hc had
  obtain ⟨G, hG, hdata⟩ := realize_profile hf
  refine ⟨G, hG, hdata.1.trans hd, ?_⟩
  have ht := (cat_data hc hf hs hcat hdata).2.2.2
  rw [hd, show Fintype.card V - (N-K+1) = K by omega] at ht
  have he : extra (N-K) (fun j => P.c (s (posAt (N-K) j))) = extra (N-K) (fill c K) := by
    unfold extra
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun z => gain z * weight (N-K) j) (hk j hj)
  rw [ht, he, fill_score hc hD h.1 hcap, Nat.sub_add_cancel (by omega : K ≤ N)]

private theorem admissible_limits {D : ℕ} {k : ℕ → ℕ} (hk : Admissible D c K k) :
    c ≤ K ∧ K ≤ c*(D-1) := by
  obtain ⟨hu, hs, j, hj, he⟩ := hk
  rw [← hs]
  constructor
  · exact he.symm.trans_le (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hj)
  · have := sum_le_sum hu
    simpa only [sum_const, card_range, smul_eq_mul, Nat.mul_comm (D-1)] using this

/-- Only global winners need the upper bound at their own diameter. -/
theorem winner_bound (hcard : Fintype.card V = N+1) (hc : 2 ≤ c) (hn : c+2 ≤ N)
    {G : SimpleGraph V} (hw : Winner G (c+2)) :
    ∃ K, feasible N c K ∧ diameter G = N-K ∧ index G ≤ score N c K := by
  classical
  obtain ⟨P, hf, hd⟩ := extract_profile hw.1 (by omega)
  obtain ⟨s, hs⟩ := hf.1
  obtain ⟨hD, hcard', hk, hi⟩ := cat_data hc hf hs (winner_cat hw hf hd) hd
  let K := Fintype.card V - (P.D+1)
  have hN : P.D + K = N := by unfold K; omega
  obtain ⟨hmin, hmax⟩ := admissible_limits hk
  have hfeas := feasible_of_leaves hD hmin hmax
  rw [hN] at hfeas
  refine ⟨K, hfeas, hd.1.trans (by omega), ?_⟩
  have he := fill_score hc hD hmin hmax
  rw [hN] at he
  rw [hi, ← he]
  exact add_le_add_right (extra_le_fill hc hk) _

theorem winner_exists (hcard : Fintype.card V = N+1) (hc : 2 ≤ c) (hn : c+2 ≤ N) :
    ∃ G : SimpleGraph V, Winner G (c+2) := by
  classical
  obtain ⟨K, hK⟩ := best_exists hc hn
  obtain ⟨H, hH, _, _⟩ := attainable hcard hc hK.1
  let trees := univ.filter (fun G : SimpleGraph V => TreeAt G (c+2))
  have hm (G : SimpleGraph V) : G ∈ trees ↔ TreeAt G (c+2) := by simp [trees]
  obtain ⟨G, hG, hmax⟩ := trees.exists_max_image index ⟨H, (hm H).mpr hH⟩
  exact ⟨G, (hm G).mp hG, fun I hI => hmax I ((hm I).mpr hI)⟩

/-- The optimal value at any selected candidate is the true tree optimum. -/
theorem best_attained (hcard : Fintype.card V = N+1) (hc : 2 ≤ c) (hn : c+2 ≤ N)
    (hK : best N c K) :
    ∃ G : SimpleGraph V, Winner G (c+2) ∧ diameter G = N-K ∧ index G = score N c K := by
  obtain ⟨G, hG, hd, hi⟩ := attainable hcard hc hK.1
  obtain ⟨H, hH⟩ := winner_exists hcard hc hn
  obtain ⟨J, hJ, _, hbound⟩ := winner_bound hcard hc hn hH
  refine ⟨G, ⟨hG, ?_⟩, hd, hi⟩
  intro I hI
  rw [hi]
  exact (hH.2 I hI).trans (hbound.trans (hK.2 J hJ))

theorem winner_best (hcard : Fintype.card V = N+1) (hc : 2 ≤ c) (hn : c+2 ≤ N)
    {G : SimpleGraph V} (hw : Winner G (c+2)) :
    ∃ K, best N c K ∧ diameter G = N-K ∧ index G = score N c K := by
  obtain ⟨K, hf, hd, hb⟩ := winner_bound hcard hc hn hw
  have he (J : ℕ) (hJ : feasible N c J) : score N c J ≤ index G := by
    obtain ⟨H, hH, _, hi⟩ := attainable hcard hc hJ
    exact hi.symm.trans_le (hw.2 H hH)
  exact ⟨K, ⟨hf, fun J hJ => (he J hJ).trans hb⟩, hd, le_antisymm hb (he K hf)⟩

/-- All maximizing diameters on any given finite vertex set, with ties. -/
theorem maximizing_diameters (V : Type*) [Fintype V] {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (hn : Δ < Fintype.card V) (D : ℕ) :
    D ∈ diameters (Fintype.card V) Δ ↔
      ∃ G : SimpleGraph V, Winner G Δ ∧ diameter G = D := by
  let N := Fintype.card V - 1
  let c := Δ - 2
  have hcard : Fintype.card V = N+1 := by unfold N; omega
  have hc : 2 ≤ c := by unfold c; omega
  have hn' : c+2 ≤ N := by unfold c N; omega
  have he : c+2 = Δ := by unfold c; omega
  change D ∈ (selected N c).image (fun K => N-K) ↔ _
  rw [mem_image, ← he]
  constructor
  · rintro ⟨K, hk, rfl⟩
    obtain ⟨G, hw, hd, _⟩ := best_attained hcard hc hn' ((selected_iff hc hn').mp hk)
    exact ⟨G, hw, hd⟩
  · rintro ⟨G, hw, rfl⟩
    obtain ⟨K, hk, hd, _⟩ := winner_best hcard hc hn' hw
    exact ⟨K, (selected_iff hc hn').mpr hk, hd.symm⟩

theorem classification {n Δ : ℕ} (hΔ : 4 ≤ Δ) (hn : Δ < n) :
    (diameters n Δ).Nonempty ∧ (diameters n Δ).card ≤ 10 ∧
      ∀ D, D ∈ diameters n Δ ↔ ∃ G : SimpleGraph (Fin n), Winner G Δ ∧ diameter G = D := by
  have hN : Δ < Fintype.card (Fin n) := by simpa using hn
  have hall (D : ℕ) := maximizing_diameters (Fin n) hΔ hN D
  simp only [Fintype.card_fin] at hall
  refine ⟨?_, diameters_card n Δ, hall⟩
  obtain ⟨G, hw⟩ := winner_exists
    (show Fintype.card (Fin n) = n-1+1 by rw [Fintype.card_fin]; omega)
    (show 2 ≤ Δ-2 by omega) (by omega)
  rw [show Δ-2+2 = Δ by omega] at hw
  exact ⟨diameter G, (hall _).mpr ⟨G, hw, rfl⟩⟩

end InverseIndex
end
