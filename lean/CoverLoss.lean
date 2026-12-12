import CoverRouting
import CoverLower

/-! The number of unused mixed incidences is bounded by subtracting one
representative for every point in the union of the active classes. -/
namespace CoverIndex
open Finset
noncomputable section

private lemma union_bound {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) :
    (#(s.biUnion t) : ℚ) ≤ ∑ i ∈ s, (#(t i) : ℚ) := by
  rw [← Nat.cast_sum]
  exact_mod_cast (card_biUnion_le (s := s) (t := t))

lemma discarded_count (m : ℕ) (f : ℕ → ℕ) :
    (∑ d ∈ mods m, (#(discarded m f d) : ℚ)) + (#(hits m f) : ℚ) ≤
      (m : ℚ) * mass m := by
  let kept := fun d => (cell m d (f d)).filter fun x => pick m f x = d
  have hsub : hits m f ⊆ (mods m).biUnion kept := by
    intro x hx
    obtain ⟨hd, hcell⟩ := pick_of_hit hx
    exact mem_biUnion.mpr ⟨_, hd, mem_filter.mpr ⟨hcell, rfl⟩⟩
  have hb : (#(hits m f) : ℚ) ≤ ∑ d ∈ mods m, (#(kept d) : ℚ) :=
    le_trans (by exact_mod_cast card_le_card hsub) (union_bound _ _)
  refine (add_le_add le_rfl hb).trans ?_
  rw [← sum_add_distrib, mass, Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  rw [add_comm, ← Nat.cast_add]
  have h : #(kept d) + #(discarded m f d) = #(cell m d (f d)) :=
    card_filter_add_card_filter_not (fun x => pick m f x = d)
  rw [h, card_cell_rat hd, mul_one_div]

lemma discarded_bound {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    (∑ d ∈ mods m, (#(discarded m f d) : ℚ)) ≤
      (m : ℚ) * (mass m ^ 2 / (1 + mass m)) := by
  have hpos := add_pos_of_pos_of_nonneg (by norm_num : (0 : ℚ) < 1) (mass_nonneg m)
  have eq : (m : ℚ) * (mass m ^ 2 / (1 + mass m)) =
      (m : ℚ) * mass m - (m : ℚ) * mass m / (1 + mass m) := by
    field_simp
    ring
  rw [eq]
  linarith only [discarded_count m f, lower hm f]

lemma extrasAt_bound {m n e : ℕ} (hm : 0 < m) (he : e ∈ mods n) (f : ℕ → ℕ) :
    (#(extrasAt m n f e) : ℚ) ≤
      (m : ℚ) * (mass m ^ 2 / (1 + mass m)) * (n / (e : ℚ)) := by
  unfold extrasAt
  refine (union_bound _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (discarded_bound hm (slice f e))
    (by positivity : (0 : ℚ) ≤ n / (e : ℚ)))
  rw [sum_mul]
  apply sum_le_sum
  intro d _
  rw [card_product, Nat.cast_mul, card_cell_rat he]

lemma extras_bound {m : ℕ} (hm : 0 < m) (n : ℕ) (f : ℕ → ℕ) :
    (#(extras m n f) : ℚ) ≤
      (m : ℚ) * (mass m ^ 2 / (1 + mass m)) * (n * mass n) := by
  unfold extras
  refine (union_bound _ _).trans ?_
  rw [show mass n = ∑ d ∈ mods n, (1 : ℚ) / d from rfl, Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_one_div]
  exact extrasAt_bound hm he f

theorem fibre_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    rho (m * n) ≤ rho m + rho n + mass m ^ 2 / (1 + mass m) * mass n := by
  obtain ⟨f, hf⟩ := attained (m * n)
  have h : (r (m * n) : ℚ) ≤ (m : ℚ) * r n + (n : ℚ) * r m + #(extras m n f) := by
    rw [← hf]
    exact_mod_cast card_routed hm hn hcop f
  rw [rho, div_le_iff₀ (by positivity : (0 : ℚ) < ↑(m * n))]
  refine h.trans ((add_le_add le_rfl (extras_bound hm n f)).trans ?_)
  rw [Nat.cast_mul, ← rho_mul hm, ← rho_mul hn]
  exact le_of_eq (by ring)

end
end CoverIndex
