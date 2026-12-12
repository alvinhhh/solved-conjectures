import PowerEnergy

noncomputable section
namespace RationalPower.Balance

def slots (p v : ℕ) : ℕ := ∑ j ∈ Finset.Ico p v, min p (j + 1 - p)

private theorem slot_charge {p j : ℕ} (hpj : p ≤ j) :
    ((min p (j + 1 - p) : ℕ) : ℝ) ≤ charge j p + 1 / 2 := by
  have h : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hpj
  have hL : ((min p (j + 1 - p) : ℕ) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.min_le_left p (j + 1 - p)
  have hR : ((min p (j + 1 - p) : ℕ) : ℝ) ≤ ((j + 1 - p : ℕ) : ℝ) := by
    exact_mod_cast Nat.min_le_right p (j + 1 - p)
  rw [Nat.cast_sub (hpj.trans (Nat.le_succ j)), Nat.cast_succ] at hR
  unfold charge mid
  rw [show pos ((j : ℝ) + 1 / 2 - p) = (j : ℝ) + 1 / 2 - p from
    max_eq_right (by linarith only [h])]
  by_cases hc : (p : ℝ) ≤ (j : ℝ) + 1 / 2 - p
  · rw [min_eq_left hc]
    linarith only [hL]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hc))]
    linarith only [hR]

theorem slots_le {p v N : ℕ} (hv : v ≤ N) :
    (slots p v : ℝ) ≤ isum 0 N (bill [(p, v)] charge) + isum 0 N (active [(p, v)]) / 2 := by
  unfold active
  rw [bill_single charge (Nat.zero_le p), bill_single (fun _ _ => 1) (Nat.zero_le p),
    min_eq_left hv]
  rw [slots, Nat.cast_sum]
  calc
    (∑ j ∈ Finset.Ico p v, ((min p (j + 1 - p) : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.Ico p v, (charge j p + 1 / 2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact slot_charge (Finset.mem_Ico.mp hj).1
    _ = isum p v (fun j => charge j p) + isum p v (fun _ => 1) / 2 := by
      simp only [isum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring

private theorem isum_bill_cons (s X : ℕ) (z : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (f : ℕ → ℕ → ℝ) :
    isum s X (bill (z :: ps) f) =
      isum s X (bill [z] f) + isum s X (bill ps f) := by
  simp only [isum, bill, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, add_zero, Finset.sum_add_distrib]

theorem slots_total {N : ℕ} (ps : List (ℕ × ℕ)) (h : ∀ z ∈ ps, z.2 ≤ N) :
    (((ps.map (fun z => slots z.1 z.2)).sum : ℕ) : ℝ) ≤
      isum 0 N (bill ps charge) + isum 0 N (active ps) / 2 := by
  induction ps with
  | nil => simp [isum, bill, active]
  | cons z ps ih =>
    have hz := slots_le (p := z.1) (h z (List.mem_cons_self ..))
    have htail : ∀ w ∈ ps, w.2 ≤ N := fun w hw => h w (List.mem_cons_of_mem _ hw)
    have ha : isum 0 N (active (z :: ps)) =
        isum 0 N (active [z]) + isum 0 N (active ps) :=
      isum_bill_cons 0 N z ps (fun _ _ => 1)
    rw [List.map_cons, List.sum_cons, Nat.cast_add,
      isum_bill_cons 0 N z ps charge, ha]
    have ht := ih htail
    have he : (z.1, z.2) = z := Prod.eta z
    rw [he] at hz
    linarith only [hz, ht]

end RationalPower.Balance
end
