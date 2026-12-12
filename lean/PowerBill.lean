import PowerDiscount

noncomputable section
namespace RationalPower.Balance

noncomputable def bill (ps : List (ℕ × ℕ)) (f : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  (ps.map (fun z => if z.1 ≤ j ∧ j < z.2 then f j z.1 else 0)).sum

theorem bill_single {s X p v : ℕ} (f : ℕ → ℕ → ℝ) (h : s ≤ p) :
    isum s X (bill [(p, v)] f) = isum p (min v X) (fun j => f j p) := by
  have he : (Finset.Ico s X).filter (fun j => p ≤ j ∧ j < v) = Finset.Ico p (min v X) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]
    omega
  simp only [isum, bill, List.map_singleton, List.sum_singleton]
  rw [← Finset.sum_filter, he]

private theorem isum_bill_cons (s X : ℕ) (z : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (f : ℕ → ℕ → ℝ) :
    isum s X (bill (z :: ps) f) =
      isum s X (bill [z] f) + isum s X (bill ps f) := by
  simp only [isum, bill, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, add_zero, Finset.sum_add_distrib]

private theorem energy_self (p : ℕ) : energy p p = 0 := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have ha : pos ((p : ℝ) - p) = 0 := by simp only [sub_self, pos, max_self]
  have hb : pos ((p : ℝ) - 2 * p) = 0 :=
    max_eq_left (by linarith only [hp0])
  rw [energy, ha, hb]
  ring

theorem bill_le {s X : ℕ} (ps : List (ℕ × ℕ))
    (hp : ∀ z ∈ ps, 0 < z.1 ∧ s ≤ z.1) :
    isum s X (bill ps charge) ≤ isum s X (bill ps q) := by
  induction ps with
  | nil => simp [isum, bill]
  | cons z ps ih =>
    have hz := hp z (List.mem_cons_self ..)
    have htail : ∀ w ∈ ps, 0 < w.1 ∧ s ≤ w.1 :=
      fun w hw => hp w (List.mem_cons_of_mem _ hw)
    have hsingle : isum s X (bill [z] charge) ≤ isum s X (bill [z] q) := by
      rcases z with ⟨p, v⟩
      rw [bill_single charge hz.2, bill_single q hz.2]
      by_cases hv : p ≤ min v X
      · rw [sum_charge hv p, energy_self, sub_zero]
        exact cumulative hz.1 hv
      · have hv' : min v X ≤ p := (lt_of_not_ge hv).le
        simp [isum, Finset.Ico_eq_empty_of_le hv']
    rw [isum_bill_cons s X z ps charge, isum_bill_cons s X z ps q]
    exact add_le_add hsingle (ih htail)

end RationalPower.Balance
end
