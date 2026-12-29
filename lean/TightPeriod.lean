import TightDilate

/-! A prime-sized list of shifts that includes zero forces periods.
All nonzero dilations modulo that prime then preserve the cover. -/

namespace TightCayley.Tiling

variable {I H : Type} [AddCommGroup H] [Fintype I]
    {a : I → H} {f : H → ℕ} {p r : ℕ}

theorem common_value (v : I → ℕ) (small : ∀ i, v i ≤ 1)
    (hz : (∑ i, v i) % Fintype.card I = 0) (i j : I) :
    v i = v j := by
  have ge (s t : I) : v s ≤ v t := by
    by_contra bad
    have hs := small s
    have ht := small t
    have pos : (∑ _ : I, (0 : ℕ)) < ∑ l, v l :=
      Finset.sum_lt_sum (fun l _ => Nat.zero_le _) ⟨s, Finset.mem_univ _, by omega⟩
    have lt : (∑ l, v l) < ∑ _ : I, (1 : ℕ) :=
      Finset.sum_lt_sum (fun l _ => small l) ⟨t, Finset.mem_univ _, by omega⟩
    simp only [Finset.sum_const_zero] at pos
    simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,mul_one] at lt
    rw [Nat.mod_eq_of_lt lt] at hz
    exact pos.ne' hz
  exact Nat.le_antisymm (ge i j) (ge j i)

theorem Covers.period (h : Covers a f r) (hp : p.Prime) (hi : Fintype.card I = p)
    (small : ∀ x, f x ≤ 1) (hz : ∃ i, a i = 0) (x : H) (i : I) :
    f (x + p • a i) = f x := by
  obtain ⟨j,hj⟩ := hz
  have dv : p ∣ Fintype.card I ^ (p-1) * r := by
    rw [hi]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by have := hp.two_le; omega)) _
  have e := h.dilate_mod hp x
  rw [Nat.mod_eq_zero_of_dvd dv] at e
  have u := common_value (fun l => f (x + p • a l)) (fun _ => small _) (by rw [hi]; exact e) i j
  simpa only [hj,smul_zero,add_zero] using u

theorem along {u : H} (period : ∀ x, f (x + p • u) = f x)
    (x : H) (m : ℕ) : f (x + m • u) = f (x + (m % p) • u) := by
  have repeat_step (y : H) (k : ℕ) : f (y + k • (p • u)) = f y := by
    induction k with
    | zero => rw [zero_smul,add_zero]
    | succ k ih => rw [succ_nsmul,← add_assoc,period,ih]
  have e := Nat.mod_add_div m p
  rw [Nat.mul_comm p (m / p)] at e
  conv => lhs; rw [← e,add_smul,mul_smul,← add_assoc,repeat_step]

theorem Covers.dilate (h : Covers a f r) (hp : p.Prime) (hi : Fintype.card I = p)
    (small : ∀ x, f x ≤ 1) (hz : ∃ i, a i = 0) {t : ℕ} (ht : 0 < t) (lt : t < p) :
    Covers (fun i => t • a i) f r := by
  obtain ⟨m,hm,eq,large⟩ := large_multiplier hp ht lt
  have h' := h.large_factors (hi.symm ▸ hp.pos) small m hm
    (fun q hq hd => hi.symm ▸ large q hq hd)
  intro x
  rw [← h' x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := along (fun y => h.period hp hi small hz y i) x m
  rw [eq] at e
  exact e.symm

end TightCayley.Tiling
