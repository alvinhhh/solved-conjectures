import AverageCompletion
import AverageTransversal
import Mathlib.Data.Fintype.Sigma

/-! Lift an arbitrary packing for each slope to the parallel transversals of that slope. -/
noncomputable section
namespace Transport.Average.Transition
open Finset

variable {L q : ℕ} [NeZero q] {S : Type}
  (e : S ≃ ZMod q) (K : S → ℕ) (P : S → Finset (Finset (Fin L)))

abbrev Col (q : ℕ) {L : ℕ} {S : Type} (P : S → Finset (Finset (Fin L))) :=
  Σ s : S, ↥(P s) × ZMod q

/-- Each column is indexed by a slope, a block, and an intercept. -/
def plan (i : Fin L × ZMod q) (j : Col q P) : ℝ :=
  if i.1 ∈ j.2.1.val ∧ i.2 - (i.1.val : ZMod q) * e j.1 = j.2.2
  then 1 / (K j.1 : ℝ) else 0

omit [NeZero q] in
theorem nonneg (i : Fin L × ZMod q) (j : Col q P) : 0 ≤ plan e K P i j := by
  unfold plan
  split <;> positivity

omit [NeZero q] in
theorem positive (hK : ∀ s, 2 ≤ K s) (i : Fin L × ZMod q) (j : Col q P) :
    0 < plan e K P i j ↔ i.1 ∈ j.2.1.val ∧
      i.2 = j.2.2 + (i.1.val : ZMod q) * e j.1 := by
  have h : 0 < (K j.1 : ℝ) := by exact_mod_cast (show 0 < K j.1 from lt_of_lt_of_le (by decide) (hK _))
  simp only [plan, sub_eq_iff_eq_add]
  split <;> simp_all

theorem column (hK : ∀ s, 2 ≤ K s) (hP : ∀ s, Packing (K s) (P s)) (j : Col q P) :
    ∑ i, plan e K P i j = 1 := by
  have h : 0 < (K j.1 : ℝ) := by exact_mod_cast (show 0 < K j.1 from lt_of_lt_of_le (by decide) (hK _))
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin L, if i ∈ j.2.1.val then 1 / (K j.1 : ℝ) else 0 := by
      refine sum_congr rfl ?_
      intro i _
      by_cases hi : i ∈ j.2.1.val <;> simp [plan, hi, sub_eq_iff_eq_add]
    _ = 1 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
        (hP _).size _ j.2.1.property, nsmul_eq_mul, mul_one_div, div_self h.ne']

theorem degree (hK : ∀ s, 2 ≤ K s) (hP : ∀ s, Packing (K s) (P s)) (j : Col q P) :
    colDegree (plan e K P) j = K j.1 := by
  rw [colDegree, card_filter, Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin L, if i ∈ j.2.1.val then (1 : ℕ) else 0 := by
      refine sum_congr rfl ?_
      intro i _
      by_cases hi : i ∈ j.2.1.val <;> simp [positive e K P hK, hi]
    _ = K j.1 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
        (hP _).size _ j.2.1.property, smul_eq_mul, mul_one]

theorem load_slope (hL : 1 ≤ L) (hK : ∀ s, 2 ≤ K s) (hP : ∀ s, Packing (K s) (P s))
    (i : Fin L × ZMod q) (s : S) :
    ∑ b : ↥(P s) × ZMod q, plan e K P i ⟨s,b⟩ ≤
      ((L : ℝ)-1) / (K s * ((K s : ℝ)-1)) := by
  have hk : (1 : ℝ) < K s := by exact_mod_cast (hK s)
  have hp : (0 : ℝ) < K s := lt_trans zero_lt_one hk
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ B : ↥(P s), if i.1 ∈ B.val then 1 / (K s : ℝ) else 0 := by
      refine sum_congr rfl ?_
      intro B _
      by_cases hi : i.1 ∈ B.val <;> simp [plan, hi]
    _ = ((P s).filter (fun B => i.1 ∈ B)).card / (K s : ℝ) := by
      rw [sum_coe_sort (P s) (fun B => if i.1 ∈ B then 1 / (K s : ℝ) else 0),
        ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      have hr := (hP s).row i.1
      have hr' := Nat.cast_le (α := ℝ) |>.mpr hr
      rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ K s by exact le_trans (by decide) (hK _)),
        Nat.cast_sub hL, Nat.cast_one] at hr'
      rw [div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right hp,
        le_div_iff₀ (sub_pos.mpr hk), mul_comm]
      exact hr'

theorem free (hq : L.factorial ∣ q - 1) (hK : ∀ s, 2 ≤ K s)
    (hP : ∀ s, Packing (K s) (P s)) : Free (plan e K P) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨s,B,x⟩ ⟨s',C,x'⟩ hrow hcol hi hj hi' hj'
  simp only [positive e K P hK] at hi hj hi' hj'
  have hij : i ≠ j := by
    rintro rfl
    exact hrow (Prod.ext rfl (hi.2.trans hj'.2.symm))
  obtain ⟨hx, hs⟩ := transversal_unique hq hij (hi.2.symm.trans hi'.2) (hj'.2.symm.trans hj.2)
  have he := e.injective hs
  subst s' x'
  have hc : B = C := Subtype.ext ((hP s).pair B.property C.property hij hi.1 hj'.1 hi'.1 hj.1)
  subst C
  exact hcol rfl

end Transport.Average.Transition

/-! Two block sizes on complementary sets of slopes. -/
namespace Transport.Average
open Finset Transition

variable {L k q t : ℕ} [NeZero q] {P Q : Finset (Finset (Fin L))}

private theorem load_mix (ht : t ≤ q) (L k : ℕ) :
    (t : ℝ) * (((L : ℝ) - 1) / (k * ((k : ℝ) - 1))) +
      ((q - t : ℕ) : ℝ) * (((L : ℝ) - 1) / (((k : ℝ) + 1) * k)) =
    ((L : ℝ) - 1) * q *
      (((t : ℝ)/q)/(k*((k : ℝ)-1)) + (1-(t : ℝ)/q)/(k*((k : ℝ)+1))) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [Nat.cast_sub ht, mul_add, mul_assoc _ (q : ℝ), mul_assoc _ (q : ℝ),
    ← mul_div_assoc (q : ℝ), mul_div_cancel₀ _ hq, ← mul_div_assoc (q : ℝ),
    mul_sub (q : ℝ), mul_one, mul_div_cancel₀ _ hq]
  ring

/-- The lifted columns have unit mass and give an exact count of excess edges. -/
theorem transition_plan (hL : 1 ≤ L) (hk : 2 ≤ k)
    (hq : L.factorial ∣ q - 1) (ht : t ≤ q)
    (hp : Packing k P) (hr : Packing (k+1) Q) :
    ∃ (B : Type) (_ : Fintype B) (p : Fin L × ZMod q → B → ℝ),
      Free p ∧ (∀ i j, 0 ≤ p i j) ∧ (∀ j, ∑ i, p i j = 1) ∧
      (∀ i, ∑ j, p i j ≤ ((L : ℝ) - 1) * q *
        (((t : ℝ)/q)/(k*((k : ℝ)-1)) + (1-(t : ℝ)/q)/(k*((k : ℝ)+1)))) ∧
      edges p = Fintype.card B + q * (t * P.card * (k - 1) + (q - t) * Q.card * k) := by
  let S := Fin t ⊕ Fin (q - t)
  let e : S ≃ ZMod q := Fintype.equivOfCardEq (by
    simp only [S, Fintype.card_sum, Fintype.card_fin, ZMod.card, Nat.add_sub_of_le ht])
  let K : S → ℕ := Sum.elim (fun _ => k) (fun _ => k + 1)
  let R : S → Finset (Finset (Fin L)) := Sum.elim (fun _ => P) (fun _ => Q)
  have hK : ∀ s, 2 ≤ K s := by
    rintro (s | s)
    · exact hk
    · exact le_trans hk (Nat.le_succ _)
  have hR : ∀ s, Packing (K s) (R s) := by
    rintro (s | s)
    · exact hp
    · exact hr
  refine ⟨Col q R, inferInstance, plan e K R, free e K R hq hK hR, nonneg e K R,
    column e K R hK hR, ?_, ?_⟩
  · intro i
    rw [Fintype.sum_sigma]
    refine (sum_le_sum (fun s _ => load_slope e K R hL hK hR i s)).trans_eq ?_
    rw [Fintype.sum_sum_type]
    simpa [K, nsmul_eq_mul] using load_mix ht L k
  · simp only [edges, Col, Fintype.sum_sigma, Transition.degree e K R hK hR,
      Fintype.card_sigma, S, Fintype.sum_sum_type, K, R, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, ZMod.card, Fintype.card_fin,
      smul_eq_mul]
    have h : k = (k - 1) + 1 := by omega
    conv_lhs => lhs; rhs; rhs; rw [h]
    ring

theorem transition_coverage {ε : ℝ} (hk : 2 ≤ k) (ht : t ≤ q)
    (hp' : (1 - ε) * L * ((L : ℝ) - 1) ≤ (P.card : ℝ) * k * ((k : ℝ) - 1))
    (hr' : (1 - ε) * L * ((L : ℝ) - 1) ≤ (Q.card : ℝ) * ((k : ℝ) + 1) * k) :
    (1-ε) * (q : ℝ)^2 * L * ((L : ℝ)-1) *
      (((t : ℝ)/q)/k + (1-(t : ℝ)/q)/((k : ℝ)+1)) ≤
      ((q * (t * P.card * (k - 1) + (q - t) * Q.card * k) : ℕ) : ℝ) := by
  have hk₁ : 1 ≤ k := by omega
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp : (1-ε)*L*((L : ℝ)-1)/k ≤ (P.card : ℝ) * ((k : ℝ)-1) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < k)]
    exact hp'.trans_eq (by ring)
  have hr : (1-ε)*L*((L : ℝ)-1)/((k : ℝ)+1) ≤ (Q.card : ℝ) * k := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ)+1)]
    exact hr'.trans_eq (by ring)
  push_cast [Nat.cast_sub hk₁, Nat.cast_sub ht]
  calc
    _ = (q : ℝ) * (t * ((1-ε)*L*((L : ℝ)-1)/k) +
        ((q : ℝ)-t) * ((1-ε)*L*((L : ℝ)-1)/((k : ℝ)+1))) := by
      field_simp
    _ ≤ (q : ℝ) * (t * (P.card * ((k : ℝ)-1)) + ((q : ℝ)-t) * (Q.card * (k : ℝ))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hp (by positivity))
        (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (by exact_mod_cast ht)))) (by positivity)
    _ = _ := by ring

end Transport.Average

/-! Finite lower bound from mixed transversal packings. -/
namespace Transport.Average
open Finset

theorem transition_count {m n L k q t : ℕ} [NeZero q]
    {P Q : Finset (Finset (Fin L))}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hL : 1 ≤ L) (hk : 2 ≤ k)
    (hq : L.factorial ∣ q - 1) (ht : t ≤ q)
    (hp : Packing k P) (hr : Packing (k+1) Q)
    (ha : L*q ≤ m)
    (hreserve : (m : ℝ) ≤ ((m : ℝ) - L*q) * ((n : ℝ)/m))
    (hload : ((L : ℝ) - 1) * q *
      (((t : ℝ)/q)/(k*((k : ℝ)-1)) + (1-(t : ℝ)/q)/(k*((k : ℝ)+1))) ≤ (n : ℝ)/m) :
    q * (t * P.card * (k - 1) + (q - t) * Q.card * k) ≤ D m n := by
  obtain ⟨B, instB, p, hf, hn, hc, hl, he⟩ := transition_plan hL hk hq ht hp hr
  have hcard : Fintype.card (Fin L × ZMod q) = L*q := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hA := hcard.trans_le ha
  have hs : ((univ.filter fun i => ∑ j, p i j < (n:ℝ)/m).card : ℝ) ≤
      ((m:ℝ) - Fintype.card (Fin L × ZMod q)) * ((n:ℝ)/m) := by
    rw [hcard, Nat.cast_mul]
    apply le_trans _ hreserve
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans (card_univ.le.trans hA))
  have h := complete hm hmn p hA hn hc (fun i => (hl i).trans hload) hf hs
  rw [he] at h
  exact Nat.le_of_add_le_add_left h

theorem transition_lower {m n L k q t : ℕ} [NeZero q] {ε : ℝ}
    {P Q : Finset (Finset (Fin L))}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hL : 1 ≤ L) (hk : 2 ≤ k)
    (hq : L.factorial ∣ q - 1) (ht : t ≤ q)
    (hp : Packing k P) (hr : Packing (k+1) Q)
    (hp' : (1 - ε) * L * ((L : ℝ) - 1) ≤ (P.card : ℝ) * k * ((k : ℝ) - 1))
    (hr' : (1 - ε) * L * ((L : ℝ) - 1) ≤ (Q.card : ℝ) * ((k : ℝ) + 1) * k)
    (ha : L*q ≤ m)
    (hreserve : (m : ℝ) ≤ ((m : ℝ) - L*q) * ((n : ℝ)/m))
    (hload : ((L : ℝ) - 1) * q *
      (((t : ℝ)/q)/(k*((k : ℝ)-1)) + (1-(t : ℝ)/q)/(k*((k : ℝ)+1))) ≤ (n : ℝ)/m) :
    (1-ε) * (q : ℝ)^2 * L * ((L : ℝ)-1) *
      (((t : ℝ)/q)/k + (1-(t : ℝ)/q)/((k : ℝ)+1)) ≤ (D m n : ℝ) := by
  refine (transition_coverage hk ht hp' hr').trans ?_
  exact Nat.cast_le.mpr (transition_count hm hmn hL hk hq ht hp hr ha hreserve hload)

end Transport.Average
