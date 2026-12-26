import GatedExecution

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace GateCycle
open scoped Classical

def fee (q x : ℝ) : ℝ := if q ≤ x then q else 0

/-- A weight at or below the threshold contributes its full slope up to the new multiplier. -/
private theorem fee_increment {a u x y : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y)
    (hy : 0 ≤ y) (hu : u * y = 1) :
    fee a u * (y - x) ≤ min 1 (a * y) - min 1 (a * x) := by
  have hmono := mul_le_mul_of_nonneg_left hxy ha
  by_cases h : a ≤ u
  · have hle := (mul_le_mul_of_nonneg_right h hy).trans hu.le
    rw [fee, ite_eq_left h, mul_sub, min_eq_right hle, min_eq_right (hmono.trans hle)]
  · rw [fee, ite_eq_right h, zero_mul]
    exact sub_nonneg.mpr (min_le_min le_rfl hmono)

/-- Summation by parts for a finite list of weights. The height threshold may
vary with time, and the clipping bound is allowed to exclude identically zero terms. -/
theorem fee_bound {W : Type} [Fintype W] (w : W → ℝ) (G H : ℕ → ℝ)
    {p q : ℕ} (hpq : p ≤ q) {n d m : ℝ} (hn : 0 < n) (hd : 0 ≤ d)
    (hsize : ∀ x : ℝ, (∑ i, min 1 (w i * x)) ≤ m)
    (hw : ∀ i, 0 ≤ w i)
    (hpos : ∀ t, p ≤ t → t < q → 0 < H t)
    (hdec : ∀ t, p ≤ t → t+1 < q → H (t+1) ≤ H t)
    (hdrop : ∀ t, p ≤ t → t < q → H t ≤ d * (G t - G (t+1)))
    (hcap : ∀ t, p ≤ t → t < q → G t ≤ n * ∑ i, fee (w i) (H t))
    (hend : G q = 0) :
    ((q-p : ℕ) : ℝ) ≤ d * n * m := by
  let C (x : ℝ) := ∑ i, min 1 (w i * x)
  let P (t : ℕ) (x : ℝ) := d * (n * C x - G t * x)
  -- Raising the multiplier to 1 / H t cannot decrease P. The drop in G adds at least one.
  have step (t : ℕ) (hpt : p ≤ t) (ht : t < q) (x : ℝ) (hx : x ≤ 1 / H t) :
      P t x + 1 ≤ P (t+1) (1 / H t) := by
    let y := 1 / H t
    have hy : 0 ≤ y := (one_div_pos.mpr (hpos t hpt ht)).le
    have he : H t * y = 1 := by
      dsimp only [y]
      rw [one_div, mul_inv_cancel₀ (hpos t hpt ht).ne']
    have hsum : (∑ i, fee (w i) (H t)) * (y - x) ≤ C y - C x := by
      dsimp only [C]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => fee_increment (hw i) hx hy he
    have hraise : G t * (y - x) ≤ n * (C y - C x) := calc
      _ ≤ (n * ∑ i, fee (w i) (H t)) * (y - x) :=
        mul_le_mul_of_nonneg_right (hcap t hpt ht) (sub_nonneg.mpr hx)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hn.le
    have hgain : 1 ≤ d * (G t - G (t+1)) * y :=
      he.ge.trans (mul_le_mul_of_nonneg_right (hdrop t hpt ht) hy)
    change d * (n * C x - G t * x) + 1 ≤ d * (n * C y - G (t+1) * y)
    linarith only [mul_le_mul_of_nonneg_left hraise hd, hgain]
  -- Keep the preceding multiplier at the endpoint, where H q is unrestricted.
  have bound (t : ℕ) (hpt : p ≤ t) (htq : t ≤ q) :
      ∃ x : ℝ, (t < q → x ≤ 1 / H t) ∧ ((t-p : ℕ) : ℝ) ≤ P t x := by
    induction t, hpt using Nat.le_induction with
    | base =>
      refine ⟨0, fun h => (one_div_pos.mpr (hpos p le_rfl h)).le, ?_⟩
      have hzero : C 0 = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [mul_zero, min_eq_right zero_le_one]
      simp [P, hzero]
    | succ t hpt ih =>
      have ht : t < q := htq
      obtain ⟨x, hx, hPx⟩ := ih ht.le
      refine ⟨1 / H t, fun h => one_div_le_one_div_of_le
        (hpos (t+1) (Nat.le_succ_of_le hpt) h) (hdec t hpt h), ?_⟩
      rw [show t+1-p = (t-p).succ by omega, Nat.cast_succ]
      exact (add_le_add hPx le_rfl).trans (step t hpt ht x (hx ht))
  obtain ⟨x, _, hPx⟩ := bound q hpq le_rfl
  refine hPx.trans ?_
  dsimp only [P]
  rw [hend, zero_mul, sub_zero, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hsize x) (mul_nonneg hd hn.le)

end GateCycle

namespace GateCycle
open scoped Classical

/-- On the path up to and including its first periodic state, charges at
distinct vertices use distinct indices. -/
theorem pay_orbit {I W : Type} [Fintype I] [Fintype W] (f : I → I)
    (d : I → ℝ) (pay : W → ℝ) (mark : I → W) (hinj : Function.Injective mark)
    (h0 : ∀ i, 0 ≤ pay i)
    (hs : ∀ i, d i ≤ d (f i) + pay (mark i))
    (he : ∀ i, (∃ m : ℕ, 0 < m ∧ f^[m] i = i) → d i ≤ pay (mark i)) (i : I) :
    d i ≤ ∑ a, pay a := by
  let x := fun k : ℕ => f^[k] i
  let P := fun k : ℕ => ∃ m : ℕ, 0 < m ∧ f^[m] (x k) = x k
  obtain ⟨z, _, hz⟩ := enters_cycle f i
  have hex : ∃ k, P k := ⟨z, hz⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have norep : ∀ u v, u < v → v ≤ k → x u ≠ x v := by
    intro u v huv hv heq
    apply Nat.find_min hex (huv.trans_le hv)
    refine ⟨v-u, Nat.sub_pos_of_lt huv, ?_⟩
    dsimp only [x]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel huv.le]
    exact heq.symm
  let m := fun u => mark (x u)
  have hi : Set.InjOn m ↑(Finset.range (k+1)) := by
    intro u hu v hv heq
    have ha := hinj heq
    rcases lt_trichotomy u v with h | h | h
    · exact (norep u v h (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) ha).elim
    · exact h
    · exact (norep v u h (Nat.le_of_lt_succ (Finset.mem_range.mp hu)) ha.symm).elim
  have partialSum : ∀ j, d i ≤ d (x j) + ∑ l ∈ Finset.range j, pay (m l) := by
    intro j
    induction j with
    | zero => simp [x]
    | succ j ih =>
      have hstep : d (x j) ≤ d (x (j+1)) + pay (m j) := by
        simpa only [x, m, Function.iterate_succ_apply'] using hs (x j)
      rw [Finset.sum_range_succ]
      linarith only [ih, hstep]
  calc
    d i ≤ ∑ l ∈ Finset.range (k+1), pay (m l) := by
      rw [Finset.sum_range_succ]
      have hlast : d (x k) ≤ pay (m k) := he _ hk
      linarith only [partialSum k, hlast]
    _ = ∑ a ∈ (Finset.range (k+1)).image m, pay a := (Finset.sum_image hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => h0 a)

namespace Run
variable {I A : Type} (r : Run I A)

/-- Two sorts of charges, indexed by states and actions. -/
def charge (p q : ℕ) : I ⊕ A → ℝ
  | .inl s => r.gap q p s
  | .inr a => max 0 (-r.x.gain q a)

def tag (t : ℕ) (s : I) : I ⊕ A :=
  if s ∈ r.core t then .inl s else .inr (r.policy t s)

variable {r} [DecidableEq A] {p q t T : ℕ}

theorem tag_injective (h : r.Admissible T) (ht : t ≤ T) : Function.Injective (r.tag t) := by
  have retract (i : I) : Sum.elim id r.x.src (r.tag t i) = i := by
    unfold tag
    split
    · rfl
    · exact h.source t ht i
  intro i j he
  exact (retract i).symm.trans ((congrArg (Sum.elim id r.x.src) he).trans (retract j))

variable [Fintype I]

theorem charge_nonneg (h : r.Admissible T) (hq : q ≤ T) (hp : p ≤ q) :
    ∀ a, 0 ≤ r.charge p q a := by
  rintro (s|a)
  · exact sub_nonneg.mpr (value_mono h hp hq s)
  · exact le_max_left _ _

variable [Nonempty I]

/-- Height above the current policy, measured from the end of a quiet interval. -/
def height (r : Run I A) (q t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (r.gap q t)

omit [DecidableEq A] in
theorem height_spec (r : Run I A) (q t : ℕ) (i : I) : r.gap q t i ≤ r.height q t :=
  Finset.le_sup' (r.gap q t) (Finset.mem_univ i)

theorem height_anti (h : r.Admissible T) (hq : q ≤ T) (ht : t+1 < q) :
    r.height q (t+1) ≤ r.height q t := by
  refine Finset.sup'_le _ _ ?_
  intro i _
  exact (sub_le_sub_left (step_mono h (ht.le.trans hq) i) _).trans (r.height_spec q t i)

theorem height_pos (h : r.Admissible T) (hq : q ≤ T) (ht : t < q) : 0 < r.height q t := by
  by_contra! h0
  have hle : r.total q t ≤ 0 :=
    Finset.sum_nonpos (fun i _ => (r.height_spec q t i).trans h0)
  exact (total_pos h hq ht).not_ge hle

theorem height_spent (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) :
    r.height q t ≤ (Fintype.card I : ℝ) * (r.total q t - r.total q (t+1)) := by
  refine Finset.sup'_le _ _ ?_
  intro i _
  have hstep : r.x.delta t ≤ r.total q t - r.total q (t+1) := by
    linarith only [total_step h hq ht]
  exact (quiet_upper h hq hn hp ht i).trans
    (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _))

omit [Nonempty I] in
theorem cycle_charge (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) {i : I} (hi : i ∈ r.core t) :
    r.charge p q (r.tag t i) = r.gap q t i := by
  have same := (retained_value h hq hn (le_refl p) hp ht.le hi).2
  rw [tag, ite_eq_left hi, charge, gap, gap, same]

theorem tag_ceiling (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) (i : I) :
    r.charge p q (r.tag t i) ≤ r.height q t := by
  apply le_trans _ (r.height_spec q t i)
  by_cases hi : i ∈ r.core t
  · exact (cycle_charge h hq hn hp ht hi).le
  · rw [tag, ite_eq_right hi, charge]
    exact max_le (gap_nonneg h hq ht.le i) (action_gap h hq ht.le i)

theorem height_covered [Fintype A] (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) :
    r.total q t ≤ (Fintype.card I : ℝ) *
      ∑ a, (if r.charge p q a ≤ r.height q t then r.charge p q a else 0) := by
  let pay := fun a => if r.charge p q a ≤ r.height q t then r.charge p q a else 0
  have pay0 : ∀ a, 0 ≤ pay a := by
    intro a
    unfold pay
    split
    · exact charge_nonneg h hq (hp.trans ht.le) a
    · exact le_rfl
  have same : ∀ s, pay (r.tag t s) = r.charge p q (r.tag t s) :=
    fun s => ite_eq_left (tag_ceiling h hq hn hp ht s)
  have hs : ∀ i, r.gap q t i ≤ r.gap q t (r.move t i) + pay (r.tag t i) := by
    intro i
    rw [same]
    by_cases hi : i ∈ r.core t
    · rw [cycle_charge h hq hn hp ht hi]
      exact le_add_of_nonneg_left (gap_nonneg h hq ht.le _)
    · rw [tag, ite_eq_right hi, charge]
      exact (path_step h hq ht.le i).trans (add_le_add le_rfl (le_max_right _ _))
  have he : ∀ i, (∃ m : ℕ, 0 < m ∧ (r.move t)^[m] i = i) →
      r.gap q t i ≤ pay (r.tag t i) := by
    intro i hcyc
    rw [same, cycle_charge h hq hn hp ht ((h.periodic t (ht.le.trans hq) i).mpr hcyc)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => pay_orbit (r.move t) (r.gap q t) pay (r.tag t)
      (tag_injective h (ht.le.trans hq)) pay0 hs he i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact hsum

end Run
end GateCycle

namespace GateCycle.Run
open scoped Classical

variable {I A : Type} {r : Run I A} {p q t T : ℕ} {θ : ℝ} [DecidableEq A] [Fintype I]

theorem quiet_depth (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) (s : I) :
    r.gap q t s ≤ ((Fintype.card I - 1 : ℕ) : ℝ) * r.x.delta t := by
  have hT := ht.trans_le hq
  have step : ∀ i, r.gap q t i ≤ r.gap q t (r.move q i) + r.x.delta t := by
    intro i
    have hu := h.ceiling t hT (r.policy q i)
    rw [gain_expand h hq] at hu
    have hd := mul_le_of_le_one_left (gap_nonneg h hq ht.le (r.move q i))
      (h.discount (r.policy q i)).2.le
    unfold gap at hd ⊢
    linarith only [hu, hd]
  obtain ⟨k, hk, hm⟩ := enters_cycle (r.move q) s
  have hs := (h.periodic q hq _).mpr hm
  have he := (retained_value h hq hn hp ht.le le_rfl hs).2
  have hz : r.gap q t ((r.move q)^[k] s) = 0 := sub_eq_zero.mpr he.symm
  have hb := orbit_bound step s k
  rw [hz, zero_add] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show k ≤ Fintype.card I - 1 by omega)) (h.positive t hT).le)

variable [Fintype A]

/-- The final policy has n distinct zero-gain actions. Their zero charges
cancel the cost of allowing one additional charge for every state. -/
theorem charge_count (h : r.Admissible T) (hq : q ≤ T) (p : ℕ) (x : ℝ) :
    (∑ i, min 1 (r.charge p q i * x)) ≤ Fintype.card A := by
  let f : I → I ⊕ A := fun i => Sum.inr (r.policy q i)
  let c := fun i => min 1 (r.charge p q i * x)
  have hf : Function.Injective f := fun _ _ hv => policy_injective h hq (Sum.inr.inj hv)
  have hskip : (Fintype.card I : ℝ) ≤ ∑ i, (1 - c i) := by
    calc
      _ = ∑ _i : I, (1 : ℝ) := by simp
      _ = ∑ i ∈ Finset.univ.image f, (1 - c i) := by
        rw [Finset.sum_image hf.injOn]
        apply Finset.sum_congr rfl
        intro i _
        simp [c, f, charge, h.bellman q hq]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => sub_nonneg.mpr (min_le_left _ _))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    nsmul_eq_mul, Nat.cast_add, mul_one] at hskip
  change (∑ i, c i) ≤ Fintype.card A
  linarith only [hskip]

variable [Nonempty I]

omit [Fintype A] in
theorem height_drop (h : r.Admissible T) (hq : q ≤ T) (hn : r.Quiet p q)
    (hp : p ≤ t) (ht : t < q) :
    r.height q t ≤ ((Fintype.card I - 1 : ℕ) : ℝ) * (r.total q t - r.total q (t+1)) := by
  refine Finset.sup'_le _ _ ?_
  intro i _
  have hstep : r.x.delta t ≤ r.total q t - r.total q (t+1) := by
    linarith only [total_step h hq ht]
  exact (quiet_depth h hq hn hp ht i).trans
    (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _))

/-- No logarithmic factor is required to control a stage without new cycles. -/
theorem quiet_short (h : r.Admissible T) (hpq : p ≤ q) (hq : q ≤ T) (hn : r.Quiet p q) :
    q-p ≤ (Fintype.card I - 1) * Fintype.card I * Fintype.card A := by
  have hend : r.total q q = 0 := by simp [total, gap]
  have hh := fee_bound (r.charge p q) (r.total q) (r.height q) hpq
    (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card I)
    (Nat.cast_nonneg (Fintype.card I - 1)) (charge_count h hq p)
    (charge_nonneg h hq hpq) (fun _ _ ht => height_pos h hq ht)
    (fun _ _ ht => height_anti h hq ht) (fun _ hp ht => height_drop h hq hn hp ht)
    (fun _ hp ht => height_covered h hq hn hp ht) hend
  exact_mod_cast hh

theorem short_branches (h : r.Admissible T) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hbr : r.branches θ T) :
    ∃ K : ℕ, (K : ℝ) ≤ ((Fintype.card A : ℝ) + 1) *
      ((Fintype.card I : ℝ)^2 * (2 + Real.log (Fintype.card I))) / θ ∧
      T ≤ K + (K + 1) * ((Fintype.card I - 1) * Fintype.card I * Fintype.card A) := by
  refine ⟨_, charged_bound h hθ (branches_gated h hθ' hbr), ?_⟩
  apply segments_bound (r.eventSet T) (Finset.filter_subset _ _)
  intro p q hpq hq he
  apply quiet_short h hpq hq
  intro u hpu hu hc
  exact he u hpu hu (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hu.trans_le hq), hc⟩)

/-- For any integral upper bound M on the cycle count, the rule reaches a
stationary optimum after at most M + (M+1)(n-1)nm updates. -/
theorem reaches_optimum_fast (h : r.Execution θ) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {M : ℕ} (hM : ((Fintype.card A : ℝ) + 1) *
      ((Fintype.card I : ℝ)^2 * (2 + Real.log (Fintype.card I))) / θ ≤ (M : ℝ))
    :
    ∃ t ≤ M + (M+1) * ((Fintype.card I - 1) * Fintype.card I * Fintype.card A),
      r.stopped t ∧ r.dominates t := by
  let B := M + (M+1) * ((Fintype.card I - 1) * Fintype.card I * Fintype.card A)
  by_contra hfail
  have hgo : ∀ t < B+1, ¬ r.stopped t := by
    intro u hu hstop
    exact hfail ⟨u, Nat.le_of_lt_succ hu, hstop, optimal_at_stop h hstop⟩
  obtain ⟨ha, hb⟩ := prefix_of_execution h hgo
  obtain ⟨K, hk, ht⟩ := short_branches ha hθ hθ' hb
  have hkm : K ≤ M := Nat.cast_le.mp (hk.trans hM)
  exact Nat.not_succ_le_self B (ht.trans (Nat.add_le_add hkm
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hkm 1))))

end GateCycle.Run

end

#print axioms GateCycle.fee
#print axioms GateCycle.fee_bound
#print axioms GateCycle.pay_orbit
#print axioms GateCycle.Run.charge
#print axioms GateCycle.Run.tag
#print axioms GateCycle.Run.tag_injective
#print axioms GateCycle.Run.charge_nonneg
#print axioms GateCycle.Run.height
#print axioms GateCycle.Run.height_spec
#print axioms GateCycle.Run.height_anti
#print axioms GateCycle.Run.height_pos
#print axioms GateCycle.Run.height_spent
#print axioms GateCycle.Run.cycle_charge
#print axioms GateCycle.Run.tag_ceiling
#print axioms GateCycle.Run.height_covered
#print axioms GateCycle.Run.quiet_depth
#print axioms GateCycle.Run.charge_count
#print axioms GateCycle.Run.height_drop
#print axioms GateCycle.Run.quiet_short
#print axioms GateCycle.Run.short_branches
#print axioms GateCycle.Run.reaches_optimum_fast
