import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
For any region invariant under positive integral scaling, Möbius inversion
transfers a linear lattice counting error to a primitive counting error
bounded by a constant times N (1 + log N). Comparing with the exact primitive
square count avoids any need to evaluate the density constant.
-/

open Finset Filter Topology
noncomputable section
namespace Gluing

def square (N : ℕ) := Icc 1 N ×ˢ Icc 1 N

def lattice (P : ℕ → ℕ → Prop) (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (square N).filter (fun z => P z.1 z.2)

def primitive (P : ℕ → ℕ → Prop) (N : ℕ) : Finset (ℕ × ℕ) :=
  (lattice P N).filter (fun z => Nat.Coprime z.1 z.2)

def Homogeneous (P : ℕ → ℕ → Prop) :=
  ∀ d : ℕ, 0 < d → ∀ x y, P (d*x) (d*y) ↔ P x y

variable (P : ℕ → ℕ → Prop) (N : ℕ)

@[simp] theorem mem_lattice {x y : ℕ} :
    (x,y) ∈ lattice P N ↔ (1 ≤ x ∧ x ≤ N) ∧ (1 ≤ y ∧ y ≤ N) ∧ P x y := by
  simp [lattice, square, and_assoc]

theorem count_multiples (hs : Homogeneous P) {d : ℕ} (hd : 0 < d) :
    #(lattice P (N / d)) =
      #((lattice P N).filter (fun z => d ∣ Nat.gcd z.1 z.2)) := by
  apply card_bij (fun z _ => (d*z.1, d*z.2))
  · rintro ⟨x,y⟩ hz
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,h⟩ := (mem_lattice ..).mp hz
    rw [mem_filter, mem_lattice]
    exact ⟨⟨⟨Nat.mul_pos hd hx, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hx'⟩,
      ⟨Nat.mul_pos hd hy, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hy'⟩,
      (hs d hd x y).mpr h⟩, Nat.dvd_gcd (dvd_mul_right ..) (dvd_mul_right ..)⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst he))
      (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ hz
    simp only [mem_filter, mem_lattice, Nat.dvd_gcd_iff] at hz
    obtain ⟨⟨⟨hx,hx'⟩,⟨hy,hy'⟩,h⟩,⟨u,rfl⟩,⟨v,rfl⟩⟩ := hz
    refine ⟨(u,v), (mem_lattice ..).mpr ⟨⟨?_,?_⟩,⟨?_,?_⟩,(hs d hd u v).mp h⟩,rfl⟩
    · by_contra! hu
      simp [show u = 0 by omega] at hx
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
    · by_contra! hv
      simp [show v = 0 by omega] at hy
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])

open ArithmeticFunction

private theorem divisor_indicator (x y : ℕ) (hx : 1 ≤ x) (hx' : x ≤ N) :
    (∑ d ∈ Icc 1 N, if d ∣ Nat.gcd x y then (moebius d : ℝ) else 0) =
      if Nat.Coprime x y then 1 else 0 := by
  rw [← sum_filter]
  have h : (Icc 1 N).filter (fun d => d ∣ Nat.gcd x y) = (Nat.gcd x y).divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    have hg := Nat.gcd_pos_of_pos_left y hx
    exact ⟨fun h => ⟨h.2, hg.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hg,
      (Nat.le_of_dvd hx (dvd_trans h.1 (Nat.gcd_dvd_left ..))).trans hx'⟩,h.1⟩⟩
  rw [h]
  simp only [Nat.coprime_iff_gcd_eq_one]
  have e := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd x y)) coe_zeta_mul_moebius
  simp only [coe_zeta_mul_apply, one_apply] at e
  simpa using congrArg (Int.cast : ℤ → ℝ) e

theorem primitive_inversion (hs : Homogeneous P) :
    (#(primitive P N) : ℝ) =
      ∑ d ∈ Icc 1 N, (moebius d : ℝ) * #(lattice P (N/d)) := by
  have hc : ∀ (s : Finset (ℕ × ℕ)), (#s : ℝ) = ∑ _z ∈ s, (1 : ℝ) := by simp
  rw [hc, primitive, sum_filter]
  trans ∑ z ∈ lattice P N, ∑ d ∈ Icc 1 N,
    if d ∣ Nat.gcd z.1 z.2 then (moebius d : ℝ) else 0
  · apply sum_congr rfl
    rintro ⟨x,y⟩ hz
    exact (divisor_indicator N x y ((mem_lattice ..).mp hz).1.1 ((mem_lattice ..).mp hz).1.2).symm
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [count_multiples P N hs (mem_Icc.mp hd).1, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

def allPoints (_ _ : ℕ) : Prop := True

@[simp] theorem all_lattice : #(lattice allPoints N) = N ^ 2 := by
  classical
  have e : lattice allPoints N = square N := by
    ext z
    unfold lattice
    rw [mem_filter]
    exact and_iff_left trivial
  rw [e]
  simp [square, Nat.card_Icc, pow_two]

def total (n : ℕ) : ℝ := #(primitive allPoints n)

private theorem reciprocal_tail (n : ℕ) :
    (∑ d ∈ Icc 2 n, 1 / (d : ℝ)^2) ≤ 3/4 := by
  suffices ∀ m : ℕ, 2 ≤ m →
      (∑ d ∈ Icc 2 m, 1 / (d : ℝ)^2) ≤ 3/4 - 1/(m : ℝ) by
    by_cases hn : 2 ≤ n
    · exact (this n hn).trans (sub_le_self _ (by positivity))
    · rw [Icc_eq_empty_of_lt (by omega : n < 2), sum_empty]
      norm_num
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ m + 1), Nat.cast_succ]
    have h : 0 < (m : ℝ) := by positivity
    have hstep : 1 / ((m : ℝ)+1)^2 ≤ 1/(m : ℝ) - 1/((m : ℝ)+1) := by
      field_simp
      nlinarith
    linarith

private theorem cast_quotient (n d : ℕ) (hd : 0 < d) :
    ((n/d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
  rw [le_div_iff₀ (by positivity : 0 < (d : ℝ))]
  exact_mod_cast Nat.div_mul_le_self n d

private theorem mu_bound (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := d))

theorem total_lower (hN : 1 ≤ N) : (N : ℝ)^2 / 4 ≤ total N := by
  rw [total, primitive_inversion allPoints N (by intro d hd x y; rfl)]
  simp only [all_lattice, Nat.cast_pow]
  have hI : Icc 1 N = insert 1 (Icc 2 N) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [hI, sum_insert (by simp), Nat.div_one, moebius_apply_one, Int.cast_one, one_mul]
  have hb :
      |∑ d ∈ Icc 2 N, (moebius d : ℝ) * ((N / d : ℕ) : ℝ)^2| ≤ (N : ℝ)^2 * (3/4) := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_tail N) (sq_nonneg (N : ℝ)))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro d hd
    have hd' : 0 < d := by have := (mem_Icc.mp hd).1; omega
    rw [abs_mul, abs_of_nonneg (sq_nonneg ((N / d : ℕ) : ℝ))]
    calc
      _ ≤ 1 * ((N : ℝ) / d)^2 := mul_le_mul (mu_bound d)
        (pow_le_pow_left₀ (by positivity) (cast_quotient N d hd') 2) (by positivity) (by norm_num)
      _ = _ := by rw [div_pow]; ring
  linarith [(abs_le.mp hb).1]

theorem discrepancy (hs : Homogeneous P) (v C : ℝ) (hC : 0 ≤ C)
    (he : ∀ n : ℕ, |(#(lattice P n) : ℝ) - v * (n : ℝ)^2| ≤ C * n) :
    |(#(primitive P N) : ℝ) - v * total N| ≤ C * N * (1 + Real.log N) := by
  rw [primitive_inversion P N hs, total, primitive_inversion allPoints N
    (by intro d hd x y; rfl), Finset.mul_sum, ← sum_sub_distrib]
  simp only [all_lattice, Nat.cast_pow]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity : 0 ≤ C * N))
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  rw [mul_left_comm v, ← mul_sub, abs_mul, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ ≤ 1 * (C * ((N/d : ℕ) : ℝ)) :=
      mul_le_mul (mu_bound d) (he _) (abs_nonneg _) (by norm_num)
    _ ≤ 1 * (C * ((N : ℝ)/d)) := by
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (cast_quotient N d (mem_Icc.mp hd).1) hC
    _ = _ := by rw [div_eq_mul_inv]; ring

def H (t : ℝ) := if t ≤ 1 then t/2 else 1 - 1/(2*t)

def wedge (l u : ℝ) (x y : ℕ) : Prop := l * x ≤ y ∧ (y : ℝ) ≤ u * x

/-- Either choice on the boundary gives the same estimate. This allows
transposition and complementation even when a line contains lattice points. -/
private def Below (t : ℝ) (P : ℕ → ℕ → Prop) :=
  ∀ x y : ℕ, ((y : ℝ) < t * x → P x y) ∧ (P x y → (y : ℝ) ≤ t * x)

private theorem column (p : ℕ → Prop) [DecidablePred p] (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ N)
    (hp : ∀ y : ℕ, ((y : ℝ) < r → p y) ∧ (p y → (y : ℝ) ≤ r)) :
    |(#((Icc 1 N).filter p) : ℝ) - r| ≤ 2 := by
  have hU : (Icc 1 N).filter p ⊆ Icc 1 ⌊r⌋₊ := by
    intro y hy
    obtain ⟨hy, hpy⟩ := mem_filter.mp hy
    exact mem_Icc.mpr ⟨(mem_Icc.mp hy).1, Nat.le_floor ((hp y).2 hpy)⟩
  have hL : Icc 1 (⌊r⌋₊ - 1) ⊆ (Icc 1 N).filter p := by
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_Icc.mp hy
    have hlt : (y : ℝ) < r := lt_of_lt_of_le
      (by exact_mod_cast (show y < ⌊r⌋₊ by omega)) (Nat.floor_le hr)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,by exact_mod_cast (hlt.le.trans hr')⟩, (hp y).1 hlt⟩
  have hu := card_le_card hU
  have hl := card_le_card hL
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hu hl
  have hlo : ⌊r⌋₊ ≤ #((Icc 1 N).filter p) + 1 := by omega
  have hlo' : (⌊r⌋₊ : ℝ) ≤ (#((Icc 1 N).filter p) : ℝ) + 1 := by exact_mod_cast hlo
  have hup : (#((Icc 1 N).filter p) : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast hu
  rw [abs_le]
  constructor <;> linarith [Nat.lt_floor_add_one r, Nat.floor_le hr]

private theorem triangle_sum (t : ℝ) :
    (∑ x ∈ Icc 1 N, t * (x : ℝ)) = t * N * (N+1 : ℝ) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), ih, Nat.cast_succ]
    ring

private theorem low_slope {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : Below t P) :
    |(#(lattice P N) : ℝ) - t/2 * (N : ℝ)^2| ≤ 3 * (N : ℝ) := by
  classical
  have hc : (#(lattice P N) : ℝ) =
      ∑ x ∈ Icc 1 N, (#((Icc 1 N).filter (P x)) : ℝ) := by
    unfold lattice square
    rw [← sum_boole, sum_product]
    exact sum_congr rfl (fun x _ => sum_boole (P x) _)
  have h : |(#(lattice P N) : ℝ) - t * N * (N+1 : ℝ) / 2| ≤ 2 * N := by
    rw [hc, ← triangle_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _x ∈ Icc 1 N, (2 : ℝ) := by
        apply sum_le_sum
        intro x hx
        apply column N (P x) _ (by positivity) _ (hp x)
        exact (mul_le_of_le_one_left (by positivity) ht').trans
          (by exact_mod_cast (mem_Icc.mp hx).2)
      _ = _ := by simp [Nat.card_Icc, mul_comm]
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) N) ht']

open Classical in
private theorem count_rows (Q : ℕ → ℕ → Prop) :
    (#(lattice Q N) : ℝ) =
    ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, if Q x y then (1 : ℝ) else 0 := by
  unfold lattice square
  rw [← sum_boole, sum_product]

private theorem count_complement :
    (#(lattice P N) : ℝ) + #(lattice (fun x y => ¬ P y x) N) = (N : ℝ)^2 := by
  classical
  rw [count_rows, count_rows]
  conv_lhs =>
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib]
  trans ∑ _x ∈ Icc 1 N, ∑ _y ∈ Icc 1 N, (1 : ℝ)
  · apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases h : P x y <;> simp [h]
  simp [Nat.card_Icc, pow_two]

private theorem slope_estimate {t : ℝ} (ht : 0 ≤ t) (hp : Below t P) :
    |(#(lattice P N) : ℝ) - H t * (N : ℝ)^2| ≤ 3 * (N : ℝ) := by
  unfold H
  split_ifs with h
  · exact low_slope P N ht h hp
  have ht' : 0 < t := by linarith
  have hc : Below (1/t) (fun x y => ¬ P y x) := by
    intro x y
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ ht', le_div_iff₀ ht', mul_comm (y : ℝ)]
    constructor
    · exact fun hlt hxy => (not_le_of_gt hlt) ((hp y x).2 hxy)
    · exact fun hn => le_of_not_gt (fun hlt => hn ((hp y x).1 hlt))
  have he := low_slope _ N (by positivity : 0 ≤ 1/t)
    ((div_le_one ht').mpr (by linarith)) hc
  rw [show 1 / (2*t) = 1/t/2 by ring]
  rw [abs_le] at he ⊢
  constructor <;> linarith [count_complement P N]

theorem wedge_estimate {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) :
    |(#(lattice (wedge l u) N) : ℝ) - (H u - H l) * (N : ℝ)^2| ≤ 6 * (N : ℝ) := by
  classical
  let L := fun x y : ℕ => (y : ℝ) < l*x
  let U := fun x y : ℕ => (y : ℝ) ≤ u*x
  have he : (#(lattice (wedge l u) N) : ℝ) + #(lattice L N) = #(lattice U N) := by
    rw [count_rows, count_rows, count_rows, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases h : (y : ℝ) < l*x
    · have h' := h.le.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg x))
      simp [wedge, L, U, h, h', not_le.mpr h]
    · simp [wedge, L, U, h, le_of_not_gt h]
  have hL := slope_estimate L N hl (fun _ _ => ⟨id, le_of_lt⟩)
  have hU := slope_estimate U N (hl.trans hu) (fun _ _ => ⟨le_of_lt, id⟩)
  rw [abs_le] at hL hU ⊢
  constructor <;> linarith

theorem wedge_homogeneous (l u : ℝ) : Homogeneous (wedge l u) := by
  intro d hd x y
  unfold wedge
  have hd' : 0 < (d : ℝ) := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, mul_left_comm l, mul_left_comm u,
    mul_le_mul_iff_right₀ hd', mul_le_mul_iff_right₀ hd']

theorem wedge_discrepancy {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) :
    |(#(primitive (wedge l u) N) : ℝ) - (H u - H l) * total N| ≤
      6 * (N : ℝ) * (1 + Real.log N) :=
  discrepancy _ N (wedge_homogeneous l u) _ 6 (by norm_num) (fun n => wedge_estimate n hl hu)

theorem ratio_of_discrepancy (f : ℕ → ℝ) (v C : ℝ)
    (he : ∀ n : ℕ, 1 ≤ n → |f n - v * total n| ≤ C * n * (1 + Real.log n)) :
    Tendsto (fun n => f n / total n) atTop (𝓝 v) := by
  have ha : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => 4 * C * (1 / (n : ℝ) + Real.log n / n)) atTop (𝓝 0) := by
    simpa using (ha.add hb).const_mul (4*C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  have ht := total_lower n hn
  have ht' : 0 < total n := lt_of_lt_of_le (by positivity : 0 < (n : ℝ)^2 / 4) ht
  rw [Real.norm_eq_abs, div_sub' ht'.ne', mul_comm (total n) v, abs_div, abs_of_pos ht']
  calc
    _ ≤ (C * n * (1 + Real.log n)) / ((n : ℝ)^2 / 4) :=
      div_le_div₀ ((abs_nonneg _).trans (he n hn)) (he n hn) (by positivity) ht
    _ = _ := by field_simp

/-- Closed wedge in the positive integer square. The slopes may be any ordered
nonnegative real numbers, including the rational slopes arising in gluing. -/
theorem wedge_frequency {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) :
    Tendsto (fun n => (#(primitive (wedge l u) n) : ℝ) / total n) atTop
      (𝓝 (H u - H l)) :=
  ratio_of_discrepancy _ _ 6 (fun n _ => wedge_discrepancy n hl hu)

#print axioms Gluing.wedge_discrepancy
#print axioms Gluing.total_lower
#print axioms Gluing.wedge_frequency

/-- The gluing parameters use positive coordinates strictly below N.
The inequalities here are over naturals, with no division or rounding. -/
theorem gluing_wedge_frequency (a b c d : ℕ) (ha : 0 < a) (hab : a ≤ b) (hcd : c ≤ d) :
    Tendsto (fun N : ℕ =>
      (#(primitive (fun x y => c*x ≤ b*y ∧ a*y ≤ d*x) (N-1)) : ℝ) / total (N-1))
      atTop (𝓝 (H ((d : ℝ)/a) - H ((c : ℝ)/b))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hu : (c : ℝ)/b ≤ (d : ℝ)/a :=
    div_le_div₀ (by positivity) (by exact_mod_cast hcd) (by positivity) (by exact_mod_cast hab)
  have e : (fun x y : ℕ => c*x ≤ b*y ∧ a*y ≤ d*x) = wedge ((c : ℝ)/b) ((d : ℝ)/a) := by
    funext x y
    apply propext
    unfold wedge
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (b : ℝ)),
      le_div_iff₀ (by positivity : 0 < (a : ℝ)), mul_comm (y : ℝ) (b : ℝ),
      mul_comm (y : ℝ) (a : ℝ)]
    exact_mod_cast Iff.rfl
  rw [e]
  exact (wedge_frequency (by positivity) hu).comp (tendsto_sub_atTop_nat 1)

#print axioms Gluing.gluing_wedge_frequency

end Gluing
