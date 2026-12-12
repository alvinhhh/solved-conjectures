import Wedge

/-!
Primitive wedge counts with prescribed coordinate divisors. In each term
of Möbius inversion the two grid spacings may be different. Counting the
error relative to the exact rectangle size gives a uniform harmonic bound.
-/

open Finset Filter Topology

noncomputable section

namespace Gluing

def scaled (g h : ℕ) (P : ℕ → ℕ → Prop) (x y : ℕ) := g ∣ x ∧ h ∣ y ∧ P x y

def scaledTotal (g h n : ℕ) : ℝ := #(primitive (scaled g h allPoints) n)

variable {g h N d : ℕ} {P : ℕ → ℕ → Prop}

open Classical in
private theorem rect_count (hg : 0 < g) (hh : 0 < h) (P : ℕ → ℕ → Prop) (N : ℕ) :
    (#(lattice (scaled g h P) N) : ℝ) =
      ∑ x ∈ Icc 1 (N/g), ∑ y ∈ Icc 1 (N/h), if P (g*x) (h*y) then (1 : ℝ) else 0 := by
  classical
  let R := Icc 1 (N/g) ×ˢ Icc 1 (N/h)
  have e : #(R.filter (fun z => P (g*z.1) (h*z.2))) = #(lattice (scaled g h P) N) := by
    apply card_bij (fun z _ => (g*z.1, h*z.2))
    · rintro ⟨x,y⟩ hz
      simp only [R, mem_filter, mem_product, mem_Icc] at hz
      obtain ⟨⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩,hp⟩ := hz
      exact (mem_lattice ..).mpr ⟨⟨Nat.mul_pos hg hx, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg).mp hx'⟩,⟨Nat.mul_pos hh hy, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hh).mp hy'⟩,dvd_mul_right ..,dvd_mul_right ..,hp⟩
    · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg (congrArg Prod.fst he))
        (Nat.eq_of_mul_eq_mul_left hh (congrArg Prod.snd he))
    · rintro ⟨x,y⟩ hz
      obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨u,rfl⟩,⟨v,rfl⟩,hp⟩ := (mem_lattice ..).mp hz
      refine ⟨(u,v), ?_, rfl⟩
      simp only [R, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨?_,(Nat.le_div_iff_mul_le hg).mpr (by rwa [mul_comm])⟩,
        ⟨?_,(Nat.le_div_iff_mul_le hh).mpr (by rwa [mul_comm])⟩⟩,hp⟩
      · by_contra! hu
        simp [show u = 0 by omega] at hx
      · by_contra! hv
        simp [show v = 0 by omega] at hy
  rw [← e, ← sum_boole, sum_product]

private theorem rect_total (hg : 0 < g) (hh : 0 < h) (N : ℕ) :
    (#(lattice (scaled g h allPoints) N) : ℝ) =
      ((N/g : ℕ) : ℝ) * ((N/h : ℕ) : ℝ) := by
  rw [rect_count hg hh]
  simp [allPoints, Nat.card_Icc]

private def Sloped (t : ℝ) (P : ℕ → ℕ → Prop) :=
  ∀ x y : ℕ, ((y : ℝ) < t * x → P x y) ∧ (P x y → (y : ℝ) ≤ t * x)

private theorem scaled_column (p : ℕ → Prop) [DecidablePred p] (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r < k + 1)
    (hp : ∀ y : ℕ, ((y : ℝ) < r → p y) ∧ (p y → (y : ℝ) ≤ r)) :
    |(#((Icc 1 k).filter p) : ℝ) - r| ≤ 2 := by
  have hU : (Icc 1 k).filter p ⊆ Icc 1 ⌊r⌋₊ := by
    intro y hy
    obtain ⟨hy, hpy⟩ := mem_filter.mp hy
    exact mem_Icc.mpr ⟨(mem_Icc.mp hy).1, Nat.le_floor ((hp y).2 hpy)⟩
  have hL : Icc 1 (⌊r⌋₊ - 1) ⊆ (Icc 1 k).filter p := by
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_Icc.mp hy
    have hlt : (y : ℝ) < r := lt_of_lt_of_le
      (by exact_mod_cast (show y < ⌊r⌋₊ by omega)) (Nat.floor_le hr)
    have hyk : y < k+1 := by exact_mod_cast hlt.trans hr'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,by omega⟩, (hp y).1 hlt⟩
  have hu := card_le_card hU
  have hl := card_le_card hL
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hu hl
  have hlo : ⌊r⌋₊ ≤ #((Icc 1 k).filter p) + 1 := by omega
  have hlo' : (⌊r⌋₊ : ℝ) ≤ (#((Icc 1 k).filter p) : ℝ) + 1 := by exact_mod_cast hlo
  have hup : (#((Icc 1 k).filter p) : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast hu
  rw [abs_le]
  constructor <;> linarith [Nat.lt_floor_add_one r, Nat.floor_le hr]

private theorem linear_sum (n : ℕ) (t : ℝ) :
    (∑ x ∈ Icc 1 n, t * (x : ℝ)) = t * n * (n+1 : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), ih, Nat.cast_succ]
    ring

private theorem quotient_le (N : ℕ) (hg : 0 < g) :
    ((N/g : ℕ) : ℝ) ≤ (N : ℝ) / g := by
  rw [le_div_iff₀ (by positivity : 0 < (g : ℝ))]
  exact_mod_cast Nat.div_mul_le_self N g

private theorem quotient_lt (N : ℕ) (hg : 0 < g) :
    (N : ℝ) / g < ((N/g : ℕ) : ℝ) + 1 := by
  rw [div_lt_iff₀ (by positivity : 0 < (g : ℝ)), mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ N hg

/-- With horizontal and vertical spacings at least d, the number of columns
and the scaled horizontal span are both at most N/d. The ceiling error in
the triangular sum is therefore linear in N/d even for unequal spacings. -/
private theorem scaled_low (hd : 0 < d) (hg : d ≤ g) (hh : d ≤ h)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : Sloped t P) :
    |(#(lattice (scaled g h P) N) : ℝ) -
      t/2 * #(lattice (scaled g h allPoints) N)| ≤ 3 * ((N : ℝ) / d) := by
  classical
  have hg' := lt_of_lt_of_le hd hg
  have hh' := lt_of_lt_of_le hd hh
  let m := N/g
  let k := N/h
  let a := (g : ℝ)/h
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : (m : ℝ) ≤ (N : ℝ)/d :=
    (quotient_le N hg').trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by exact_mod_cast hg))
  have ham : a * m ≤ (N : ℝ)/h := by
    rw [show a = (g : ℝ)/h from rfl, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_div_le N g) (by positivity)
  have hmak := ham.trans (quotient_lt N hh').le
  have hak : (k : ℝ) ≤ a * (m + 1 : ℝ) := by
    refine (quotient_le N hh').trans ?_
    rw [show a = (g : ℝ)/h from rfl, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.lt_mul_div_succ N hg').le)
      (by positivity)
  have hc : |(#(lattice (scaled g h P) N) : ℝ) -
      t*a * m * (m+1 : ℝ) / 2| ≤ 2 * m := by
    rw [rect_count hg' hh', ← linear_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _x ∈ Icc 1 m, (2 : ℝ) := by
        apply sum_le_sum
        intro x hx
        rw [sum_boole]
        apply scaled_column _ _ _ (by positivity)
        · have hx' : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hx).2
          rw [mul_assoc]
          exact lt_of_le_of_lt ((mul_le_of_le_one_left (by positivity) ht').trans
            ((mul_le_mul_of_nonneg_left hx' ha).trans ham)) (quotient_lt N hh')
        · intro y
          rw [show t*a*x = (t * (↑(g*x) : ℝ))/h by unfold a; push_cast; ring,
            lt_div_iff₀ (by positivity : 0 < (h : ℝ)),
            le_div_iff₀ (by positivity : 0 < (h : ℝ)), mul_comm (y : ℝ)]
          simpa only [Nat.cast_mul] using hp (g*x) (h*y)
      _ = _ := by simp [Nat.card_Icc, mul_comm]
  have hm' : a * m ≤ (N : ℝ)/d := ham.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hh))
  have hz : 0 ≤ t*m := by positivity
  have hL := mul_le_mul_of_nonneg_left hak hz
  have hU := mul_le_mul_of_nonneg_left hmak hz
  have ht1 := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) m) ht'
  have ht2 := mul_le_of_le_one_left (by positivity : 0 ≤ a * m) ht'
  rw [rect_total hg' hh']
  change |(#(lattice (scaled g h P) N) : ℝ) - t/2 * ((m : ℝ) * k)| ≤ _
  rw [abs_le] at hc ⊢
  constructor <;> linarith

private theorem scaled_slope (hd : 0 < d) (hg : d ≤ g) (hh : d ≤ h)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (hp : Sloped t P) :
    |(#(lattice (scaled g h P) N) : ℝ) -
      H t * #(lattice (scaled g h allPoints) N)| ≤ 3 * ((N : ℝ)/d) := by
  classical
  unfold H
  split_ifs with h1
  · exact scaled_low hd hg hh N ht h1 hp
  have ht' : 0 < t := by linarith
  have hc : Sloped (1/t) (fun x y => ¬ P y x) := by
    intro x y
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ ht', le_div_iff₀ ht', mul_comm (y : ℝ)]
    constructor
    · exact fun hlt hxy => (not_le_of_gt hlt) ((hp y x).2 hxy)
    · exact fun hn => le_of_not_gt (fun hlt => hn ((hp y x).1 hlt))
  have he := scaled_low hd hh hg N (by positivity : 0 ≤ 1/t)
    ((div_le_one ht').mpr (by linarith)) hc
  have hg' := lt_of_lt_of_le hd hg
  have hh' := lt_of_lt_of_le hd hh
  have hs : (#(lattice (scaled g h P) N) : ℝ) +
      #(lattice (scaled h g (fun x y => ¬ P y x)) N) =
      #(lattice (scaled g h allPoints) N) := by
    rw [rect_count hg' hh', rect_count hh' hg', rect_count hg' hh']
    conv_lhs =>
      rhs
      rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases he' : P (g*x) (h*y) <;> simp [he', allPoints]
  have hf : (#(lattice (scaled h g allPoints) N) : ℝ) =
      #(lattice (scaled g h allPoints) N) := by
    rw [rect_total hg' hh', rect_total hh' hg', mul_comm]
  rw [hf, abs_le] at he
  rw [show 1 / (2*t) = 1/t/2 by ring, abs_le]
  constructor <;> linarith

private theorem scaled_lattice_estimate (hd : 0 < d) (hg : d ≤ g) (hh : d ≤ h)
    (N : ℕ) {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) :
    |(#(lattice (scaled g h (wedge l u)) N) : ℝ) -
      (H u - H l) * #(lattice (scaled g h allPoints) N)| ≤ 6 * ((N : ℝ)/d) := by
  classical
  let L := fun x y : ℕ => (y : ℝ) < l*x
  let U := fun x y : ℕ => (y : ℝ) ≤ u*x
  have hg' := lt_of_lt_of_le hd hg
  have hh' := lt_of_lt_of_le hd hh
  have he : (#(lattice (scaled g h (wedge l u)) N) : ℝ) +
      #(lattice (scaled g h L) N) = #(lattice (scaled g h U) N) := by
    rw [rect_count hg' hh', rect_count hg' hh', rect_count hg' hh', ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases hlt : ((h*y : ℕ) : ℝ) < l*(↑(g*x) : ℝ)
    · have h' := hlt.le.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (g*x)))
      simp only [wedge, L, U, hlt, h', not_le.mpr hlt, false_and, ite_false, ite_true, zero_add]
    · simp only [wedge, L, U, hlt, le_of_not_gt hlt, true_and, ite_false, add_zero]
  have hL := scaled_slope hd hg hh N hl (P := L) (fun _ _ => ⟨id, le_of_lt⟩)
  have hU := scaled_slope hd hg hh N (hl.trans hu) (P := U) (fun _ _ => ⟨le_of_lt, id⟩)
  rw [abs_le] at hL hU ⊢
  constructor <;> linarith

open ArithmeticFunction

private theorem scaled_indicator (N : ℕ) (x y : ℕ) (hx : 1 ≤ x) (hx' : x ≤ N) :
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

theorem scaled_primitive_inversion (g h : ℕ) (P : ℕ → ℕ → Prop) (N : ℕ) :
    (#(primitive (scaled g h P) N) : ℝ) =
      ∑ d ∈ Icc 1 N, (moebius d : ℝ) *
        #(lattice (scaled (g.lcm d) (h.lcm d) P) N) := by
  have hc : ∀ (s : Finset (ℕ × ℕ)), (#s : ℝ) = ∑ _z ∈ s, (1 : ℝ) := by simp
  rw [hc, primitive, sum_filter]
  trans ∑ z ∈ lattice (scaled g h P) N, ∑ d ∈ Icc 1 N,
    if d ∣ Nat.gcd z.1 z.2 then (moebius d : ℝ) else 0
  · apply sum_congr rfl
    rintro ⟨x,y⟩ hz
    exact (scaled_indicator N x y ((mem_lattice ..).mp hz).1.1
      ((mem_lattice ..).mp hz).1.2).symm
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  have he : (lattice (scaled g h P) N).filter (fun z => d ∣ Nat.gcd z.1 z.2) =
      lattice (scaled (g.lcm d) (h.lcm d) P) N := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_lattice, scaled, Nat.dvd_gcd_iff, Nat.lcm_dvd_iff]
    exact ⟨fun ⟨⟨a,b,c,e,f⟩,i,j⟩ => ⟨a,b,⟨c,i⟩,⟨e,j⟩,f⟩,
      fun ⟨a,b,⟨c,i⟩,⟨e,j⟩,f⟩ => ⟨⟨a,b,c,e,f⟩,i,j⟩⟩
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_comm]

theorem scaled_wedge_discrepancy (hg : 0 < g) (hh : 0 < h)
    (N : ℕ) {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) :
    |(#(primitive (scaled g h (wedge l u)) N) : ℝ) - (H u - H l) * scaledTotal g h N| ≤
      6 * (N : ℝ) * (1 + Real.log N) := by
  rw [scaled_primitive_inversion, scaledTotal, scaled_primitive_inversion,
    Finset.mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N)
    (by positivity : 0 ≤ 6 * (N : ℝ)))
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  have hb : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  rw [mul_left_comm (H u - H l), ← mul_sub, abs_mul, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ ≤ 1 * (6 * ((N : ℝ)/d)) :=
      mul_le_mul hb (scaled_lattice_estimate (mem_Icc.mp hd).1
        (Nat.le_lcm_right d hg) (Nat.le_lcm_right d hh) N hl hu) (abs_nonneg _) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-! Lower bounds by introducing prime factors one at a time. -/

private theorem mem_grid {x y : ℕ} :
    (x,y) ∈ primitive (scaled g h allPoints) N ↔
    (1 ≤ x ∧ x ≤ N) ∧ (1 ≤ y ∧ y ≤ N) ∧ g ∣ x ∧ h ∣ y ∧ x.Coprime y := by
  simp [primitive, scaled, allPoints, and_assoc]

private theorem scaled_swap (g h N : ℕ) : scaledTotal g h N = scaledTotal h g N := by
  unfold scaledTotal
  congr 1
  apply card_bij (fun z _ => (z.2,z.1))
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy,hg,hh,hc⟩ := mem_grid.mp hz
    exact mem_grid.mpr ⟨hy,hx,hh,hg,hc.symm⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy,hg,hh,hc⟩ := mem_grid.mp hz
    exact ⟨(y,x), mem_grid.mpr ⟨hy,hx,hh,hg,hc.symm⟩,rfl⟩

private theorem count_shift {p t M : ℕ} (hp : p.Prime) (ht : h ∣ t) (ht' : t ≤ h)
    (hM : (p+h+1)*N ≤ M) (S : Finset (ℕ × ℕ))
    (hs : S ⊆ primitive (scaled g h allPoints) N)
    (hs' : ∀ x y : ℕ, (x,y) ∈ S → ¬ p ∣ y + t*x) :
    #S ≤ #(primitive (scaled (p*g) h allPoints) M) := by
  apply card_le_card_of_injOn (fun z => (p*z.1,z.2+t*z.1))
  · rintro ⟨x,y⟩ hz
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hg,hh,hc⟩ := mem_grid.mp (hs hz)
    have hpx : p*x ≤ M := (Nat.mul_le_mul (by omega : p ≤ p+h+1) hx').trans hM
    have hty : y + t*x ≤ M := by
      refine le_trans (Nat.add_le_add hy' (Nat.mul_le_mul ht' hx')) ?_
      rw [Nat.add_comm N, ← Nat.succ_mul]
      exact (Nat.mul_le_mul_right N (by omega : h+1 ≤ p+h+1)).trans hM
    exact mem_grid.mpr ⟨⟨Nat.mul_pos hp.pos hx,hpx⟩,
      ⟨by exact hy.trans (Nat.le_add_right ..),hty⟩,Nat.mul_dvd_mul_left p hg,
      dvd_add hh (dvd_mul_of_dvd_left ht _),Nat.coprime_mul_iff_left.mpr
        ⟨hp.coprime_iff_not_dvd.mpr (hs' x y hz),(Nat.coprime_add_mul_right_right ..).mpr hc⟩⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ he
    have hx : x = u := Nat.eq_of_mul_eq_mul_left hp.pos (congrArg Prod.fst he)
    subst u
    exact Prod.ext rfl (Nat.add_right_cancel (congrArg Prod.snd he : y+t*x = v+t*x))

/-- When p divides y, replacing y by y + h*x keeps it divisible by h
and makes it coprime to p. Each of the two cases gives an injection. -/
private theorem scaled_step {p M : ℕ} (hp : p.Prime) (hc : p.Coprime h)
    (hM : (p+h+1)*N ≤ M) :
    scaledTotal g h N ≤ 2 * scaledTotal (p*g) h M := by
  let S := primitive (scaled g h allPoints) N
  let A := fun z : ℕ × ℕ => p ∣ z.2
  have h₁ : #(S.filter A) ≤ #(primitive (scaled (p*g) h allPoints) M) := by
    apply count_shift hp (dvd_refl h) le_rfl hM _ (filter_subset ..)
    intro x y hxy
    obtain ⟨hz,hpy⟩ := mem_filter.mp hxy
    have hcop := (mem_grid.mp hz).2.2.2.2
    intro he
    have hpr := hp.dvd_mul.mp ((Nat.dvd_add_iff_right (show p ∣ y from hpy)).mpr he)
    exact hpr.elim (hp.coprime_iff_not_dvd.mp hc)
      (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpy hcop.symm))
  have h₂ : #(S.filter (fun z => ¬ A z)) ≤ #(primitive (scaled (p*g) h allPoints) M) := by
    apply count_shift hp (dvd_zero h) (Nat.zero_le h) hM _ (filter_subset ..)
    intro x y hxy
    simpa only [zero_mul, add_zero] using (show ¬p ∣ y from (mem_filter.mp hxy).2)
  have h₃ := Nat.add_le_add h₁ h₂
  rw [card_filter_add_card_filter_not A, ← two_mul] at h₃
  unfold scaledTotal
  exact_mod_cast h₃

/-- A single integer K bounds both the required dilation and the loss
in the count. This form is stable under adjoining another prime factor. -/
private def LargeGrid (g h : ℕ) :=
  ∃ K : ℕ, 0 < K ∧ ∀ n N : ℕ, 1 ≤ n → K*n ≤ N →
    (n : ℝ)^2 ≤ (K : ℝ) * scaledTotal g h N

private theorem large_one : LargeGrid 1 1 := by
  refine ⟨4, by decide, ?_⟩
  intro n N hn hN
  have hnN : n ≤ N := by omega
  have he : scaled 1 1 allPoints = allPoints := by
    funext x y
    simp [scaled]
  rw [scaledTotal, he]
  change (n : ℝ)^2 ≤ (↑(4 : ℕ) : ℝ) * total N
  norm_num
  have he' : (n : ℝ)^2 ≤ (N : ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hnN 2
  linarith [total_lower N (hn.trans hnN)]

private theorem large_extend (base : LargeGrid 1 h) (hg : 0 < g) (hc : g.Coprime h) :
    LargeGrid g h := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases he : g = 1
    · exact he.symm ▸ base
    let p := g.minFac
    have hp : Nat.Prime p := Nat.minFac_prime he
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hp' : p * (g / p) = g := Nat.mul_div_cancel' hpg
    have hd : g / p ∣ g := ⟨p, by rw [mul_comm, hp']⟩
    have hk := ih (g / p) (Nat.div_lt_self hg hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hg hpg) hp.pos) (Nat.Coprime.of_dvd_left hd hc)
    obtain ⟨K,hK,hk⟩ := hk
    refine ⟨(p+h+1)*K, by positivity, ?_⟩
    intro n N hn hN
    rw [mul_assoc] at hN
    have hs := scaled_step (g := g/p) hp (Nat.Coprime.of_dvd_left hpg hc) hN
    rw [hp'] at hs
    calc
      _ ≤ (K : ℝ) * scaledTotal (g/p) h (K*n) := hk n _ hn le_rfl
      _ ≤ (K : ℝ) * (2 * scaledTotal g h N) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = ((2 : ℕ)*K : ℕ) * scaledTotal g h N := by push_cast; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by unfold scaledTotal; positivity)
        have := hp.one_lt
        exact_mod_cast Nat.mul_le_mul_right K (by omega : 2 ≤ p+h+1)

private theorem large_grid (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h) :
    LargeGrid g h := by
  apply large_extend _ hg hc
  obtain ⟨K,hK,hk⟩ := large_extend large_one hh (Nat.coprime_one_right _)
  exact ⟨K,hK,fun n N hn hN => by rw [scaled_swap]; exact hk n N hn hN⟩

theorem scaledTotal_lower (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ)^2 / K ≤ scaledTotal g h n := by
  obtain ⟨K,hK,hk⟩ := large_grid hg hh hc
  refine ⟨(2 * (K : ℝ))^2 * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop K] with n hn
  have hq : 1 ≤ n/K := Nat.div_pos hn hK
  have hb := hk (n/K) n hq (Nat.mul_div_le ..)
  have hq' : n ≤ 2 * K * (n/K) := calc
    n ≤ K * (n/K + 1) := (Nat.lt_mul_div_succ n hK).le
    _ ≤ K * (2 * (n/K)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hq'' : (n : ℝ) ≤ 2 * K * ((n/K : ℕ) : ℝ) := by exact_mod_cast hq'
  rw [div_le_iff₀ (by positivity : 0 < (2 * (K : ℝ))^2 * K)]
  calc
    _ ≤ (2 * (K : ℝ) * ((n/K : ℕ) : ℝ))^2 := pow_le_pow_left₀ (by positivity) hq'' _
    _ = (2 * (K : ℝ))^2 * ((n/K : ℕ) : ℝ)^2 := mul_pow ..
    _ ≤ (2 * (K : ℝ))^2 * ((K : ℝ) * scaledTotal g h n) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem scaled_ratio_of_discrepancy (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h)
    (f : ℕ → ℝ) (v C : ℝ)
    (he : ∀ n : ℕ, 1 ≤ n → |f n - v * scaledTotal g h n| ≤ C * n * (1 + Real.log n)) :
    Tendsto (fun n => f n / scaledTotal g h n) atTop (𝓝 v) := by
  obtain ⟨K,hK,hk⟩ := scaledTotal_lower hg hh hc
  have ha : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => K * C * (1 / (n : ℝ) + Real.log n / n)) atTop (𝓝 0) := by
    simpa using (ha.add hb).const_mul (K*C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1, hk] with n hn hlow
  have hn' : 0 < (n : ℝ) := by positivity
  have ht' : 0 < scaledTotal g h n := lt_of_lt_of_le (by positivity : 0 < (n : ℝ)^2 / K) hlow
  rw [Real.norm_eq_abs, div_sub' ht'.ne', mul_comm (scaledTotal g h n) v, abs_div, abs_of_pos ht']
  calc
    _ ≤ (C * n * (1 + Real.log n)) / ((n : ℝ)^2 / K) :=
      div_le_div₀ ((abs_nonneg _).trans (he n hn)) (he n hn) (by positivity) hlow
    _ = _ := by field_simp

theorem scaled_wedge_frequency (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h)
    {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) :
    Tendsto (fun n => (#(primitive (scaled g h (wedge l u)) n) : ℝ) / scaledTotal g h n)
      atTop (𝓝 (H u - H l)) :=
  scaled_ratio_of_discrepancy hg hh hc _ _ 6 (fun n _ => scaled_wedge_discrepancy hg hh n hl hu)

theorem scaled_gluing_wedge_frequency (hg : 0 < g) (hh : 0 < h) (hc : g.Coprime h)
    (a b c d : ℕ) (ha : 0 < a) (hab : a ≤ b) (hcd : c ≤ d) :
    Tendsto (fun N : ℕ =>
      (#(primitive (scaled g h (fun x y => c*x ≤ b*y ∧ a*y ≤ d*x)) (N-1)) : ℝ) /
        scaledTotal g h (N-1))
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
  exact (scaled_wedge_frequency hg hh hc (by positivity) hu).comp (tendsto_sub_atTop_nat 1)

#print axioms Gluing.scaled_primitive_inversion
#print axioms Gluing.scaled_wedge_discrepancy
#print axioms Gluing.scaledTotal_lower
#print axioms Gluing.scaled_ratio_of_discrepancy
#print axioms Gluing.scaled_wedge_frequency
#print axioms Gluing.scaled_gluing_wedge_frequency

end Gluing
