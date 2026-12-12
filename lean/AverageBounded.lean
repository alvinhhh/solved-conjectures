import AverageUpper
import AverageDesign
import AverageTransition

/-! Uniform lower bound in the bounded transition region. -/
noncomputable section
namespace Transport.Average
open Filter

private def loadMix (k x : ℝ) := x / (k*(k-1)) + (1-x) / (k*(k+1))
private def gainMix (k x : ℝ) := x / k + (1-x) / (k+1)

private theorem load_formula {k : ℝ} (hk : 1 < k) (x : ℝ) :
    loadMix k x = (k-1+2*x) / (k*(k-1)*(k+1)) := by
  have hk₀ : 0 < k := by linarith
  have hk₁ := sub_pos.mpr hk
  unfold loadMix
  field_simp
  ring

private theorem gain_formula {k : ℝ} (hk : 1 < k) (x : ℝ) :
    gainMix k x = (k+x) / (k*(k+1)) := by
  have hk₀ : 0 < k := by linarith
  unfold gainMix
  field_simp
  ring

/-- Interpolate the two adjacent block sizes along a minimizing line. -/
private theorem interpolate {k S n : ℝ} (hk : 1 < k) (hs : 0 < S)
    (hl : k*(k-1)*n ≤ S) (hu : S ≤ k*(k+1)*n) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ S * loadMix k x = n ∧
      S * gainMix k x = (k-1)*n/2 + S/(2*k) := by
  have hk₀ : 0 < k := by linarith
  have hk₁ := sub_pos.mpr hk
  let x := (k-1)*(k*(k+1)*n-S)/(2*S)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hk₁.le (sub_nonneg.mpr hu)) (by positivity)
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2*S)).mpr
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ k+1)]
  · rw [load_formula hk]
    dsimp [x]
    field_simp
    ring
  · rw [gain_formula hk]
    dsimp [x]
    field_simp
    ring

/-- Rounding down preserves the load constraint and costs at most a δ fraction. -/
private theorem round_mix {k x δ : ℝ} {q : ℕ} (hk : 1 < k) (hx : 0 ≤ x)
    (hx' : x ≤ 1) (hδ : 0 < δ) (hq : 0 < (q:ℝ)) (hdq : 1 ≤ δ*q) :
    ∃ t : ℕ, t ≤ q ∧ loadMix k (t/q) ≤ loadMix k x ∧
      (1-δ) * gainMix k x ≤ gainMix k (t/q) := by
  let t := ⌊x*q⌋₊
  have ht : t ≤ q := Nat.floor_le_of_le (mul_le_of_le_one_left hq.le hx')
  have hy : (t:ℝ)/q ≤ x := (div_le_iff₀ hq).mpr (Nat.floor_le (by positivity))
  have hy' : x-δ ≤ (t:ℝ)/q := by
    apply (le_div_iff₀ hq).mpr
    dsimp [t]
    linarith only [hdq, Nat.lt_floor_add_one (x*q)]
  have hk₀ : 0 < k := by linarith
  have hk₁ := sub_pos.mpr hk
  refine ⟨t, ht, ?_, ?_⟩
  · rw [load_formula hk, load_formula hk]
    exact div_le_div_of_nonneg_right (by linarith only [hy]) (by positivity)
  · rw [gain_formula hk, gain_formula hk, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hy', mul_le_mul_of_nonneg_left (by linarith : 1 ≤ k+x) hδ.le]


private theorem loss_bound {m L q u v δ ε : ℝ}
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hu : 0 ≤ u)
    (hd : δ ≤ 1) (he : 5*δ ≤ ε)
    (ha : (1-δ)*m ≤ L*q) (hl : 1 ≤ δ*L) (hv : (1-δ)*u ≤ v) :
    (1-ε) * (m*(m-1)*u) ≤ (1-δ)*q^2*L*(L-1)*v := by
  have hm₀ : 0 ≤ m := by linarith
  have hl₀ : 0 ≤ L := by linarith
  have hd₀ := sub_nonneg.mpr hd
  have hpow : 1-ε ≤ (1-δ)^5 := by
    have H := one_add_mul_le_pow (show -2 ≤ -δ by linarith) 5
    norm_num at H
    rw [sub_eq_add_neg]
    linarith only [he, H]
  have hl' : (1-δ)*L ≤ L-1 := by linarith
  calc
    _ ≤ (1-δ)^5 * (m*(m-1)*u) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (mul_nonneg hm₀ (sub_nonneg.mpr hm)) hu)
    _ ≤ (1-δ)^5 * (m*m*u) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hm₀) hu)
        (by positivity)
    _ = (1-δ)*((1-δ)*m)^2*((1-δ)*((1-δ)*u)) := by ring
    _ ≤ (1-δ)*(L*q)^2*((1-δ)*v) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ha 2) hd₀)
        (mul_le_mul_of_nonneg_left hv hd₀) (by positivity) (by positivity)
    _ = (1-δ)*q^2*L*((1-δ)*L)*v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl' (by positivity)) ((mul_nonneg hd₀ hu).trans hv)

private theorem choose_q {L T m : ℕ} {δ : ℝ} (hL : 1 ≤ L)
    (hm : L + 2*T ≤ m) (hd₀ : 0 ≤ δ) (hd : δ ≤ 1/2)
    (hlarge : ((L * L.factorial + 2*T + L : ℕ) : ℝ) ≤ δ*m) :
    ∃ q : ℕ, 0 < q ∧ L.factorial ∣ q - 1 ∧ L*q + 2*T ≤ m ∧
      (1-δ)*(m:ℝ) ≤ L*q ∧ 1 ≤ δ*q := by
  let b := L * L.factorial
  let q := L.factorial * ((m - (L + 2*T)) / b) + 1
  have hb : 0 < b := Nat.mul_pos hL L.factorial_pos
  have hnear : L*q + 2*T ≤ m ∧ m ≤ L*q + 2*T + b := by
    dsimp only [q]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have H := Nat.mod_add_div (m - (L + 2*T)) b
    have H' := Nat.mod_lt (m - (L + 2*T)) hb
    change b * ((m - (L + 2*T)) / b) + L + 2*T ≤ m ∧
      m ≤ b * ((m - (L + 2*T)) / b) + L + 2*T + b
    omega
  refine ⟨q, Nat.succ_pos _, ?_, hnear.1, ?_⟩
  · unfold q
    rw [Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  have hgap : (m:ℝ) ≤ L*(q:ℝ) + 2*T + b := by exact_mod_cast hnear.2
  change ((b + 2*T + L : ℕ) : ℝ) ≤ δ*m at hlarge
  push_cast at hlarge
  have hhalf : δ*m ≤ (m:ℝ)/2 := by
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) m)]
  have hl : (L:ℝ) ≤ b := by exact_mod_cast Nat.le_mul_of_pos_right L L.factorial_pos
  have hL₀ : 0 < (L:ℝ) := by exact_mod_cast hL
  have ha : (1-δ)*(m:ℝ) ≤ L*q := by linarith only [hgap, hlarge, hL₀]
  refine ⟨ha, ?_⟩
  have hmq : (m:ℝ)/2 ≤ L*q := by linarith only [ha, hhalf]
  apply le_of_mul_le_mul_left _ hL₀
  linarith only [mul_le_mul_of_nonneg_left hmq hd₀, hlarge, hl, Nat.cast_nonneg (α := ℝ) T]

private theorem choose_line {m n T : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hlo : 2*n ≤ m*(m-1)) (hhi : m*(m-1) ≤ T*n) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ T ∧ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧
      (m:ℝ)*(m-1)*loadMix k x = n ∧ U m n = (m:ℝ)*(m-1)*gainMix k x := by
  have hn : 0 < n := by omega
  obtain ⟨hc, hl, hu⟩ := cut_spec m hn
  have H : ∃ k : ℕ, 2 ≤ k ∧ k*(k-1)*n ≤ m*(m-1) ∧ m*(m-1) ≤ k*(k+1)*n := by
    by_cases hk : 2 ≤ cut m n
    · exact ⟨_, hk, hl, hu⟩
    · rw [show cut m n = 1 by omega] at hu
      refine ⟨2, le_rfl, by simpa using hlo, ?_⟩
      exact hu.trans (Nat.mul_le_mul_right n (by decide))
  obtain ⟨k, hk, hk₁, hk₂⟩ := H
  have hkt := Nat.le_of_mul_le_mul_right (hk₁.trans hhi) hn
  have hk' : 1 ≤ k := by omega
  have hm' : 1 ≤ m := by omega
  have hm₁ : 1 < (m:ℝ) := by exact_mod_cast hm
  have hr : 1 < (k:ℝ) := by exact_mod_cast hk
  have hl' : (k:ℝ)*(k-1)*n ≤ (m:ℝ)*(m-1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm', ← Nat.cast_sub hk']
    exact_mod_cast hk₁
  have hu' : (m:ℝ)*(m-1) ≤ (k:ℝ)*(k+1)*n := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm']
    exact_mod_cast hk₂
  obtain ⟨x, hx, hx', hload, hgain⟩ :=
    interpolate hr (mul_pos (by linarith) (sub_pos.mpr hm₁)) hl' hu'
  refine ⟨k, hk, (Nat.le_mul_of_pos_right k (by omega : 0 < k-1)).trans hkt,
    x, hx, hx', hload, ?_⟩
  rw [U_eq_line hm' hn hk' hk₁ hk₂]
  exact hgain.symm

private theorem packings (T : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → k ≤ T →
      ∃ P : Finset (Finset (Fin L)), Packing k P ∧
        (1-δ) * L * ((L:ℝ)-1) ≤ (P.card:ℝ)*k*((k:ℝ)-1) := by
  induction T with
  | zero => exact Eventually.of_forall (by intros; omega)
  | succ T ih =>
    by_cases ht : 2 ≤ T+1
    · filter_upwards [ih, eventually_packing ht hd] with L hi hp k hk hkt
      rcases Nat.eq_or_lt_of_le hkt with rfl | h
      · exact hp
      · exact hi k hk (by omega)
    · exact Eventually.of_forall (by intros; omega)

private theorem reserve_bound {m n T L q : ℕ} (hm : 2 ≤ m)
    (hhi : m*(m-1) ≤ T*n) (ha : L*q + 2*T ≤ m) :
    (m:ℝ) ≤ ((m:ℝ)-L*q)*((n:ℝ)/m) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hu : (m:ℝ)*(m-1) ≤ T*(n:ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ m)]
    exact_mod_cast hhi
  have hr : 2*(T:ℝ) ≤ (m:ℝ)-L*q := by
    have h : (L:ℝ)*q + 2*T ≤ (m:ℝ) := by exact_mod_cast ha
    linarith only [h]
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < (m:ℝ))]
  linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) n),
    hu, mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) m)]

private theorem load_bound {m n L q k t : ℕ} {x : ℝ} (hm : 2 ≤ m)
    (hL : 1 ≤ L) (hq : 0 < q) (ha : L*q ≤ m) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hload : (m:ℝ)*(m-1)*loadMix k x = n)
    (hr : loadMix k (t/q) ≤ loadMix k x) (hk : 2 ≤ k) :
    ((L:ℝ)-1)*q*loadMix k (t/q) ≤ (n:ℝ)/m := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hL₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hk₁ : (1:ℝ) < k := by exact_mod_cast hk
  have ha' : (L:ℝ)*q ≤ m := by exact_mod_cast ha
  have hmx : 0 ≤ loadMix k x := by
    have h₁ := sub_pos.mpr hk₁
    have h₂ := sub_nonneg.mpr hx'
    unfold loadMix
    positivity
  calc
    _ ≤ ((L:ℝ)-1)*q*loadMix k x :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg (sub_nonneg.mpr hL₁) (by positivity))
    _ ≤ ((m:ℝ)-1)*loadMix k x :=
      mul_le_mul_of_nonneg_right (by linarith only [ha', hq₁]) hmx
    _ = _ := (eq_div_iff hm₀.ne').mpr (by linarith only [hload])

theorem bounded (T : ℕ) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n → 2*n ≤ m*(m-1) → m*(m-1) ≤ T*n →
    (1-ε)*U m n ≤ (D m n:ℝ) := by
  let δ := min (ε/5) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/2 := min_le_right _ _
  have he : 5*δ ≤ ε := by linarith only [show δ ≤ ε/5 from min_le_left _ _]
  obtain ⟨N, hN⟩ := exists_nat_gt (1/δ)
  obtain ⟨L, hl, hL, hp⟩ :=
    ((eventually_ge_atTop N).and ((eventually_ge_atTop 1).and (packings (T+1) hd))).exists
  have hdl : 1 ≤ δ*L := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hN.le.trans (by exact_mod_cast hl))
  obtain ⟨B, hB⟩ := exists_nat_gt (((L * L.factorial + 2*T + L : ℕ):ℝ) / δ)
  refine ⟨B + (L + 2*T), ?_⟩
  intro m n hm hmn hlo hhi
  have hm₂ : 2 ≤ m := by omega
  have hlarge : ((L * L.factorial + 2*T + L : ℕ):ℝ) ≤ δ*m := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp (hB.le.trans (Nat.cast_le.mpr (by omega : B ≤ m)))
  obtain ⟨q, hq, hmod, ha, hcore, hdq⟩ := choose_q hL (by omega) hd.le hd' hlarge
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨k, hk, hkt, x, hx, hx', hload, hgain⟩ := choose_line hm₂ hmn hlo hhi
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  obtain ⟨t, ht, hr, hg⟩ := round_mix hk' hx hx' hd (by exact_mod_cast hq) hdq
  obtain ⟨P, hP, hp'⟩ := hp k hk (by omega)
  obtain ⟨Q, hQ, hq'⟩ := hp (k+1) (by omega) (by omega)
  have ha' : L*q ≤ m := by omega
  have hres := reserve_bound hm₂ hhi ha
  have hcap := load_bound hm₂ hL hq ha' hx hx' hload hr hk
  have hpos : 0 ≤ gainMix k x := by
    rw [gain_formula hk']
    positivity
  rw [hgain]
  refine (loss_bound (by exact_mod_cast (by omega : 1 ≤ m)) (by exact_mod_cast hL)
    hpos (by linarith : δ ≤ 1) he hcore hdl hg).trans ?_
  exact transition_lower (by omega) hmn hL hk hmod ht hP hQ hp'
    (by simpa using hq') ha' hres hcap

end Transport.Average
