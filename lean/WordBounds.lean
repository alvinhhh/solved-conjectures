import WordExponent

namespace WordSupremum
open WordsUpper Filter
variable {α β γ δ : Type} {w : ℕ → α} {v : ℕ → β} {a b c e : ℕ}

theorem match_iff : WordsLower.Match w s p m ↔ Match w s p m := Iff.rfl
theorem image_iff {h : α → List β} : WordsLower.Image h w v ↔ Image h w v := Iff.rfl
theorem upper_iff : WordsLower.Upper w a b ↔ Upper w a b := Iff.rfl
theorem lower_iff : WordsLower.Lower v c e ↔ Lower v c e := Iff.rfl

/-- Exact meaning of the integer upper certificate, including its arbitrary slack. -/
theorem upper_certificate (hb : 0 < b) :
    WordsLower.Upper w a b ↔ FiniteACE w ∧ ACE w ≤ (a : ℝ)/b := by
  have bp : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · intro hu
    have ev (x : ℝ) (hx : (a : ℝ)/b < x) : x ∈ thresholds w := by
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      let k := n+1
      have hk : 0 < k := Nat.succ_pos n
      have kp : (0 : ℝ) < k := by exact_mod_cast hk
      have he : (1 : ℝ)/k < x - a/b := by simpa [k] using hn
      have hx' := (div_lt_iff₀ bp).mp (show (a : ℝ)/b < x - 1/k by linarith)
      have hs : (a : ℝ)*k+b < b*k*x := by
        have hh := mul_lt_mul_of_pos_right hx' kp
        rw [mul_right_comm (x-1/k) (b : ℝ), sub_mul, div_mul_cancel₀ _ kp.ne'] at hh
        linarith
      obtain ⟨N,hN⟩ := hu.2 k hk
      refine ⟨N,fun s p m hp hl per => ?_⟩
      have hr : (b : ℝ)*k*↑(p+m : ℕ) ≤ ((a : ℝ)*k+b)*p := by
        exact_mod_cast hN s p m hp hl per
      apply lt_of_mul_lt_mul_left _ (mul_pos bp kp).le
      rw [← mul_assoc]
      exact hr.trans_lt (mul_lt_mul_of_pos_right hs (by exact_mod_cast hp : (0 : ℝ) < p))
    have hf := finiteACE_iff.mpr (show (thresholds w).Nonempty from
      ⟨(a : ℝ)/b+1,ev _ (by linarith)⟩)
    refine ⟨hf,?_⟩
    rw [ACE_eq hf]
    by_contra! h
    obtain ⟨x,hx,ha⟩ := exists_between h
    exact ha.not_ge (csInf_le ⟨1,one_lower w⟩ (ev x hx))
  · rintro ⟨hf,h⟩
    rw [ACE_eq hf] at h
    refine ⟨hb,fun k hk => ?_⟩
    have kp : (0 : ℝ) < k := by exact_mod_cast hk
    have lt : ace w < ((a : ℝ)*k+b)/(b*k) := by
      apply lt_of_le_of_lt h
      rw [div_lt_div_iff₀ bp (mul_pos bp kp)]
      have := mul_pos bp bp
      linarith
    obtain ⟨x,⟨N,hN⟩,hx⟩ := exists_lt_of_csInf_lt (finiteACE_iff.mp hf) lt
    refine ⟨N,fun s p m hp hn per => ?_⟩
    have pp : (0 : ℝ) < p := by exact_mod_cast hp
    have hs := (hN s p m hp hn per).trans (mul_lt_mul_of_pos_right hx pp)
    rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos bp kp), mul_comm _ ((b : ℝ)*k)] at hs
    exact_mod_cast hs.le

/-- A lower certificate requires the threshold itself at arbitrarily large lengths. -/
theorem lower_certificate (he : 0 < e) :
    WordsLower.Lower v c e ↔ ∀ N : ℕ, ∃ n ≥ N, (c : ℝ)/e ≤ maxE v n := by
  have ep : (0 : ℝ) < e := by exact_mod_cast he
  constructor
  · intro h N
    obtain ⟨s,p,m,hp,hn,per,le⟩ := h.2 N
    refine ⟨p+m,hn,?_⟩
    rw [maxE_eq v (by omega)]
    refine le_trans ?_ (ex_le hp (match_iff.mp per))
    rw [div_le_div_iff₀ ep (by exact_mod_cast hp : (0 : ℝ) < p), mul_comm _ (e : ℝ)]
    exact_mod_cast le
  · intro h
    refine ⟨he,fun N => ?_⟩
    obtain ⟨n,hn,le⟩ := h (N+1)
    obtain ⟨s,p,m,hp,rfl,per,_,eq⟩ := attained v (show 0 < n by omega)
    rw [maxE_eq v (by omega),eq,div_le_div_iff₀ ep (by exact_mod_cast hp : (0 : ℝ) < p),
      mul_comm _ (e : ℝ)] at le
    exact ⟨s,p,m,hp,by omega,per,by exact_mod_cast le⟩

theorem lower_le (hf : FiniteACE v) (hl : WordsLower.Lower v c e) :
    (c : ℝ)/e ≤ ACE v := by
  rw [ACE_eq hf]
  apply le_csInf (finiteACE_iff.mp hf)
  intro x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_bound hx)
  obtain ⟨n,hn,h⟩ := (lower_certificate hl.1).mp hl (N+1)
  rw [maxE_eq v (by omega)] at h
  exact h.trans (hN n (by omega))

end WordSupremum
