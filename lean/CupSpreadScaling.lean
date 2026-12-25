import CupSpreadCore

namespace CupSpread

theorem move_unscale {k : ℕ} {a b : State k} {g : ℕ} (hg : 0<g)
    (h : Move (Scale g a) (Scale g b)) : Move a b := by
  rcases h with ⟨i,j,hij,hlt,heq⟩
  refine ⟨i,j,hij,(Nat.mul_lt_mul_left hg).mp hlt,?_⟩
  funext t
  apply Nat.eq_of_mul_eq_mul_left hg
  have ht := congrArg (fun f : State k => f t) heq
  dsimp only [Scale] at ht ⊢
  by_cases hti : t=i
  · simpa [hti,Nat.mul_assoc,Nat.mul_comm] using ht
  · by_cases htj : t=j
    · simpa [htj,Ne.symm hij,Nat.mul_sub_left_distrib] using ht
    · simpa [hti,htj] using ht

def Quotient {k : ℕ} (g : ℕ) (a : State k) : State k := fun i => a i/g

theorem scale_quotient {k : ℕ} {g : ℕ} {a : State k} (h : ∀i,g∣a i) :
    Scale g (Quotient g a)=a := by
  funext i
  exact Nat.mul_div_cancel' (h i)

theorem quotient_scale {k : ℕ} (g : ℕ) (a : State k) (hg : 0<g) :
    Quotient g (Scale g a)=a := by
  funext i
  exact Nat.mul_div_cancel_left (a i) hg

theorem reach_quotient {k : ℕ} {g : ℕ} {a b : State k} (hg : 0<g)
    (ha : ∀i,g∣a i) (hr : Reach a b) : Reach (Quotient g a) (Quotient g b) := by
  induction hr with
  | refl => exact Reach.refl _
  | @tail b c hr hm ih =>
    have hb := reach_preserves_divisor ha hr
    have hc := move_preserves_divisor hb hm
    have hm' : Move (Scale g (Quotient g b)) (Scale g (Quotient g c)) := by
      simpa only [scale_quotient hb,scale_quotient hc] using hm
    exact Reach.tail ih (move_unscale hg hm')

theorem reach_scale_iff {k : ℕ} {a b : State k} {g : ℕ} (hg : 0<g) :
    Reach (Scale g a) (Scale g b) ↔ Reach a b := by
  constructor
  · intro h
    have hd : ∀i,g∣Scale g a i := fun i => Nat.dvd_mul_right g (a i)
    have hq := reach_quotient hg hd h
    simpa only [quotient_scale g a hg,quotient_scale g b hg] using hq
  · exact reach_scale hg

theorem normalized_attains_iff {k : ℕ} {a : State k} {g s : ℕ} (hg : 0<g) :
    Attains (Scale g a) (g*s) ↔ Attains a s := by
  constructor
  · rintro ⟨b,hr,hb⟩
    have hd : ∀i,g∣Scale g a i := fun i => Nat.dvd_mul_right g (a i)
    have hdb := reach_preserves_divisor hd hr
    refine ⟨Quotient g b,?_,?_⟩
    · have hq := reach_quotient hg hd hr
      simpa only [quotient_scale g a hg] using hq
    · apply (spread_scale_iff hg).mp
      simpa only [scale_quotient hdb] using hb
  · exact attainable_scale hg

theorem spread_scaled_below {k : ℕ} {a : State k} {g s t : ℕ}
    (_hg : 0<g) (hs : 0<s) (ht : t<g*s)
    (hb : SpreadBound (Scale g a) t) : SpreadBound a (s-1) := by
  intro i j
  by_contra h
  have hgap : a j+s≤a i := by omega
  have hmul := Nat.mul_le_mul_left g hgap
  rw [Nat.mul_add] at hmul
  have hbound := hb i j
  dsimp only [Scale] at hbound
  omega

/-- Every exact optimum scales by the full initial common divisor. -/
theorem minimum_spread_scale {k : ℕ} {a : State k} {g s : ℕ}
    (hg : 0<g) (hmin : MinimumSpread a s) :
    MinimumSpread (Scale g a) (g*s) := by
  refine ⟨attainable_scale hg hmin.1,?_⟩
  intro t ht
  rintro ⟨b,hr,hb⟩
  have hs : 0<s := by
    by_contra h
    have hs0 : s=0 := by omega
    rw [hs0,Nat.mul_zero] at ht
    omega
  have hd : ∀i,g∣Scale g a i := fun i => Nat.dvd_mul_right g (a i)
  have hdb := reach_preserves_divisor hd hr
  have hq := reach_quotient hg hd hr
  have hq' : Reach a (Quotient g b) := by
    simpa only [quotient_scale g a hg] using hq
  have hb' : SpreadBound (Scale g (Quotient g b)) t := by
    simpa only [scale_quotient hdb] using hb
  exact hmin.2 (s-1) (by omega) ⟨Quotient g b,hq',spread_scaled_below hg hs ht hb'⟩

end CupSpread

#print axioms CupSpread.move_unscale
#print axioms CupSpread.Quotient
#print axioms CupSpread.scale_quotient
#print axioms CupSpread.quotient_scale
#print axioms CupSpread.reach_quotient
#print axioms CupSpread.reach_scale_iff
#print axioms CupSpread.normalized_attains_iff
#print axioms CupSpread.spread_scaled_below
#print axioms CupSpread.minimum_spread_scale
