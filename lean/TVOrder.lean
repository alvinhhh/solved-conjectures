import TVWalls

/-!
# Simultaneous minimum after the two-parent reduction

The finite profile set is expressed in integral coordinates x,p,q.
Lowercase coordinates are evaluated on profiles. Uppercase coordinates
are evaluated on the original positive unit axes. The result permits
arbitrary competing integer coefficients and an arbitrary integer quota.
-/

namespace ThreeVote.Farey

variable {ι κ : Type*}

def winner (x p q : ℤ) : Prop := 0 < x ∨ (x = 0 ∧ 0 < p ∧ 0 < q)

def separates (s : Finset ι) (x p q : ι → ℤ) (t u v quota : ℤ) : Prop :=
  ∀ i ∈ s, (winner (x i) (p i) (q i) → quota ≤ value t u v (x i) (p i) (q i)) ∧
    (¬winner (x i) (p i) (q i) → value t u v (x i) (p i) (q i) < quota)

/-- For nonpositive first coordinate the two upper walls alone
control the sign of every loser. -/
theorem loser {A B C D E G x p q : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (det : A*D < B*C) (hE : B < E) (hG : C < G)
    (hY : B*q-A*p < E*x+B) (hZ : C*p-D*q < G*x+C)
    (h : ¬winner x p q) : x ≤ 0 ∧ p ≤ 0 ∧ q ≤ 0 := by
  unfold winner at h
  have hx : x ≤ 0 := by omega
  refine ⟨hx,?_⟩
  by_cases e : x = 0
  · subst x
    rw [mul_zero,zero_add] at hY hZ
    by_cases hp : 0 < p
    · have hq : q ≤ 0 := by omega
      have cp := mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) hC.le
      have dq := mul_nonpos_of_nonneg_of_nonpos hD.le hq
      linarith
    · have ap := mul_nonpos_of_nonneg_of_nonpos hA.le (le_of_not_gt hp)
      refine ⟨by omega,?_⟩
      by_contra! qpos
      have bq := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) hB.le
      linarith
  have neg : x ≤ -1 := by omega
  have hy : B*q-A*p < 0 := by
    linarith only [hY,hE,mul_le_mul_of_nonneg_left neg (show 0 ≤ E by omega)]
  have hz : C*p-D*q < 0 := by
    linarith only [hZ,hG,mul_le_mul_of_nonneg_left neg (show 0 ≤ G by omega)]
  have pos := sub_pos.mpr det
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [mul_lt_mul_of_pos_left hy hD, mul_lt_mul_of_pos_left hz hB]
  · apply le_of_mul_le_mul_left _ pos
    linarith only [mul_lt_mul_of_pos_left hy hC, mul_lt_mul_of_pos_left hz hA]

private theorem separator {s : Finset ι} {x p q : ι → ℤ} {m : ℤ} (hm : 1 ≤ m)
    (corr : correction s x p m)
    (lo : ∀ i ∈ s, ¬winner (x i) (p i) (q i) → x i ≤ 0 ∧ p i ≤ 0) :
    separates s x p q m 1 0 1 := by
  intro i hi
  unfold value
  simp only [one_mul,zero_mul,add_zero]
  constructor
  · rintro (h | ⟨h,k,_⟩)
    · exact corr.1 i hi h
    · rw [h,mul_zero]
      omega
  · intro h
    obtain ⟨hx,hp⟩ := lo i hi h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) hx
    omega

/-- The sign test for the lattice gives a common order for the two
candidate vectors for every difference j of their correction terms. -/
def ordered (X P Q : κ → ℤ) : Prop :=
  ∀ j : ℤ, (∀ i, j*X i + P i ≤ Q i) ∨ (∀ i, Q i ≤ j*X i + P i)

/-- Simultaneous minimum for the full finite board after its reduction
to the winner rule, the two boundary walls and the axis sign test. -/
theorem simultaneous {s : Finset ι} {x p q : ι → ℤ} {X P Q : κ → ℤ}
    {a₁ a₂ b₁ b₂ A B C D E G R S r₁ r₂ : ℤ}
    (ha : 1 ≤ a₂) (ha' : a₂ ≤ a₁) (hb : 1 ≤ b₂) (hb' : b₂ < b₁)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (det : A*D < B*C) (hE : a₁*B < E) (hG : b₂*C < G)
    (hr : 0 < r₂) (hr' : r₂ ≤ r₁) (hR : R < r₂) (hS : S < r₁)
    (hY : ∀ i ∈ s, B*q i - A*p i < E*x i + B)
    (hZ : ∀ i ∈ s, C*p i - D*q i < G*x i + C)
    (wallM : ∀ i ∈ s, 0 < x i → wall r₁ r₂ R a₁ a₂ (x i) (p i) (q i))
    (wallN : ∀ i ∈ s, 0 < x i → wall r₂ r₁ S b₂ b₁ (x i) (q i) (p i))
    (ax : ∀ i, 0 < X i ∧ E*X i-1 ≤ B*Q i-A*P i ∧ G*X i-1 ≤ C*P i-D*Q i ∧
      Q i-P i ≤ (a₁+a₂)*X i ∧ P i-Q i ≤ (b₂+b₁)*X i)
    (compare : ordered X P Q)
    (zero : ∃ i ∈ s, x i = 0 ∧ p i = 0 ∧ q i = 0)
    (first : ∃ i ∈ s, x i = 0 ∧ p i = 1 ∧ q i = 1)
    (second : ∃ i ∈ s, x i = 1 ∧ p i = 1+b₂ ∧ q i = 1-b₁)
    (third : ∃ i ∈ s, x i = 1 ∧ p i = 1-a₂ ∧ q i = 1+a₁) :
    ∃ t₀ u₀ v₀ : ℤ, separates s x p q t₀ u₀ v₀ 1 ∧ u₀+v₀ = 1 ∧
      ∀ t u v k : ℤ, separates s x p q t u v k →
        1 ≤ k ∧ (u+v = 1 → k = 1) ∧
        ∀ i, value t₀ u₀ v₀ (X i) (P i) (Q i) ≤ value t u v (X i) (P i) (Q i) := by
  obtain ⟨z,hz,xz,pz,qz⟩ := zero
  obtain ⟨j,hj,xj,pj,qj⟩ := first
  obtain ⟨k₂,h₂,x₂,p₂,q₂⟩ := second
  obtain ⟨k₃,h₃,x₃,p₃,q₃⟩ := third
  obtain ⟨m,cm⟩ := choose_correction s x p h₃ (by omega)
  obtain ⟨n,cn⟩ := choose_correction s x q h₂ (by omega)
  have hr₁ := lt_of_lt_of_le hr hr'
  obtain ⟨am,i,hi,em,hmajor⟩ := corrected_witness hr₁ hR hr wallM k₃ h₃ x₃ p₃ q₃ cm
  obtain ⟨bn,l,hl,en,_⟩ := corrected_witness hr hS hr₁ wallN k₂ h₂ x₂ q₂ p₂ cn
  have hm : 1 ≤ m := by omega
  have hn : 1 ≤ n := by omega
  have axes (e : κ) : axis (a₁+a₂) (b₂+b₁) b₂ (x i) (q i) (X e) (P e) (Q e) := by
    obtain ⟨hX,hy,hz',ll,uu⟩ := ax e
    exact axis_bounds hA hB hC hD det (by omega) hb hE hG hX hy hz' ll uu hm em (hY i hi)
  have hEB : B < E := by nlinarith only [hE,ha,ha',hB]
  have hGC : C < G := by nlinarith only [hG,hb,hC]
  have lo (k : ι) (h : k ∈ s) := loser hA hB hC hD det hEB hGC (hY k h) (hZ k h)
  have U := separator (q := q) hm cm fun k h no => ⟨(lo k h no).1,(lo k h no).2.1⟩
  have V : separates s x p q n 0 1 1 := by
    have V' := separator (q := p) hn cn fun k h no => by
      have hn' : ¬ winner (x k) (p k) (q k) := by unfold winner at no ⊢; omega
      exact ⟨(lo k h hn').1,(lo k h hn').2.2⟩
    intro k h
    have h' := V' k h
    unfold value winner at h' ⊢
    omega
  have result (t u v k : ℤ) (h : separates s x p q t u v k) :
      1 ≤ k ∧ (u+v = 1 → k = 1) ∧
      ((∀ e, m*X e + P e ≤ value t u v (X e) (P e) (Q e)) ∨
       (∀ e, n*X e + Q e ≤ value t u v (X e) (P e) (Q e))) := by
    have z₀ := (h z hz).2 (by unfold winner; omega)
    have z₁ := (h j hj).1 (by unfold winner; omega)
    rw [xz,pz,qz] at z₀
    rw [xj,pj,qj] at z₁
    simp only [value,mul_zero,mul_one,zero_add] at z₀ z₁
    have z₂ := (h k₂ h₂).1 (Or.inl (by omega))
    rw [x₂,p₂,q₂] at z₂
    have base : 1 ≤ k := by omega
    exact ⟨base,by omega,dominates hm hn hb hb' em en (hmajor hr' ha') axes
      (base.trans z₁) (base.trans z₂) (base.trans ((h i hi).1 (Or.inl em.1)))
      (base.trans ((h l hl).1 (Or.inl en.1)))⟩
  rcases compare (m-n) with ord | ord
  · refine ⟨m,1,0,U,rfl,?_⟩
    intro t u v k h
    obtain ⟨hk,eq,cmp⟩ := result t u v k h
    refine ⟨hk,eq,?_⟩
    intro e
    simp only [value,one_mul,zero_mul,add_zero]
    rcases cmp with h' | h'
    · exact h' e
    · exact le_trans (by linarith only [ord e]) (h' e)
  · refine ⟨n,0,1,V,rfl,?_⟩
    intro t u v k h
    obtain ⟨hk,eq,cmp⟩ := result t u v k h
    refine ⟨hk,eq,?_⟩
    intro e
    simp only [value,one_mul,zero_mul,add_zero]
    rcases cmp with h' | h'
    · exact le_trans (by linarith only [ord e]) (h' e)
    · exact h' e

end ThreeVote.Farey

#print axioms ThreeVote.Farey.loser
#print axioms ThreeVote.Farey.simultaneous
