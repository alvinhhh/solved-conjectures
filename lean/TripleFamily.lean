import TripleTransition

/-! A one-parameter family. The shortest gaps have a direct two-point witness. -/
namespace TripleSpectrum

def middle (p : ℕ) := p*p+1

def last (p : ℕ) := 2*middle p - 3*p

def Minimal (b z : ℕ) : Prop :=
  3 < b ∧ b < z ∧ (∀ i j, b*i+z*j ≠ 3) ∧
  (∀ i j, 3*i+z*j ≠ b) ∧ (∀ i j, 3*i+b*j ≠ z) ∧
  (∀ x, 2*b ≤ x → ∃ i u v, mass b z i u v = x)

variable {p b z d : ℕ}

theorem valid_family (hp : 5 ≤ p) : Allowed (middle p) (last p) p := by
  have hpb : 3*p < middle p := by unfold middle; nlinarith
  refine ⟨by omega,hpb,by unfold last; omega,?_⟩
  unfold middle
  rw [Nat.add_mod, Nat.mul_mod]
  have hm : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
  rcases hm with hm|hm|hm <;> rw [hm] <;> decide

theorem minimal (a : Allowed b z p) : Minimal b z := by
  obtain ⟨hp,hb,hz,hm⟩ := a
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · intro i j e
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi,hj] at e
      have := Nat.le_mul_of_pos_right z (show 0 < j by omega)
      omega
    have := Nat.le_mul_of_pos_right b (show 0 < i by omega)
    omega
  · intro i j e
    by_cases hj : j = 0
    · rw [hj,Nat.mul_zero] at e
      omega
    have := Nat.le_mul_of_pos_right z (show 0 < j by omega)
    omega
  · intro i j e
    rcases Nat.lt_or_ge j 2 with lt|ge
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one] at e <;> omega
    have := Nat.mul_le_mul_left b ge
    omega
  · intro x hx
    have he : ∃ u, b*u ≤ x ∧ (b*u)%3 = x%3 := by
      by_cases h0 : x%3 = 0
      · exact ⟨0,by simp,by simp [h0]⟩
      by_cases h1 : b%3 = x%3
      · exact ⟨1,by rw [Nat.mul_one];omega,by simpa using h1⟩
      exact ⟨2,by omega,by omega⟩
    obtain ⟨u,le,md⟩ := he
    exact ⟨(x-b*u)/3,u,0,by unfold mass;rw [Nat.mul_zero];omega⟩

private theorem no_larger (hp : 5 ≤ p) (hb : b = middle p)
    (a : Allowed b z p) (hd : d ≤ p) {i u v : ℕ}
    (e : mass b z i u v = mass b z d p 0) : u+2*v ≤ p := by
  by_contra! gt
  have md := indices a e rfl
  obtain ⟨j,hj,gj⟩ : ∃ j, u+2*v = p+3*j ∧ 1 ≤ j :=
    ⟨(u+2*v-p)/3,by omega,by omega⟩
  have eq := residual a e
  unfold mass at eq
  rw [Nat.mul_zero] at eq
  have he : i+b*j = d+p*v := by
    nlinarith only [eq,congrArg (b * ·) hj]
  have hv := Nat.mul_le_mul_left p (show 2*v ≤ p+3*j by omega)
  have big : p*p+2*p+3*p < 2*b := by rw [hb];unfold middle; nlinarith
  have final : (p*p+2*p+3*p)*j < 2*b*j := Nat.mul_lt_mul_of_pos_right big gj
  nlinarith only [hv,he,final,hd,Nat.zero_le i,Nat.mul_le_mul_left (p*p+2*p) gj]

theorem short (hp : 5 ≤ p) (hb : b = middle p)
    (a : Allowed b z p) (pos : 1 ≤ d) (hd : d ≤ p) :
    Gap b z (mass b z d p 0) d := by
  have next : mass b z (d+p) (p-2) 1 = mass b z d p 0 := by
    unfold mass
    nlinarith only [a.2.2.1,congrArg (b * ·) (show p-2+2 = p by omega)]
  refine ⟨pos,p,⟨d,p,0,rfl,by unfold height;omega⟩,
    ⟨d+p,p-2,1,next,by unfold height;omega⟩,?_⟩
  intro i u v e
  have ge := no_larger hp hb a hd e
  unfold height
  rcases ge.eq_or_lt with eq|lt
  · have hres := residual a e
    rw [eq] at hres
    unfold mass at hres
    rw [Nat.mul_zero] at hres
    have ei : i = d+p*v := by nlinarith only [hres]
    by_cases hv : v = 0
    · rw [hv,Nat.mul_zero] at ei
      omega
    have := Nat.le_mul_of_pos_right p (show 0 < v by omega)
    omega
  · have he := earlier a e rfl (by omega)
    rw [Nat.mul_zero] at he
    have := a.2.1
    omega

end TripleSpectrum
