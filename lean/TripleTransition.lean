import TripleBoundary

/-! A large difference is determined by one canonical factorization. -/
namespace TripleSpectrum
variable {b z p x d t h r : ℕ}

theorem gap_shape (a : Allowed b z p) (hd : p < d) (hb : b < d + p*p)
    (g : Gap b z x d) :
    ∃ t r h, mass b z t r h = x ∧ r ≤ 1 ∧ 3 ≤ r+2*h ∧ h < p ∧
    t+b = max t h + d + p*h := by
  obtain ⟨_,L,lo,hi,c⟩ := g
  obtain ⟨t,r,h,f,hl,hr,ear⟩ := first_low a c hd lo
  obtain ⟨i,u,v,e,eq⟩ := hi
  have hp := a.1
  have hk : 3 ≤ r+2*h := by
    by_contra! ho
    have md := indices a e f
    have he := later a e f hr (by omega) (by omega)
    omega
  obtain ⟨hs,hp'⟩ := small_index a f hr hk hl ear hd hb
  have hu : u+2*v < r+2*h := by
    by_contra! ge
    have he := later a e f hr (by omega) ge
    omega
  have ef := earlier a e f hu
  have w := ear _ _ _ (previous a f le_rfl hk hp') (by omega)
  obtain ⟨i',u',v',e',eq'⟩ := lo
  have he' : r+2*h ≤ u'+2*v' := by
    by_contra! lt
    have eg := ear _ _ _ e' lt
    omega
  have hl' := later a e' f hr (by omega) he'
  refine ⟨t,r,h,f,hr,hk,hs,?_⟩
  unfold height at eq eq' w hl hl'
  omega

theorem gap_of_shape (a : Allowed b z p) (hd : p < d)
    (f : mass b z t r h = x) (hr : r ≤ 1) (hk : 3 ≤ r+2*h) (hs : h < p)
    (eq : t+b = max t h + d + p*h) : Gap b z x d := by
  have hm : height t r h = max t h := by unfold height; omega
  have he : p*h ≤ b := by omega
  refine ⟨by omega, max t h, ⟨t,r,h,f,hm⟩, ⟨_,_,_,previous a f le_rfl hk he,?_⟩,?_⟩
  · unfold height
    omega
  intro i u v e
  rcases lt_or_ge (u+2*v) (r+2*h) with lt|ge
  · have := earlier a e f lt
    right
    unfold height
    omega
  · exact .inl ((later a e f hr (by omega) ge).trans_eq hm)

/-- An occurrence test, keeping the value of the element x. -/
theorem occurrence (a : Allowed b z p) (hd : p < d) (hb : b < d + p*p) :
    Gap b z x d ↔ ∃ t r h, mass b z t r h = x ∧ r ≤ 1 ∧ 3 ≤ r+2*h ∧ h < p ∧
      t+b = max t h + d + p*h := by
  constructor
  · exact gap_shape a hd hb
  · rintro ⟨_,_,_,f,hr,hk,hs,eq⟩
    exact gap_of_shape a hd f hr hk hs eq

theorem high (a : Allowed b z p) (hd : p < d) (hb : b < d + p*p) :
    Delta b z d ↔ ∃ h, 1 ≤ h ∧ h < p ∧ d+p*h ≤ b ∧ b ≤ d+p*h+h := by
  constructor
  · rintro ⟨x,g⟩
    obtain ⟨t,r,h,_,hr,hk,hs,eq⟩ := gap_shape a hd hb g
    exact ⟨h,by omega,hs,by omega,by omega⟩
  · rintro ⟨h,pos,hs,le,ge⟩
    let t := d+p*h+h-b
    exact ⟨mass b z t 1 h, gap_of_shape a hd rfl le_rfl (by omega) hs (by unfold t;omega)⟩

/-- The endpoints, and only those, recur arbitrarily far out in the upper range. -/
theorem recurring (a : Allowed b z p) (hd : p < d) (hb : b < d + p*p) :
    (∀ n, ∃ x, n ≤ x ∧ Gap b z x d) ↔ ∃ h, 1 ≤ h ∧ h < p ∧ d+p*h = b := by
  constructor
  · intro many
    obtain ⟨x,ge,e⟩ := many (3*p+b+z*p)
    obtain ⟨t,r,h,f,hr,hk,hs,eq⟩ := gap_shape a hd hb e
    have hr' : b*r ≤ b := by simpa using Nat.mul_le_mul_left b hr
    have hv := Nat.mul_le_mul_left z hs.le
    unfold mass at f
    exact ⟨h,by omega,hs,by omega⟩
  · rintro ⟨h,pos,hs,eq⟩ n
    exact ⟨mass b z (n+h) 1 h,by unfold mass; omega,
      gap_of_shape a hd rfl le_rfl (by omega) hs (by omega)⟩

end TripleSpectrum
