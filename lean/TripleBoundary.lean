import TripleBlocks

/-! Locating the first block on the lower side of a large gap. -/
namespace TripleSpectrum
variable {b z p x L d t h r : ℕ}

def Cut (b z x L d : ℕ) : Prop :=
  ∀ i u v, mass b z i u v = x → height i u v ≤ L ∨ L+d ≤ height i u v

private theorem move (a : Allowed b z p) (c : Cut b z x L d) (hd : p < d)
    (i u v : ℕ) (e : mass b z i u v = x) (hl : height i u v ≤ L) :
    ∃ t r h, mass b z t r h = x ∧ height t r h ≤ L ∧ r ≤ 1 ∧ r+2*h = u+2*v := by
  induction u using Nat.strong_induction_on generalizing i v with
  | h u ih =>
    by_cases hu : u ≤ 1
    · exact ⟨i,u,v,e,hl,hu,rfl⟩
    have eq : mass b z (i+p) (u-2) (v+1) = x := by
      have hu' : u-2+2 = u := by omega
      unfold mass at e ⊢
      nlinarith only [e,a.2.2.1,congrArg (b * ·) hu']
    have el : height (i+p) (u-2) (v+1) ≤ L := by
      rcases c _ _ _ eq with ok|no
      · exact ok
      have := a.1
      unfold height at hl no
      omega
    obtain ⟨t,r,h,f,g,j,k⟩ := ih (u-2) (by omega) (i+p) (v+1) eq el
    exact ⟨t,r,h,f,g,j,by omega⟩

theorem first_low (a : Allowed b z p) (c : Cut b z x L d) (hd : p < d)
    (hl : Reaches b z x L) :
    ∃ t r h, mass b z t r h = x ∧ height t r h ≤ L ∧ r ≤ 1 ∧
    ∀ i u v, mass b z i u v = x → u+2*v < r+2*h → L+d ≤ height i u v := by
  classical
  let P := fun k => ∃ t r h, mass b z t r h = x ∧ height t r h ≤ L ∧ r ≤ 1 ∧ r+2*h = k
  obtain ⟨i,u,v,e,h₀⟩ := hl
  have ex : ∃ k, P k := ⟨u+2*v, move a c hd i u v e h₀.le⟩
  obtain ⟨t,r,h,f,g,j,k⟩ := Nat.find_spec ex
  refine ⟨t,r,h,f,g,j,?_⟩
  intro s w y es lt
  rcases c _ _ _ es with el|eg
  · have hm := Nat.find_min' ex (m := w+2*y) (move a c hd s w y es el)
    omega
  · exact eg

/-- A point in the preceding block obtained by trading s copies of z. -/
theorem previous (a : Allowed b z p) (f : mass b z t r h = x)
    {s : ℕ} (sh : s ≤ h) (sr : 3 ≤ r+2*s) (sb : p*s ≤ b) :
    mass b z (t+b-p*s) (r+2*s-3) (h-s) = x := by
  have ek : r+2*s-3+3 = r+2*s := by omega
  have eh : h-s+s = h := by omega
  have ei : t+b-p*s+p*s = t+b := by omega
  unfold mass at f ⊢
  nlinarith only [f,congrArg (· * s) a.2.2.1,congrArg (b * ·) ek,
    congrArg (z * ·) eh,ei]

theorem small_index (a : Allowed b z p) (f : mass b z t r h = x)
    (hr : r ≤ 1) (hk : 3 ≤ r + 2*h) (hl : height t r h ≤ L)
    (ear : ∀ i u v, mass b z i u v = x → u+2*v < r+2*h → L+d ≤ height i u v)
    (hd : p < d) (hb : b < d + p*p) :
    h < p ∧ p*h ≤ b := by
  let s := min h (min p (b/p))
  have hp := a.1
  have hb' := a.2.1
  have he : 3 ≤ b/p := (Nat.le_div_iff_mul_le (by omega)).mpr hb'.le
  have sh : s ≤ h := by unfold s; omega
  have sp : s ≤ p := by unfold s; omega
  have sr : 3 ≤ r+2*s := by unfold s; omega
  have sb : p*s ≤ b := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).mp (show s ≤ b/p by unfold s;omega)
  have w := ear _ _ _ (previous a f sh sr sb) (by omega)
  unfold height at w hl
  have hx : d+p*s ≤ b := by omega
  have hs : s < p := by
    by_contra! e
    have eq : s = p := by omega
    rw [eq] at hx
    omega
  have hv : s < b/p := by
    by_contra! e
    have e' : s = b/p := by unfold s;omega
    rw [e'] at hx
    have em := Nat.mod_add_div b p
    have hm := Nat.mod_lt b (show 0 < p by omega)
    omega
  have ez : s = h := by unfold s at *; omega
  rw [ez] at hs sb
  exact ⟨hs,sb⟩

end TripleSpectrum
