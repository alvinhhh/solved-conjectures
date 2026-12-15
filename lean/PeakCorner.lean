import PeakMove

/-! The part of the fiber with only one large coordinate. -/
namespace PeakChain
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a u v : ι → ℕ} {p n h d : ℕ} {i : ι}

def narrow (p : ℕ) (i : ι) (u : ι → ℕ) := ∀ j, j ≠ i → u j < 2*p

omit [DecidableEq ι] in
theorem corner_height (hn : total a * (3*p + 2*p*total a) < n)
    (hu : mass a u = n) (ht : narrow p i u) :
    3*p + 2*p*total a < u i := by
  obtain ⟨j,hj⟩ := big_peak (hu.symm ▸ hn : total a * (3*p + 2*p*total a) < mass a u)
  by_cases h : j = i
  · rwa [← h]
  · have := ht j h
    omega

omit [DecidableEq ι] in
theorem turn [Nontrivial ι] (ha : ∀ i, 0 < a i)
    (hn : total a * (3*p + 2*p*total a) < n)
    (i : ι) (hu : mass a u = n) :
    ∃ v, mass a v = n ∧ ¬ narrow p i v := by
  classical
  by_cases h : narrow p i u
  · obtain ⟨j,hj⟩ := exists_ne i
    have hb := Nat.mul_le_mul_left (2*p) (small_term a j)
    have hm := corner_height hn hu h
    obtain ⟨z,hz⟩ := remove_mass u i (2*p*a j) (by omega)
    refine ⟨raiseAt j (2*p*a i) z, ?_, ?_⟩
    · rw [raise_mass,← hu,← hz,raise_mass]
      ring
    · intro bad
      have he := bad j hj
      simp only [raiseAt,↓reduceIte] at he
      have := Nat.le_mul_of_pos_right (2*p) (ha i)
      omega
  · exact ⟨u,hu,h⟩

omit [Fintype ι] in
theorem boost (hh : h < p) (ht : narrow p i u) (hi : 3*p < u i)
    (e : Link h u v) (d : ℕ) :
    2*p ≤ v i ∧ Link h (raiseAt i d u) (raiseAt i d v) := by
  obtain ⟨j,hj⟩ := e
  have hc := hj i
  have he : j = i := by
    by_contra bad
    have := ht j bad
    omega
  subst j
  refine ⟨by omega,i,fun k => ?_⟩
  have := hj k
  simp only [raiseAt,↓reduceIte]
  split <;> omega

omit [Fintype ι] in
theorem large_edge (u : ι → ℕ) (i : ι) (hd : d ≤ h) {t : ℕ} (ht : t ≤ h)
    (z : ι) (hz : ∀ j, u j ≤ u z) : Link h (raiseAt i d u) (shift t u) := by
  refine ⟨z, fun j => ?_⟩
  have := hz j
  unfold raiseAt shift
  split_ifs <;> omega

end PeakChain
