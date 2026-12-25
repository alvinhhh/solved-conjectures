import KZFace

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CyclicGrowth

variable {q : ℕ} {S : ZMod q → ℝ → Prop}

/-- A partial assignment on the low side of a symmetric minimal function. -/
structure Low (S : ZMod q → ℝ → Prop) : Prop where
  zero : S 0 0
  single : ∀ {x u v}, S x u → S x v → u = v
  disjoint : ∀ {x y u v}, S x u → S y v → x+y ≠ 1
  bounds : ∀ {x u}, S x u → x ≠ 0 → 1/4 ≤ u ∧ u ≤ 1/2
  triples : ∀ {x y z u v w}, S x u → S y v → S z w → x+y+z = 1 → 1 ≤ u+v+w

private theorem choose_side (h : Low S) :
    ∃ f : ZMod q → ℝ, (∀ x u, S x u → f x = u) ∧
      (∀ x, f x + f (1-x) = 1) ∧ (∀ x, f x < 1/2 → S x (f x)) := by
  classical
  let a (x : ZMod q) := if hx : ∃ u, S x u then hx.choose else (1/2 : ℝ)
  have at_low {x u} (hx : S x u) : a x = u := by
    have hw : ∃ u, S x u := ⟨u,hx⟩
    unfold a
    rw [dite_eq_left hw]
    exact h.single hw.choose_spec hx
  have at_high {x u} (hx : S x u) : a (1-x) = 1/2 := by
    unfold a
    rw [dite_eq_right]
    rintro ⟨v,hv⟩
    exact h.disjoint hx hv (by abel)
  have upper (x : ZMod q) : a x ≤ 1/2 := by
    by_cases hx : x = 0
    · rw [hx, at_low h.zero]; norm_num
    by_cases hy : ∃ u, S x u
    · rw [at_low hy.choose_spec]; exact (h.bounds hy.choose_spec hx).2
    simp [a,hy]
  refine ⟨fun x => 1/2 + a x - a (1-x), ?_, ?_, ?_⟩
  · intro x u hx
    dsimp only
    rw [at_low hx, at_high hx]
    ring
  · intro x
    dsimp only
    rw [sub_sub_cancel]
    ring
  · intro x hx
    dsimp only at hx ⊢
    by_cases hs : ∃ u, S x u
    · obtain ⟨u,hu⟩ := hs
      rwa [at_low hu, at_high hu, show 1/2 + u - 1/2 = u by ring]
    have he : a x = 1/2 := by simp [a,hs]
    linarith only [hx,he,upper (1-x)]

theorem Low.extend (h : Low S) : ∃ f ∈ poly q, ∀ x u, S x u → f x = u := by
  obtain ⟨f,hf,hs,hl⟩ := choose_side h
  have h0 := hf 0 0 h.zero
  have lb (x : ZMod q) (hx : x ≠ 0) : 1/4 ≤ f x := by
    rcases lt_or_ge (f x) (1/2) with he|he
    · exact (h.bounds (hl x he) hx).1
    linarith
  have nn (x : ZMod q) : 0 ≤ f x := by
    by_cases hx : x = 0
    · rw [hx,h0]
    linarith only [lb x hx]
  refine ⟨f,⟨fun x => ⟨nn x, ?_⟩,h0,hs,?_⟩,hf⟩
  · linarith only [hs x,nn (1-x)]
  intro x y z he
  by_cases hx : x = 0
  · have ez : z = 1-y := by rw [← he,hx]; abel
    rw [hx,h0,ez,zero_add,hs]
  by_cases hy : y = 0
  · have ez : z = 1-x := by rw [← he,hy]; abel
    rw [hy,h0,ez,add_zero,hs]
  by_cases hz : z = 0
  · have ey : y = 1-x := by rw [← he,hz]; abel
    rw [hz,h0,ey,add_zero,hs]
  rcases lt_or_ge (f x) (1/2) with xlo|xhi
  · rcases lt_or_ge (f y) (1/2) with ylo|yhi
    · rcases lt_or_ge (f z) (1/2) with zlo|zhi
      · exact h.triples (hl x xlo) (hl y ylo) (hl z zlo) he
      · linarith only [zhi,lb x hx,lb y hy]
    · linarith only [yhi,lb x hx,lb z hz]
  · linarith only [xhi,lb y hy,lb z hz]

end CyclicGrowth

#print axioms CyclicGrowth.Low
#print axioms CyclicGrowth.Low.extend
