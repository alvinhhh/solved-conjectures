import AffinityEdge

namespace ChannelGrid

variable {I : Type*} [Fintype I] [DecidableEq I]

def bit (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  if f x then 1 else 0

/-- Nontrivial Boolean responses whose product averages have a common
odds multiplier and the same interpolation coefficient along each
direction must be a coordinate, possibly complemented. -/
theorem coordinate {t : I → Bool → ℝ} (ht : ∀ i, t i true ≠ t i false)
    {f : (I → Bool) → Bool} {u v : I → Bool} (hu : f u = true) (hv : f v = false)
    {o : (I → Bool) → ℝ} {k b : I → ℝ} (e : Edges o k b)
    (grid : ∀ y, average t (bit f) y = prob (o y)) :
    ∃ i : I, ∀ x, f x = true ↔ x i = u i := by
  have some_bit : ∃ i, u i ≠ v i := by
    by_contra! h
    rw [funext h,hv] at hu
    contradiction
  have varying : ∃ i, k i ≠ 1 := by
    by_contra! hk
    obtain ⟨i,_⟩ := some_bit
    have all (x : I → Bool) : bit f x = prob (o u) := by
      have d := depends ht (bit f) i (fun _ => prob (o u))
        (fun y => (grid y).trans (congrArg prob (inactive_axes e hk y u))) x
      rwa [← Finset.sum_mul, coeff_sum (ht i), one_mul] at d
    have := (all u).trans (all v).symm
    simp [bit,hu,hv] at this
  obtain ⟨i,hi⟩ := varying
  let r := fun z : Bool => prob (o (fun _ => z))
  have h (y : I → Bool) : average t (bit f) y = r (y i) :=
    (grid y).trans (congrArg prob (active_axis e hi y (fun _ => y i) rfl))
  have fixed (x y : I → Bool) (he : x i = y i) : f x = f y := by
    have a := depends ht (bit f) i r h x
    rw [he, ← depends ht (bit f) i r h y] at a
    unfold bit at a
    cases ex : f x <;> cases ey : f y <;> simp [ex,ey] at a ⊢
  have diff : v i ≠ u i := by
    intro eq
    rw [fixed v u eq,hu] at hv
    contradiction
  refine ⟨i,fun x => ⟨fun hx => ?_,fun eq => (fixed x u eq).trans hu⟩⟩
  by_contra hn
  have ev : x i = v i := by
    revert hn diff
    cases x i <;> cases v i <;> cases u i <;> decide
  rw [fixed x v ev, hv] at hx
  contradiction

end ChannelGrid

#print axioms ChannelGrid.bit
#print axioms ChannelGrid.coordinate
