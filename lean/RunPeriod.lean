import RunBasic

namespace RunLength

variable {α : Type*} {w : ℕ → α} {n i : ℕ} {r s : Segment}

/-- A cyclic symmetry of one full block would give a smaller period on the run. -/
theorem IsRun.primitive (h : IsRun w n r) (ha : r.a ≤ i) (hb : i + r.p ≤ r.b) :
    Primitive w i r.p := by
  intro j k hj hk hsum hnon hwrap
  -- Extend the shift equality outwards from the nonwrapping part of the block.
  have extend : ∀ m x : ℕ, r.a ≤ x → x + j < r.b → i ≤ x + m → x < i + k + m →
      w x = w (x + j) := by
    intro m
    induction m with
    | zero =>
      intro x _ _ hlo hhi
      have e := hnon (x - i) (by omega)
      rwa [show i + (x - i) = x by omega, show i + j + (x - i) = x + j by omega] at e
    | succ m ih =>
      intro x hx hy hlo hhi
      by_cases left : x < i
      · refine (h.per x hx (by omega)).trans ?_
        by_cases far : x + j < i
        · refine (ih (x + r.p) (by omega) (by omega) (by omega) (by omega)).trans ?_
          rw [show x + r.p + j = x + j + r.p by omega]
          exact (h.per (x + j) (by omega) (by omega)).symm
        · have e := (hwrap (x + j - i) (by omega)).symm
          rwa [show i + k + (x + j - i) = x + r.p by omega,
            show i + (x + j - i) = x + j by omega] at e
      by_cases near : x < i + k + m
      · exact ih x hx hy (by omega) near
      by_cases far : i + r.p ≤ x
      · have e := h.per (x - r.p) (by omega) (by omega)
        rw [show x - r.p + r.p = x by omega] at e
        refine e.symm.trans ((ih (x - r.p) (by omega) (by omega) (by omega) (by omega)).trans ?_)
        have f := h.per (x - r.p + j) (by omega) (by omega)
        rwa [show x - r.p + j + r.p = x + j by omega] at f
      · have e := (hwrap (x - (i + k)) (by omega)).symm
        rw [show i + k + (x - (i + k)) = x by omega] at e
        refine e.trans ?_
        have f := h.per (i + (x - (i + k))) (by omega) (by omega)
        rwa [show i + (x - (i + k)) + r.p = x + j by omega] at f
  have per : Period w r.a r.b j := fun x hx hy => extend (i + x) x hx hy (by omega) (by omega)
  have := h.least j hj per
  omega

private lemma contains_of_overlap (hr : IsRun w n r) (hs : IsRun w n s)
    (he : r.p = s.p) (ha : r.a ≤ i) (hb : i + r.p ≤ r.b)
    (hc : s.a ≤ i) (hd : i + s.p ≤ s.b) : r.a ≤ s.a ∧ s.b ≤ r.b := by
  constructor
  · by_contra h
    apply hr.left (by omega)
    rw [he]
    exact hs.per (r.a - 1) (by omega) (by omega)
  · by_contra h
    apply hr.right (lt_of_lt_of_le (by omega : r.b < s.b) hs.bound)
    have e := hs.per (r.b - r.p) (by omega) (by omega)
    rwa [show r.b - r.p + s.p = r.b by omega] at e

/-- Equal-period runs sharing a whole period have the same endpoints. -/
theorem overlap (hr : IsRun w n r) (hs : IsRun w n s)
    (he : r.p = s.p) (ha : r.a ≤ i) (hb : i + r.p ≤ r.b)
    (hc : s.a ≤ i) (hd : i + s.p ≤ s.b) : r = s := by
  obtain ⟨h₁, h₂⟩ := contains_of_overlap hr hs he ha hb hc hd
  obtain ⟨h₃, h₄⟩ := contains_of_overlap hs hr he.symm hc hd ha hb
  cases r
  cases s
  exact Segment.mk.injEq _ _ _ _ _ _ |>.mpr ⟨le_antisymm h₁ h₃, le_antisymm h₄ h₂, he⟩

theorem IsRun.square (h : IsRun w n r) (hp : 2 ≤ r.p)
    (ha : r.a ≤ i) (hb : i + 2 * r.p ≤ r.b) : Square w i r.p := by
  refine ⟨hp, ?_, h.primitive ha (by omega)⟩
  intro t ht
  rw [show i + r.p + t = i + t + r.p by omega]
  exact h.per (i + t) (by omega) (by omega)

end RunLength
