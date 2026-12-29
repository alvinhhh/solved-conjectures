import ColourGraph

namespace ColourPatch

variable {V U C : Type} [DecidableEq V] [Fintype U] [DecidableEq C]
variable {G : SimpleGraph V} {p : U → V} {f g : U → C} {s : Finset C}

/-- Properness of the original colouring ensures that removing a copy
removes its vertex from the old colour class. -/
theorem support_change (hf : Proper G p f) {x : U} (hd : f x ≠ g x)
    (hr : ∀ y, y ≠ x → f y = g y) :
    uses p g (f x) = (uses p f (f x)).erase (p x) ∧
    uses p g (g x) = insert (p x) (uses p f (g x)) ∧
    ∀ l, l ≠ f x → l ≠ g x → uses p g l = uses p f l := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    rw [Finset.mem_erase]
    constructor
    · intro hv
      obtain ⟨y, hy, rfl⟩ := mem_uses.mp hv
      have hne : y ≠ x := fun h => hd (hy.symm.trans (congrArg g h))
      have he := (hr y hne).trans hy
      exact ⟨fun h => hne ((hf y x he).1 h), mem_uses.mpr ⟨y, he, rfl⟩⟩
    · rintro ⟨hne, hv⟩
      obtain ⟨y, hy, rfl⟩ := mem_uses.mp hv
      have h : y ≠ x := fun e => hne (congrArg p e)
      exact mem_uses.mpr ⟨y, (hr y h).symm.trans hy, rfl⟩
  · ext v
    rw [Finset.mem_insert]
    constructor
    · intro hv
      obtain ⟨y, hy, rfl⟩ := mem_uses.mp hv
      by_cases h : y = x
      · exact Or.inl (congrArg p h)
      · exact Or.inr (mem_uses.mpr ⟨y, (hr y h).trans hy, rfl⟩)
    · rintro (rfl | hv)
      · exact mem_uses.mpr ⟨x, rfl, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_uses.mp hv
        have h : y ≠ x := fun e => hd ((congrArg f e).symm.trans hy)
        exact mem_uses.mpr ⟨y, (hr y h).symm.trans hy, rfl⟩
  · intro l hlf hlg
    ext v
    constructor
    · intro hv
      obtain ⟨y, hy, rfl⟩ := mem_uses.mp hv
      have h : y ≠ x := fun e => hlg (hy.symm.trans (congrArg g e))
      exact mem_uses.mpr ⟨y, (hr y h).trans hy, rfl⟩
    · intro hv
      obtain ⟨y, hy, rfl⟩ := mem_uses.mp hv
      have h : y ≠ x := fun e => hlf (hy.symm.trans (congrArg f e))
      exact mem_uses.mpr ⟨y, (hr y h).symm.trans hy, rfl⟩

theorem project_move (hm : Move G p f g) (hs : ∀ x, f x ∈ s) (ht : ∀ x, g x ∈ s) :
    Step (Independent G) s (uses p f) (uses p g) := by
  obtain ⟨hf, hg, x, hd, hr⟩ := hm
  obtain ⟨he, hi, ho⟩ := support_change hf hd hr
  refine ⟨f x, hs x, g x, ht x, p x, mem_uses.mpr ⟨x, rfl, rfl⟩, hd, ?_, ?_, ?_, he, hi, ho⟩
  · intro hv
    obtain ⟨y, hy, hp⟩ := mem_uses.mp hv
    have h : y ≠ x := fun e => hd ((congrArg f e).symm.trans hy)
    exact h ((hg y x ((hr y h).symm.trans hy)).1 hp)
  · rw [← he]
    exact uses_independent hg (f x)
  · rw [← hi]
    exact uses_independent hg (g x)

end ColourPatch
