import BobFacts

set_option autoImplicit false
set_option warningAsError true

namespace BobGame
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]

omit [Fintype I] in
theorem paint_facts (π : V → I) (x : V → Option C) (hx : Proper π x) : PaintFacts π x := by
  have mem_unused (y : V → Option C) (d : C) :
      d ∈ unused y ↔ ∀ w, y w ≠ some d := by
    simp [unused]
  have palette (v : V) (c : C) (hv : x v = none) :
      unused (paint x v c) = (unused x).erase c := by
    ext d
    rw [Finset.mem_erase, mem_unused, mem_unused]
    constructor
    · intro hd
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact hd v (by simp [paint])
      · intro w
        by_cases hw : w = v
        · subst w
          simp [hv]
        · simpa [paint, hw] using hd w
    · rintro ⟨hne, hd⟩ w
      by_cases hw : w = v
      · subst w
        simpa [paint] using Ne.symm hne
      · simpa [paint, hw] using hd w
  constructor
  · intro v c h u w d hu hw
    by_cases huv : u = v
    · subst u
      have hcd : c = d := by simpa [paint] using hu
      subst d
      by_cases hwv : w = v
      · exact congrArg π hwv.symm
      · exact (h.2 w (by simpa [paint, hwv] using hw)).symm
    · have hu' : x u = some d := by simpa [paint, huv] using hu
      by_cases hwv : w = v
      · subst w
        have hcd : c = d := by simpa [paint] using hw
        subst d
        exact h.2 u hu'
      · exact hx u w d hu' (by simpa [paint, hwv] using hw)
  · intro v c h
    have hv : v ∈ blanks x := by simp [blanks, h.1]
    have hb : blanks (paint x v c) = (blanks x).erase v := by
      ext w
      unfold blanks
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
      by_cases hw : w = v
      · subst w
        simp [paint]
      · simp [paint, hw]
    rw [hb]
    exact (Finset.card_erase_add_one hv).symm
  · intro v c h hc
    rw [palette v c h.1]
    exact (Finset.card_erase_add_one hc).symm
  · intro v c h hc
    rw [palette v c h.1, Finset.erase_eq_of_notMem hc]
  · intro v c hv hc
    exact ⟨hv, fun w hw => ((mem_unused x c).mp hc w hw).elim⟩
  · intro v hv
    obtain ⟨hb, w, c, hw, hc⟩ := Finset.mem_filter.mp hv
    refine ⟨c, ⟨(Finset.mem_filter.mp hb).2, ?_⟩, ?_⟩
    · intro u hu
      exact (hx u w c hu hc).trans hw
    · intro h
      exact (mem_unused x c).mp h w hc
  · intro v c h ho
    apply (mem_unused x c).mpr
    intro w hw
    exact ho ⟨w, c, h.2 w hw, hw⟩

end BobGame
