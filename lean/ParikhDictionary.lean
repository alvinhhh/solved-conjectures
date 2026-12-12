import ParikhBasic

/-! Target equations characterize a matrix class. -/
namespace ParikhDistance

theorem classify_target {u N : ℕ} {w : Word} (h : Target u N w) (z : Word) :
    Same w z ↔ Target u N z := by
  simp only [Same, signature, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, hc, hd, hab, hbc, hcd, habc, hbcd, habcd⟩
    constructor
    · exact ha.symm.trans h.na
    · exact hb.symm.trans h.nb
    · exact hc.symm.trans h.nc
    · exact hd.symm.trans h.nd
    · exact hab.symm.trans h.nab
    · rw [← hcd]; exact h.ncd
    · rw [← hbc]; exact h.nbc
    · rw [← habc]; exact h.nabc
    · rw [← hbcd]; exact h.nbcd
    · rw [← habcd]; exact h.nabcd
  · intro hz
    exact ⟨h.na.trans hz.na.symm, h.nb.trans hz.nb.symm, h.nc.trans hz.nc.symm,
      h.nd.trans hz.nd.symm, h.nab.trans hz.nab.symm,
      Nat.add_right_cancel (h.nbc.trans hz.nbc.symm), h.ncd.trans hz.ncd.symm,
      Nat.add_right_cancel (h.nabc.trans hz.nabc.symm),
      Nat.add_right_cancel (h.nbcd.trans hz.nbcd.symm),
      Nat.add_right_cancel (h.nabcd.trans hz.nabcd.symm)⟩

theorem ham_comm (w z : Word) : ham w z = ham z w := by
  induction w generalizing z with
  | nil => cases z <;> rfl
  | cons x w ih =>
    cases z with
    | nil => rfl
    | cons y z =>
      rw [ham, ham, ih z]
      by_cases h : x = y
      · subst y
        rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

end ParikhDistance
