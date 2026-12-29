import HallTranslations

/-! A difference test for every complement. Each difference can be dilated
independently, in the opposite factor, before testing for coincidences. -/

namespace HallShift

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    {f : P → Q} {b : Q → P}

def Separated (f : P → Q) (b : Q → P) : Prop :=
  ∀ x x' y y', x - x' = b y - b y' → y - y' = f x - f x' → y = y'

def Avoid (f : P → Q) (b : Q → P) : Prop :=
  ∀ x x' y y' (n : ℕ), x - x' = b y - b y' → y - y' = n • (f x - f x') → y = y'

theorem Separated.flip (h : Separated f b) : Separated b f := by
  intro y y' x x' hy hx
  have e := h x x' y y' hx hy
  rw [e, sub_self] at hx
  exact sub_eq_zero.mp hx

theorem Avoid.separated (h : Avoid f b) : Separated f b := by
  intro x x' y y' ex ey
  exact h x x' y y' 1 ex (by rw [one_smul,ey])

theorem separation [Fintype Q] :
    Code (steps f) (graph b) ↔ Separated f b := by
  rw [row_iff]
  constructor
  · intro h x x' y y' hx hy
    let t := b y - x
    have he : b y - t = x := sub_sub_cancel _ _
    have he' : b y' - t = x' := by
      rw [← sub_eq_zero,sub_right_comm,show b y' - x' = b y - x from
        (sub_eq_sub_iff_sub_eq_sub.mpr hx.symm).symm,sub_self]
    apply (h t).injective
    rw [row,row,he,he']
    exact sub_eq_sub_iff_sub_eq_sub.mpr hy
  · intro h t
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro y y' e
    apply h (b y - t) (b y' - t)
    · rw [sub_sub_sub_cancel_right]
    · exact sub_eq_sub_iff_sub_eq_sub.mp e

variable [Fintype P] [Fintype Q]

theorem avoidance (cop : (Fintype.card P).Coprime (Fintype.card Q)) :
    Code (steps f) (graph b) ↔ Avoid f b := by
  constructor
  · intro h x x' y y' n hx hy
    have e := separation.mp (second_only h cop n)
    apply e x x' y y' hx
    rwa [← smul_sub]
  · exact fun h => separation.mpr h.separated

theorem swap_code (h : Code (steps f) (graph b)) : Code (steps b) (graph f) :=
  separation.mpr (separation.mp h).flip

theorem both_sides (cop : (Fintype.card P).Coprime (Fintype.card Q)) :
    Code (steps f) (graph b) ↔
      ∀ x x' y y' (n m : ℕ), x - x' = m • (b y - b y') →
        y - y' = n • (f x - f x') → y = y' := by
  constructor
  · intro h x x' y y' n m hx hy
    have g := swap_code (second_only (swap_code h) cop.symm m)
    apply (avoidance cop).mp g x x' y y' n _ hy
    rwa [← smul_sub]
  · intro h
    apply (avoidance cop).mpr
    intro x x' y y' n hx hy
    exact h x x' y y' n 1 (by rwa [one_smul]) hy

end HallShift
