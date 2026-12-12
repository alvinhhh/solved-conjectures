import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.LinearCombination

namespace RankKernel

variable {F : Type*} [Field F]

private def shift (f : Equiv.Perm F) (a u : F) : F :=
  f (f.symm u + a) - f a

private theorem shift_add (f : Equiv.Perm F)
    (ht : ∀ x y z a : F, f x + f y = f z →
      f (x+a) + f (y+a) = f (z+a) + f a) (a u v : F) :
    shift f a (u+v) = shift f a u + shift f a v := by
  have h := ht (f.symm u) (f.symm v) (f.symm (u+v)) a (by simp)
  dsimp only [shift]
  linear_combination -h

private theorem shift_comp (f : Equiv.Perm F)
    (ht : ∀ x y z a : F, f x + f y = f z →
      f (x+a) + f (y+a) = f (z+a) + f a) (a b u : F) :
    shift f b (shift f a u) = shift f (a+b) u := by
  have h := shift_add f ht b (shift f a u) (f a)
  dsimp only [shift] at h ⊢
  simp only [sub_add_cancel, f.symm_apply_apply] at h
  rw [add_assoc] at h
  linear_combination -h

private abbrev shiftAction (f : Equiv.Perm F) (hf : f 0 = 0)
    (ht : ∀ x y z a : F, f x + f y = f z →
      f (x+a) + f (y+a) = f (z+a) + f a) :
    MulAction (Multiplicative F) F where
  smul a u := shift f a.toAdd u
  one_smul u := by
    change f (f.symm u + 0) - f 0 = u
    simp [hf]
  mul_smul a b u := by
    change shift f (a.toAdd + b.toAdd) u = shift f a.toAdd (shift f b.toAdd u)
    rw [shift_comp f ht, add_comm]

/-- Preservation of additive triples under scaling and translation forces additivity. -/
theorem additive_symbol [Fintype F] (f : Equiv.Perm F) (hf : f 0 = 0)
    (hs : ∀ x y z a : F, f x + f y = f z →
      f (a*x) + f (a*y) = f (a*z))
    (ht : ∀ x y z a : F, f x + f y = f z →
      f (x+a) + f (y+a) = f (z+a) + f a)
    (x y : F) : f (x+y) = f x + f y := by
  classical
  let : MulAction (Multiplicative F) F := shiftAction f hf ht
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  let : Fact (ringChar F).Prime := ⟨hp⟩
  have hgroup : IsPGroup (ringChar F) (Multiplicative F) :=
    IsPGroup.of_card (by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative] using hcard)
  have hdiv : ringChar F ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self _ n.ne_zero
  have hzero : (0 : F) ∈ MulAction.fixedPoints (Multiplicative F) F := by
    apply MulAction.mem_fixedPoints.mpr
    intro a
    change shift f a.toAdd 0 = 0
    have hsymm : f.symm 0 = 0 := f.injective (by simp [hf])
    simp [shift, hsymm]
  obtain ⟨u, hu, hne⟩ :=
    hgroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point F hdiv hzero
  let c := f.symm u
  have hc : c ≠ 0 := by
    intro h
    apply hne
    simpa [c, hf] using (congrArg f h).symm
  have hbase (b : F) : f c + f b = f (c+b) := by
    have h := MulAction.mem_fixedPoints.mp hu (Multiplicative.ofAdd b)
    change f (c+b) - f b = u at h
    have hfc : f c = u := f.apply_symm_apply u
    rw [← hfc] at h
    exact (sub_eq_iff_eq_add.mp h).symm
  by_cases hx : x = 0
  · simp [hx, hf]
  · have h := hs c (y*c/x) (c+y*c/x) (x/c) (hbase (y*c/x))
    have hleft : x/c*c = x := by field_simp
    have hright : x/c*(y*c/x) = y := by field_simp
    have hsum : x/c*(c+y*c/x) = x+y := by rw [mul_add, hleft, hright]
    rw [hleft, hright, hsum] at h
    exact h.symm

end RankKernel
