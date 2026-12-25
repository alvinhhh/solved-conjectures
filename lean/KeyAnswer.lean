import KeyClasses
import Mathlib.Data.Fintype.Card

namespace VanReesKey

/-- The exponent condition of Theorem 1(4), on every loop isotope. -/
def AllCubes {P : Type} (m : P → P → P) : Prop :=
  Latin m ∧ ∀ (X : Type) (n : X → X → X) (e : X), Isotopic m n → LoopLaw n e →
    ∀ x, n x (n x x) = e ∧ n (n x x) x = e

theorem all_cubes {P : Type} {m : P → P → P} (h : VanRees m) : AllCubes m := by
  refine ⟨h.1, ?_⟩
  intro X n e iso loopN x
  have h3 := h.2 X n e iso loopN x e
  rw [(loopN.2 x).1, (loopN.2 x).2] at h3
  exact h3

/-- Apply the exponent law in the principal isotope with unit m y z. -/
theorem row_of_cubes {P : Type} {m : P → P → P} (h : AllCubes m) : Row m := by
  intro x y z a b ha hb
  let A := Equiv.ofBijective (fun p => m p z) (h.1 z).2
  let B := Equiv.ofBijective (m y) (h.1 y).1
  let n := fun u v => m (A.symm u) (B.symm v)
  have rel (u v : P) : n (A u) (B v) = m u v := by simp [n]
  have i : Isotopic m n := ⟨A, B, Equiv.refl P, rel⟩
  have lp : LoopLaw n (m y z) := by
    constructor
    · intro u
      exact ⟨(h.1 (A.symm u)).1.comp B.symm.bijective,
        (h.1 (B.symm u)).2.comp A.symm.bijective⟩
    · intro u
      constructor
      · obtain ⟨v,rfl⟩ := B.surjective u
        exact rel y v
      · obtain ⟨v,rfl⟩ := A.surjective u
        exact rel v z
  have h3 := (h.2 P n (m y z) i lp (A x)).1
  have aux : B a = A x := ha
  have h₁ : n (A x) (A x) = m x a := by rw [← rel x a, aux]
  have h₂ : n (A x) (B b) = m y z := (rel x b).trans hb
  exact h₁.symm.trans ((lp.1 (A x)).1.injective (h3.trans h₂.symm))

theorem key_all_cubes (k : Point) : AllCubes (key k) ↔ k.1 = 0 :=
  ⟨fun h => (row_key k).1 (row_of_cubes h),
   fun h => all_cubes (steiner_van_rees (key_stein k) ((row_key k).2 h))⟩

theorem class_sizes :
    Fintype.card {k : Point // k.1 = 0} = 27 ∧
    Fintype.card {k : Point // k.1 ≠ 0} = 54 := by
  let E : {k : Point // k.1 = 0} ≃ F × F × F :=
    { toFun := fun k => k.val.2
      invFun := fun t => ⟨(0,t), rfl⟩
      left_inv := by rintro ⟨⟨a,t⟩,h⟩; change a = 0 at h; subst a; rfl
      right_inv := fun _ => rfl }
  have hs : Fintype.card {k : Point // k.1 = 0} = 27 := by
    rw [Fintype.card_congr E]
    simp [F, ZMod.card]
  refine ⟨hs, ?_⟩
  change Fintype.card {k : Point // ¬ k.1 = 0} = 54
  rw [Fintype.card_subtype_compl (fun k : Point => k.1 = 0), size, hs]

/-- A negative answer to both parts of Problem 5. -/
theorem problem_five :
    Fintype.card Point = 81 ∧ LoopLaw mul 0 ∧ AllCubes mul ∧
    (∀ p q, mul p (ld p q) = q ∧ ld p (mul p q) = q ∧
      mul (rd p q) q = p ∧ rd (mul p q) q = p) ∧
    (∀ k, Steiner (key k)) ∧
    (0 : Point) ≠ second ∧
    ¬ Isomorphic (key 0) (key second) ∧ ¬ Isotopic (key 0) (key second) := by
  have hn : ¬ Isotopic (key 0) (key second) := by
    intro h
    have e := ((isotopy_iff 0 second).1 h).1 rfl
    exact one_ne_zero (α := F) e
  exact ⟨size, loop_law, all_cubes van_rees,
    fun p q => ⟨mul_ld p q, ld_mul p q, mul_rd p q, rd_mul p q⟩,
    key_stein, by decide +kernel, fun h => hn (iso_isotopy h), hn⟩

theorem classification (k l : Point) :
    (AllCubes (key k) ↔ k.1 = 0) ∧
    (Isotopic (key k) (key l) ↔ (k.1 = 0 ↔ l.1 = 0)) ∧
    (Isomorphic (key k) (key l) ↔ (k.1 = 0 ↔ l.1 = 0)) :=
  ⟨key_all_cubes k, isotopy_iff k l, isomorphism_iff k l⟩

end VanReesKey

#print axioms VanReesKey.AllCubes
#print axioms VanReesKey.all_cubes
#print axioms VanReesKey.row_of_cubes
#print axioms VanReesKey.key_all_cubes
#print axioms VanReesKey.class_sizes
#print axioms VanReesKey.problem_five
#print axioms VanReesKey.classification
