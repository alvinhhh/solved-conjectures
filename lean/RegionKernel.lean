import RegionDefs

open Finset SketchLimit

namespace SketchRegion

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V] {n k : ℕ}

theorem one_dep (A : Cube (k + 1) →ₗ[Bit] V) (hv : Fintype.card V ≤ 2 ^ k) :
    ∃ u, A u = 0 ∧ u ≠ 0 := by
  have h : Fintype.card V < Fintype.card (Cube (k + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ]
    have hp : 0 < 2 ^ k := by positivity
    omega
  obtain ⟨x, y, hxy, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt A h
  exact ⟨x - y, by rw [map_sub, heq, sub_self], sub_ne_zero.mpr hxy⟩

theorem two_deps (A : Cube (n + 1) →ₗ[Bit] V) (hv : Fintype.card V ≤ 2 ^ k) (hn : k < n) :
    ∃ u v : Cube (n + 1), A u = 0 ∧ A v = 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
      (univ.filter fun i => u i ≠ 0 ∨ v i ≠ 0).card ≤ k + 2 := by
  have hkn : k + 2 ≤ n + 1 := by omega
  let pad : Cube (k + 2) →ₗ[Bit] Cube (n + 1) :=
    { toFun := fun x i => if h : i.val < k + 2 then x ⟨i.val, h⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases h : i.val < k + 2 <;> simp [h]
      map_smul' := by
        intro a x
        funext i
        by_cases h : i.val < k + 2 <;> simp [h] }
  have inj : Function.Injective pad := by
    intro x y h
    funext i
    simpa [pad, i.isLt] using congrFun h (i.castLE hkn)
  let B := A.comp pad
  have hcard : Fintype.card V ≤ 2 ^ (k + 1) := by
    rw [pow_succ]
    omega
  obtain ⟨x, hx, hxn⟩ := one_dep B hcard
  -- Forcing a nonzero coordinate of x to vanish gives a distinct dependence.
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxn
  have hp : Fintype.card (V × Bit) ≤ 2 ^ (k + 1) := by
    rw [Fintype.card_prod, ZMod.card, pow_succ]
    exact Nat.mul_le_mul_right 2 hv
  obtain ⟨y, hy, hyn⟩ := one_dep (B.prod (LinearMap.proj i)) hp
  have hxy : x ≠ y := by
    intro h
    apply hi
    rw [h]
    exact congrArg Prod.snd hy
  refine ⟨pad x, pad y, hx, congrArg Prod.fst hy, ?_, ?_, inj.ne hxy, ?_⟩
  · simpa only [map_zero] using inj.ne hxn
  · simpa only [map_zero] using inj.ne hyn
  · have hc : (univ.map (Fin.castLEEmb hkn)).card = k + 2 := by simp
    refine le_trans (card_le_card ?_) hc.le
    intro j hj
    by_cases h : j.val < k + 2
    · exact mem_map.mpr ⟨⟨j.val, h⟩, mem_univ _, rfl⟩
    · simp [pad, h] at hj

end SketchRegion
