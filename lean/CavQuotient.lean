import CavSymmetry
import Mathlib.GroupTheory.Index

/-! A binary hyperplane cannot be disjoint from every generator.
The application here is the additive image of x ↦ x + x². -/
namespace BinaryTrade

variable {F Q : Type} [Field F] [CharP F 2] [AddCommGroup Q]

private theorem trivial_of_inversion (f : F →+ Q) (h : ∀ t : F, f t = f t⁻¹)
    {a : F} (ha : f a = 0) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∀ x, f x = 0 := by
  have eq (b : F) : f (a*a / b) = f b := by
    by_cases h0 : b = 0
    · rw [h0,div_zero]
    by_cases he : a+b = 0
    · rw [← CharTwo.add_eq_zero.mp he, mul_div_cancel_right₀ _ ha0]
    have h1 : a⁻¹ + (a+b)⁻¹ = b / (a*(a+b)) := by
      rw [← one_div,← one_div,div_add_div 1 1 ha0 he,one_mul,mul_one,
        add_right_comm,CharTwo.add_self_eq_zero,zero_add]
    have h2 := h (a⁻¹ + (a+b)⁻¹)
    rw [map_add,← h a,← h (a+b),map_add,ha,zero_add,zero_add,h1,inv_div,mul_add,
      add_div,mul_div_cancel_right₀ _ h0,map_add,ha,add_zero] at h2
    exact h2.symm
  have hn : a*a+1 ≠ 0 := by
    intro e
    apply ha1
    rw [← CharTwo.sq_inj, sq,one_pow]
    exact CharTwo.add_eq_zero.mp e
  have all (b : F) : f ((a*a+1) / b) = 0 := by
    rw [add_div,one_div,map_add,eq,← h b,← map_add,CharTwo.add_self_eq_zero,map_zero]
  intro x
  rw [← div_div_cancel₀ (b := x) hn]
  exact all _

private def difference : F →+ F where
  toFun x := x + x^2
  map_zero' := by simp
  map_add' x y := by rw [CharTwo.add_sq,add_add_add_comm]

private theorem kernel_pair : Nat.card (difference (F := F)).ker = 2 := by
  let d : F →+ F := difference
  have iff0 (x : F) : x ∈ d.ker ↔ x = 0 ∨ x = 1 := by
    change x + x^2 = 0 ↔ _
    rw [sq, show x + x*x = x * (1+x) by rw [mul_add,mul_one],
      mul_eq_zero, CharTwo.add_eq_zero, eq_comm (a := (1:F))]
  have z : (0:F) ∈ d.ker := (iff0 _).mpr (.inl rfl)
  have u : (1:F) ∈ d.ker := (iff0 _).mpr (.inr rfl)
  refine (Nat.card_eq_two_iff' (⟨0,z⟩ : d.ker)).mpr ⟨⟨1,u⟩,?_,?_⟩
  · exact fun e => one_ne_zero (congrArg Subtype.val e)
  · rintro ⟨x,hx⟩ hn
    exact Subtype.ext (((iff0 x).mp hx).resolve_left fun e => hn (Subtype.ext e))

variable [Finite F]

private theorem in_image (hsize : 8 ≤ Nat.card F) (ho : Odd (Nat.card Fˣ)) :
    ∃ g : Fˣ, orderOf g = Nat.card Fˣ ∧ (g : F) ∈ (difference (F := F)).range := by
  classical
  let d : F →+ F := difference
  let q := QuotientAddGroup.mk' d.range
  have hc : Nat.card (F ⧸ d.range) = 2 := by
    have a := AddSubgroup.card_ker_mul_card_range d
    have b := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup d.range
    rw [show Nat.card d.ker = 2 from kernel_pair] at a
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (b.symm.trans a.symm)
  obtain ⟨z,hz⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Fˣ)
  by_contra he
  have avoid (x : Fˣ) (hx : orderOf x = Nat.card Fˣ) : q (x : F) ≠ 0 :=
    fun e => he ⟨x,hx,(QuotientAddGroup.eq_zero_iff (x : F)).mp e⟩
  obtain ⟨c,_,hc'⟩ := (Nat.card_eq_two_iff' (0 : F ⧸ d.range)).mp hc
  have hinv := inversion q z hz ho (avoid z hz)
    (fun x hx => (hc' _ (avoid x hx)).trans (hc' _ (avoid z hz)).symm)
  have hc2 : 2 * Nat.card d.range = Nat.card F := by
    rw [← show Nat.card d.ker = 2 from kernel_pair]
    exact AddSubgroup.card_ker_mul_card_range d
  have many : ∃ a : F, a ∈ d.range ∧ a ≠ 0 ∧ a ≠ 1 := by
    by_contra hm
    have h (a : d.range) (ha : a.val ≠ 0) : a.val = 1 :=
      Classical.byContradiction fun h1 => hm ⟨a.val,a.property,ha,h1⟩
    have inj : Function.Injective (fun a : d.range => decide (a.val = 0)) := by
      intro a b heq
      have ab : a.val = 0 ↔ b.val = 0 := by simpa only [decide_eq_decide] using heq
      apply Subtype.ext
      by_cases ha : a.val = 0
      · exact ha.trans (ab.mp ha).symm
      · exact (h a ha).trans (h b (mt ab.mpr ha)).symm
    have small := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at small
    omega
  obtain ⟨a,ha,ha0,ha1⟩ := many
  exact avoid z hz (trivial_of_inversion q hinv ((QuotientAddGroup.eq_zero_iff a).mpr ha)
    ha0 ha1 z)

theorem field_input (hsize : 8 ≤ Nat.card F) (ho : Odd (Nat.card Fˣ)) :
    ∃ x : F, x * (1+x) ≠ 0 ∧ x * (1+x) ≠ 1 ∧
      ∀ t : F, t ≠ 0 → ∃ k : ℕ, (x * (1+x))^k = t := by
  obtain ⟨g,hg,x,hx⟩ := in_image hsize ho
  have eq : x * (1+x) = (g : F) := by
    change x+x^2 = _ at hx
    rw [mul_add,mul_one,← sq,hx]
  refine ⟨x,eq ▸ g.ne_zero,?_,?_⟩
  · intro h
    have e : g = 1 := Units.ext (eq.symm.trans h)
    rw [e,orderOf_one,Nat.card_units] at hg
    omega
  · intro t ht
    have top : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _
      ((Nat.card_zpowers g).trans hg)
    have hm : Units.mk0 t ht ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers,top]
      exact Subgroup.mem_top _
    obtain ⟨n,hn⟩ := hm
    refine ⟨n,?_⟩
    change g^n = Units.mk0 t ht at hn
    rw [eq,← Units.val_pow_eq_pow_val,hn,Units.val_mk0]

end BinaryTrade

#print axioms BinaryTrade.field_input
