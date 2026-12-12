import RankInverseDefs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RankKernel

open Classical

variable {F K R : Type*} [Field F]

/-- Away from 0 and 1 the exceptional scalars are roots of a quadratic.
Given one root x, any other root must be 1 - x. -/
private theorem exists_step [Fintype F] (hq : 4 < Fintype.card F) :
    ∃ u : F, u ≠ 0 ∧ u ≠ 1 ∧ 1 + (u - 1)⁻¹ - u⁻¹ ≠ 0 := by
  have pick (a b : F) : ∃ y : F, y ≠ 0 ∧ y ≠ 1 ∧ y ≠ a ∧ y ≠ b := by
    have h : ({0, 1, a, b} : Finset F).card < (Finset.univ : Finset F).card := by
      rw [Finset.card_univ]
      have h₁ := Finset.card_insert_le (0 : F) {1, a, b}
      have h₂ := Finset.card_insert_le (1 : F) {a, b}
      have h₃ := Finset.card_insert_le a {b}
      rw [Finset.card_singleton] at h₃
      omega
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    exact ⟨y, by simpa using hy⟩
  have good (u : F) (h₀ : u ≠ 0) (h₁ : u ≠ 1) (h : u^2 - u + 1 ≠ 0) :
      1 + (u - 1)⁻¹ - u⁻¹ ≠ 0 := by
    have h' := sub_ne_zero.mpr h₁
    intro he
    apply h
    calc
      _ = (1 + (u - 1)⁻¹ - u⁻¹) * (u * (u - 1)) := by field_simp; ring
      _ = 0 := by rw [he, zero_mul]
  obtain ⟨x, hx₀, hx₁, _, _⟩ := pick 0 1
  by_cases hx : x^2 - x + 1 = 0
  · obtain ⟨y, hy₀, hy₁, hyx, hyx'⟩ := pick x (1 - x)
    refine ⟨y, hy₀, hy₁, good y hy₀ hy₁ ?_⟩
    intro hy
    apply mul_ne_zero (sub_ne_zero.mpr hyx) (sub_ne_zero.mpr hyx')
    calc
      _ = (y^2 - y + 1) - (x^2 - x + 1) := by ring
      _ = 0 := by rw [hy, hx, sub_zero]
  · exact ⟨x, hx₀, hx₁, good x hx₀ hx₁ hx⟩

private def Sparse (x : K → F) : Prop :=
  ∀ i j, x i ≠ 0 → x j ≠ 0 → i = j

private theorem proportional {x y : K → F} (hx : Sparse x) (hy : Sparse y)
    {i : K} (hi : x i ≠ 0) (hj : y i ≠ 0) : ∃ a : F, x = a • y := by
  refine ⟨x i / y i, ?_⟩
  funext j
  by_cases h : j = i
  · subst j
    exact (div_mul_cancel₀ _ hj).symm
  · have hxj : x j = 0 := by_contra fun hn => h (hx j i hn hi)
    have hyj : y j = 0 := by_contra fun hn => h (hy j i hn hj)
    simp [hxj, hyj]

variable (Q : (K → F) →ₗ[F] (R → F))

/-- The sparse representatives above an affine line give three-coordinate
relations. Their inverse words have coefficients reciprocal to the steps. -/
private theorem sparse_mem [Fintype F] [Fintype R] (hQ : Syndromes Q)
    (hq : 4 < Fintype.card F) (hr : 2 ≤ Fintype.card R)
    (c : K → F) (hc : Sparse c) :
    c⁻¹ ∈ Submodule.span F {x : K → F | Q x⁻¹ = 0} := by
  let S := Submodule.span F {x : K → F | Q x⁻¹ = 0}
  by_cases h : Q c = 0
  · exact Submodule.subset_span (show Q c⁻¹⁻¹ = 0 by rw [inv_inv, h])
  obtain ⟨r, hrw⟩ := Function.ne_iff.mp h
  change Q c r ≠ 0 at hrw
  obtain ⟨s, hsr⟩ := Fintype.exists_ne_of_one_lt_card hr r
  let v : R → F := Pi.single s 1
  have vr : v r = 0 := Pi.single_eq_of_ne hsr.symm _
  have vs : v s = 1 := Pi.single_eq_same _ _
  have rep (t : F) : ∃ x : K → F, Q x = v + t • Q c ∧ Sparse x := by
    obtain ⟨x, ⟨hx, hs⟩, _⟩ := hQ 0 (v + t • Q c)
    exact ⟨x, hx, fun i j hi hj => hs i j (Ne.symm hi) (Ne.symm hj)⟩
  choose d hd sd using rep
  have off (t : F) (i : K) (hi : d t i ≠ 0) : c i = 0 := by
    by_contra hj
    obtain ⟨l, hl⟩ := proportional (sd t) hc hi hj
    have eq := hd t
    rw [hl, map_smul] at eq
    have lt : l = t := mul_right_cancel₀ hrw (by
      simpa [vr] using congrFun eq r)
    rw [lt] at eq
    have hv : v = 0 := add_right_cancel (eq.symm.trans (zero_add _).symm)
    exact one_ne_zero (vs.symm.trans (congrFun hv s))
  have apart (a b : F) (hab : a ≠ b) (i : K) (hi : d a i ≠ 0) : d b i = 0 := by
    by_contra hj
    obtain ⟨l, hl⟩ := proportional (sd a) (sd b) hi hj
    have eq := hd a
    rw [hl, map_smul, hd b, smul_add, smul_smul] at eq
    have la : l * b = a := mul_right_cancel₀ hrw (by
      simpa [vr] using congrFun eq r)
    rw [la] at eq
    have lv := add_right_cancel eq
    have l1 : l = 1 := by simpa [vs] using congrFun lv s
    exact hab (by rw [← la, l1, one_mul])
  have step (a b : F) (hab : a ≠ b) :
      (d a)⁻¹ + (b - a)⁻¹ • c⁻¹ - (d b)⁻¹ ∈ S := by
    apply Submodule.subset_span
    change Q ((d a)⁻¹ + (b - a)⁻¹ • c⁻¹ - (d b)⁻¹)⁻¹ = 0
    have inv : ((d a)⁻¹ + (b - a)⁻¹ • c⁻¹ - (d b)⁻¹)⁻¹ =
        d a + (b - a) • c - d b := by
      funext i
      by_cases ha : d a i = 0
      · by_cases hb : d b i = 0
        · simp [ha, hb, mul_comm]
        · simp [ha, off b i hb]
      · simp [apart a b hab i ha, off a i ha]
    rw [inv, map_sub, map_add, map_smul, hd, hd, sub_smul]
    abel
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_step hq
  apply (S.smul_mem_iff hu).mp
  have h01 := step 0 1 zero_ne_one
  have h0u := step 0 u hu₀.symm
  simp only [sub_zero, inv_one, one_smul] at h01 h0u
  have hm := S.sub_mem (S.add_mem h01 (step 1 u hu₁.symm)) h0u
  rw [sub_smul, add_smul, one_smul]
  convert hm using 1
  abel

theorem projective_full [Fintype F] [Fintype K] [Fintype R]
    (Q : (K → F) →ₗ[F] (R → F))
    (hQ : Syndromes Q) (hq : 4 < Fintype.card F) (hr : 2 ≤ Fintype.card R) :
    affineSpan F {x : K → F | Q (fun j => (x j)⁻¹) = 0} = ⊤ := by
  let C := {x : K → F | Q x⁻¹ = 0}
  have h0 : (0 : K → F) ∈ C := by
    have iz : (0 : K → F)⁻¹ = 0 := by ext; simp
    change Q (0 : K → F)⁻¹ = 0
    rw [iz, map_zero]
  change affineSpan F C = ⊤
  rw [← Set.insert_eq_of_mem h0, affineSpan_insert_zero]
  apply AffineSubspace.ext
  intro x
  refine iff_of_true ?_ (by trivial)
  change x ∈ Submodule.span F C
  rw [← Finset.univ_sum_single x]
  apply Submodule.sum_mem
  intro k _
  let y : K → F := Pi.single k (x k)
  have hs : Sparse y⁻¹ := by
    intro i j hi hj
    by_cases hik : i = k
    · by_cases hjk : j = k
      · exact hik.trans hjk.symm
      · simp [y, Pi.single_eq_of_ne hjk] at hj
    · simp [y, Pi.single_eq_of_ne hik] at hi
  simpa only [inv_inv] using sparse_mem Q hQ hq hr y⁻¹ hs

end RankKernel
