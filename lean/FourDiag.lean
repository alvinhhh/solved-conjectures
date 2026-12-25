import FourBase
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! A conventional diagonal is a four-element set whose coordinate
projections are all injective. Each such set has exactly 24 orderings. -/

noncomputable section
namespace FourPerm

def diagonals (d : ℕ) : Finset (Finset (X d)) :=
  Finset.univ.filter fun S => S.card = 4 ∧
    ∀ i : Fin d, ∀ x ∈ S, ∀ y ∈ S, x i = y i → x = y

private abbrev SymbolCode := V × NZ × Fin 2

private def row (a : SymbolCode) : Fin 4 → V :=
  let v := a.1
  let n := a.2.1.val
  let w := v + turn n + (if a.2.2 = 0 then 0 else n)
  ![v, v + n, w, w + n]

private theorem row_distinct : ∀ (a : SymbolCode) (i j : Fin 4), row a i = row a j → i = j := by
  decide

private theorem bit_inj : ∀ (n : NZ) (b c : Fin 2),
    (if b = 0 then (0 : V) else n.val) = (if c = 0 then 0 else n.val) → b = c := by
  decide

private theorem row_inj : Function.Injective row := by
  rintro ⟨v, n, b⟩ ⟨w, m, c⟩ h
  have hv : v = w := congrFun h 0
  subst w
  have h₁ : v + n.val = v + m.val := congrFun h 1
  have hn : n = m := Subtype.ext (add_left_cancel h₁)
  subst m
  have h₂ : v + turn n.val + (if b = 0 then 0 else n.val) =
      v + turn n.val + (if c = 0 then 0 else n.val) := congrFun h 2
  have hb := bit_inj n b c (add_left_cancel h₂)
  subst c
  rfl

private def rowEquiv (a : SymbolCode) : Fin 4 ≃ V :=
  Equiv.ofBijective (row a) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun i j => row_distinct a i j, by decide⟩)

/-- The 4 × 3 × 2 codes already account for all 4! permutations. -/
private theorem row_onto : Function.Surjective rowEquiv := by
  apply ((Fintype.bijective_iff_injective_and_card rowEquiv).2 ?_).2
  constructor
  · intro a b h
    exact row_inj (congrArg (fun e : Fin 4 ≃ V => e.toFun) h)
  · rw [Fintype.card_equiv (rowEquiv (0, ⟨(0, 1), by decide⟩, 0))]
    decide

variable {d : ℕ}

private abbrev Codes (d : ℕ) := Dir d × X d × Mask d

private def pack (p : Codes d) : Fin 4 → X d :=
  fun j i => row (p.2.1 i, p.1 i, p.2.2 i) j

private theorem pack_inj : Function.Injective (pack (d := d)) := by
  intro p q h
  have hc (i : Fin d) : (p.2.1 i, p.1 i, p.2.2 i) = (q.2.1 i, q.1 i, q.2.2 i) :=
    row_inj (funext fun j => congrFun (congrFun h j) i)
  exact Prod.ext (funext fun i => congrArg (fun c => c.2.1) (hc i))
    (Prod.ext (funext fun i => congrArg Prod.fst (hc i))
      (funext fun i => congrArg (fun c => c.2.2) (hc i)))

private theorem pack_surj {u : Fin 4 → X d}
    (hu : ∀ i : Fin d, Function.Injective fun j => u j i) : ∃ p, pack p = u := by
  let f (i : Fin d) : Fin 4 ≃ V :=
    Equiv.ofBijective (fun j => u j i) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨hu i, by decide⟩)
  let c (i : Fin d) := Classical.choose (row_onto (f i))
  refine ⟨(fun i => (c i).2.1, fun i => (c i).1, fun i => (c i).2.2), ?_⟩
  funext j i
  have he : rowEquiv (c i) = f i := Classical.choose_spec (row_onto (f i))
  exact congrArg (fun e : Fin 4 ≃ V => e j) he

private theorem pack_distinct (hd : 0 < d) (p : Codes d) : Function.Injective (pack p) := by
  intro j k hjk
  let i : Fin d := ⟨0, hd⟩
  exact row_distinct (p.2.1 i, p.1 i, p.2.2 i) j k (congrFun hjk i)

private def points (p : Codes d) : Finset (X d) := Finset.univ.image (pack p)

private theorem points_mem (hd : 0 < d) (p : Codes d) : points p ∈ diagonals d := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [points, Finset.card_image_of_injective _ (pack_distinct hd p),
      Finset.card_univ, Fintype.card_fin]
  · intro i x hx y hy he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg (pack p) (row_distinct (p.2.1 i, p.1 i, p.2.2 i) j k he)

/-- A code in the fiber over S orders the four points of S. -/
private def numbering (hd : 0 < d) (p : Codes d) (S : Finset (X d))
    (he : points p = S) : Fin 4 ≃ ↥S :=
  let f : Fin 4 → ↥S := fun j => ⟨pack p j, by
    rw [← he]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  Equiv.ofBijective f (by
    constructor
    · intro j k hjk
      exact pack_distinct hd p (congrArg Subtype.val hjk)
    · intro x
      have hx : x.val ∈ points p := he.symm ▸ x.property
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
      exact ⟨j, Subtype.ext hj⟩)

/-- The codes giving exactly S correspond bijectively to its numberings. -/
private theorem card_orders (hd : 0 < d) (S : Finset (X d)) (hS : S ∈ diagonals d) :
    (Finset.univ.filter fun p : Codes d => points p = S).card = 24 := by
  have hdiag := (Finset.mem_filter.mp hS).2
  calc
    _ = (Finset.univ : Finset (Fin 4 ≃ ↥S)).card := by
      refine Finset.card_bij
        (fun p hp => numbering hd p S (Finset.mem_filter.mp hp).2)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p hp q hq he
        exact pack_inj (funext fun j => congrArg (fun f : Fin 4 ≃ ↥S => (f j).val) he)
      · intro f _
        have h : ∀ i : Fin d, Function.Injective fun j => (f j).val i := by
          intro i j k hjk
          exact f.injective (Subtype.ext (hdiag.2 i _ (f j).property _ (f k).property hjk))
        obtain ⟨p, hp⟩ := pack_surj (u := fun j => (f j).val) h
        have he : points p = S := by
          ext x
          rw [points, hp, Finset.mem_image]
          constructor
          · rintro ⟨j, _, rfl⟩
            exact (f j).property
          · intro hx
            obtain ⟨j, hj⟩ := f.surjective ⟨x, hx⟩
            exact ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, ?_⟩
        exact Equiv.ext (fun j => Subtype.ext (congrFun hp j))
    _ = 24 := by
      let e : Fin 4 ≃ ↥S :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hdiag.1)).symm
      rw [Finset.card_univ, Fintype.card_equiv e, Fintype.card_fin]
      decide

private theorem ordered_eq (hd : 0 < d) (A : X d → ℝ) :
    ordered A = ∑ p : Codes d, ∏ x ∈ points p, A x := by
  unfold ordered
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  rw [points, Finset.prod_image (pack_distinct hd (h, x, t)).injOn, Fin.prod_univ_four,
    mul_assoc _ _ (A (pack (h, x, t) 3))]
  rfl

/-- Dividing the ordered sum by 24 counts each diagonal once. -/
theorem permanent_eq (hd : 0 < d) (A : X d → ℝ) :
    permanent A = ∑ S ∈ diagonals d, ∏ x ∈ S, A x := by
  rw [permanent, ordered_eq hd, div_eq_iff (by norm_num : (24 : ℝ) ≠ 0),
    ← Finset.sum_fiberwise_of_maps_to (g := points)
      (s := Finset.univ) (t := diagonals d) (fun p _ => points_mem hd p),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS => ?_
  calc
    _ = ∑ _p ∈ Finset.univ.filter (fun p : Codes d => points p = S), ∏ x ∈ S, A x := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    _ = _ := by
      rw [Finset.sum_const, card_orders hd S hS, nsmul_eq_mul, mul_comm]
      norm_num

end FourPerm

#print axioms FourPerm.diagonals
#print axioms FourPerm.permanent_eq
