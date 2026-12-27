import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel

/-! Difference sets of graphs of injections from a group of exponent two. -/

namespace CayleyEnergy

open Finset
open scoped Classical

variable {J G H : Type*} [Fintype J] [AddCommGroup G] [AddCommGroup H]
variable (u : J → G) (v : J → H)

def diff (p : J × J) : G × H := (u p.1 - u p.2, v p.1 - v p.2)

noncomputable def support : Finset (G × H) := univ.image (diff u v)

noncomputable def quads : Finset ((J × J) × (J × J)) :=
  univ.filter fun q => diff u v q.1 = diff u v q.2

/-- Cauchy–Schwarz for the multiplicities of the differences. -/
theorem energy_lower :
    (Fintype.card J) ^ 4 ≤ (support u v).card * (quads u v).card := by
  let F := fun d : G × H => (univ : Finset (J × J)).filter fun p => diff u v p = d
  have hsum : ∑ d ∈ support u v, (F d).card = Fintype.card J * Fintype.card J := by
    exact (card_eq_sum_card_image (diff u v) univ).symm.trans
      (by rw [card_univ, Fintype.card_prod])
  have henergy : (quads u v).card = ∑ d ∈ support u v, (F d).card ^ 2 := by
    have hh : (quads u v : Set ((J × J) × (J × J))).MapsTo
        (fun q => diff u v q.1) (support u v) :=
      fun q _ => mem_image_of_mem _ (mem_univ q.1)
    rw [card_eq_sum_card_fiberwise hh]
    refine sum_congr rfl fun d _ => ?_
    have heq : (quads u v).filter (fun q => diff u v q.1 = d) = F d ×ˢ F d := by
      ext q
      simp only [F, quads, mem_filter, mem_univ, true_and, mem_product]
      exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩
    rw [heq, card_product, sq]
  have hc := sum_mul_sq_le_sq_mul_sq (support u v) (fun _ => (1 : ℕ))
    (fun d => (F d).card)
  simp only [one_mul, one_pow, sum_const, Nat.nsmul_eq_mul, mul_one, hsum] at hc
  rw [henergy]
  convert hc using 1
  ring

/-- For a quadruple (x,y,x',y'), record the difference x'-y and the endpoint y'. -/
def record (q : (J × J) × (J × J)) : (G × H) × J :=
  (diff u v (q.2.1,q.1.2), q.2.2)

private theorem recover_aux {K : Type*} [AddCommGroup K] (x y z w : K)
    (hd : x - y = z - w) : z - y - w = x - (y + y) := by
  calc
    z - y - w = z - w - y := by abel
    _ = x - y - y := congrArg (fun a => a - y) hd.symm
    _ = x - (y + y) := by abel

private theorem recover (hG : ∀ g : G, g + g = 0) (hu : Function.Injective u)
    {q r : (J × J) × (J × J)}
    (hq : q ∈ quads u v) (hr : r ∈ quads u v)
    (he : record u v q = record u v r) :
    q.1.1 = r.1.1 ∧ v q.1.2 + v q.1.2 = v r.1.2 + v r.1.2 := by
  have hh := (mem_filter.mp hq).2
  have hk := (mem_filter.mp hr).2
  have a := recover_aux (u q.1.1) (u q.1.2) (u q.2.1) (u q.2.2) (congrArg Prod.fst hh)
  have b := recover_aux (u r.1.1) (u r.1.2) (u r.2.1) (u r.2.2) (congrArg Prod.fst hk)
  have c := recover_aux (v q.1.1) (v q.1.2) (v q.2.1) (v q.2.2) (congrArg Prod.snd hh)
  have d := recover_aux (v r.1.1) (v r.1.2) (v r.2.1) (v r.2.2) (congrArg Prod.snd hk)
  rw [hG, sub_zero] at a b
  have hx : q.1.1 = r.1.1 :=
    hu (a.symm.trans ((congrArg (fun t => t.1.1 - u t.2) he).trans b))
  rw [hx] at c
  exact ⟨hx, sub_right_inj.mp
    (c.symm.trans ((congrArg (fun t => t.1.2 - v t.2) he).trans d))⟩

variable [Fintype H]

noncomputable def killed (H : Type*) [AddCommGroup H] [Fintype H] : Finset H :=
  univ.filter fun h => h + h = 0

/-- Subtract the y-coordinate of one chosen quadruple in a record fiber. -/
theorem fiber_bound (hG : ∀ g : G, g + g = 0)
    (hu : Function.Injective u) (hv : Function.Injective v) (d : (G × H) × J) :
    ((quads u v).filter (fun q => record u v q = d)).card ≤ (killed H).card := by
  let S := (quads u v).filter (fun q => record u v q = d)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hs | ⟨w, hw⟩
  · rw [hs, card_empty]
    exact Nat.zero_le _
  have aux {q r} (hq : q ∈ S) (hr : r ∈ S) : record u v q = record u v r :=
    (mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm
  refine card_le_card_of_injOn (fun q => v q.1.2 - v w.1.2) ?_ ?_
  · intro q hq
    have h := (recover u v hG hu (mem_filter.mp hq).1 (mem_filter.mp hw).1 (aux hq hw)).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change v q.1.2 - v w.1.2 + (v q.1.2 - v w.1.2) = 0
    calc
      _ = (v q.1.2 + v q.1.2) - (v w.1.2 + v w.1.2) := by
        simp only [sub_eq_add_neg, neg_add]
        ac_rfl
      _ = 0 := sub_eq_zero.mpr h
  · intro q hq r hr he
    have e := aux hq hr
    have hx := (recover u v hG hu (mem_filter.mp hq).1 (mem_filter.mp hr).1 e).1
    have hy : q.1.2 = r.1.2 := hv (sub_left_inj.mp he)
    have hz : u q.2.1 - u q.1.2 = u r.2.1 - u r.1.2 := congrArg (fun t => t.1.1) e
    rw [hy] at hz
    have hw' : q.2.2 = r.2.2 := (Prod.mk.inj (show
        ((diff u v (q.2.1,q.1.2)), q.2.2) = ((diff u v (r.2.1,r.1.2)), r.2.2) from e)).2
    exact Prod.ext (Prod.ext hx hy) (Prod.ext (hu (sub_left_inj.mp hz)) hw')

theorem energy_upper (hG : ∀ g : G, g + g = 0)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (quads u v).card ≤ (support u v).card * Fintype.card J * (killed H).card := by
  have hh : (quads u v : Set ((J × J) × (J × J))).MapsTo
      (record u v) (↑(support u v ×ˢ (univ : Finset J))) := by
    intro q _
    change (diff u v (q.2.1,q.1.2), q.2.2) ∈ support u v ×ˢ (univ : Finset J)
    exact mem_product.mpr
      ⟨mem_image_of_mem (diff u v) (mem_univ (q.2.1, q.1.2)), mem_univ q.2.2⟩
  rw [card_eq_sum_card_fiberwise hh]
  have h := sum_le_sum (s := support u v ×ˢ (univ : Finset J))
    (fun d _ => fiber_bound u v hG hu hv d)
  simpa only [sum_const, Nat.nsmul_eq_mul, card_product, card_univ] using h

/-- Quantitative obstruction for an injection from a subset of an exponent-two group. -/
theorem difference_bound (hG : ∀ g : G, g + g = 0)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (Fintype.card J) ^ 3 ≤ (support u v).card ^ 2 * (killed H).card := by
  by_cases h : Fintype.card J = 0
  · simp [h]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h)
  calc
    _ = (Fintype.card J) ^ 4 := by ring
    _ ≤ _ := energy_lower u v
    _ ≤ _ := Nat.mul_le_mul_left _ (energy_upper u v hG hu hv)
    _ = _ := by ring

end CayleyEnergy

#print axioms CayleyEnergy.energy_lower
#print axioms CayleyEnergy.fiber_bound
#print axioms CayleyEnergy.energy_upper
#print axioms CayleyEnergy.difference_bound
