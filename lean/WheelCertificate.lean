import WheelSchedule
import PowerConclusion

/-! Every finite word supplies all the inputs of the envelope estimate.
The stopping order and its two decompositions use no hypothesis on
the complexity profile or on the number of symbols. -/
noncomputable section
namespace RationalPower.Wheels
open Balance Circuits Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {w : ℕ → α} {n j i H A D x y s : ℕ}
  {S T : Finset (Template α)} {u v z t : Template α}


theorem certificate (w : ℕ → α) (n : ℕ) {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1) :
    Certificate w n φ := by
  obtain ⟨S,h,hcov⟩ := covered w n
  obtain ⟨H,g,stop⟩ := h.stop
  have cap : (Fac w n H).card ≤ n+1 :=
    ((card_image_le (s:=range (n+1-H)) (f:=fun i => block w i H)).trans_eq (card_range (n+1-H))).trans (Nat.sub_le _ _)
  let A := n+1-(Fac w n H).card
  have ha : A + (Fac w n H).card = n+1 := Nat.sub_add_cancel cap
  refine ⟨S.toList,H,A,(Fac w n H).card,hcov,?_,g.bound,ha,rfl,?_,
    h.rank_bill,h.vanish,fun _ => ⟨g.schedule hp he,g.finish ha stop⟩⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    have good := h.ok u (mem_toList.mp hu)
    exact ⟨good.basic.pos,good.bound⟩
  · exact fun _ hj => g.growth (mem_Ico.mp hj).2

theorem ordered_upper (w : ℕ → α) (n : ℕ) :
    (rp w n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) / 14 * ((n : ℝ) + 1)^2 +
      ((n : ℝ) - (Fac w n 1).card) / 2 := by
  have a := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have b := Real.sqrt_nonneg 5
  exact conditional_upper w n (certificate w n (by nlinarith only [a,b]) (by linarith only [a]))

end RationalPower.Wheels

#print axioms RationalPower.Wheels.certificate
#print axioms RationalPower.Wheels.ordered_upper
