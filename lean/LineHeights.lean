import LineInterface

namespace SplcMarket.Binary
open KuhnLine Codec

theorem request_length (r : Request) :
    (request.put r).length = r.buyers + 1 + (r.goods + 1 + (r.slots + 1 +
      ((fraction.put r.error).length + ((fraction.put r.market.B).length +
        (((fraction.vec r.buyers).put r.market.budget).length +
         (((curve r.buyers r.goods r.slots).put r.market.len).length +
          ((curve r.buyers r.goods r.slots).put r.market.rate).length)))))) := by
  change (count.put r.buyers ++ (count.put r.goods ++ (count.put r.slots ++
    (fraction.put r.error ++ (fraction.put r.market.B ++
      ((fraction.vec r.buyers).put r.market.budget ++
        ((curve r.buyers r.goods r.slots).put r.market.len ++
         (curve r.buyers r.goods r.slots).put r.market.rate))))))).length = _
  simp only [List.length_append,count_length]

theorem dimensions_le {L : ℕ} {r : Request} (s : (request.put r).length ≤ L) :
    r.buyers ≤ L ∧ r.goods ≤ L ∧ r.slots ≤ L := by
  rw [request_length] at s
  omega

theorem curve_le {N M k : ℕ} (v : Curve N M k) (i : Fin N) (j : Fin M) (t : Fin k) :
    (fraction.put (v i j t)).length ≤ ((curve N M k).put v).length :=
  (fraction.length_le_vec (v i j) t).trans (((fraction.vec k).length_le_vec (v i) j).trans
    (((fraction.vec k).vec M).length_le_vec v i))

def envelope (L : ℕ) := 2^(L+2)

theorem sized_of_length {L : ℕ} {a : ℚ} (h : (fraction.put a).length ≤ L) :
    Sized (envelope L) 1 a := by
  obtain ⟨b,c⟩ := from_length h
  have e : 2^L ≤ envelope L := Nat.pow_le_pow_right (by decide) (Nat.le_add_right L 2)
  constructor <;> rw [pow_one] <;> omega

theorem input_heights {L : ℕ} {r : Request} (s : (request.put r).length ≤ L) :
    r.market.InputSize r.error (envelope L) ∧
    ∀ i j t, Sized (envelope L) 1 (r.market.len i j t) := by
  obtain ⟨hb,hg,hk⟩ := dimensions_le s
  have e : L ≤ envelope L :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right L 2))
  rw [request_length] at s
  constructor
  · refine ⟨?_,?_,?_,hk.trans e,?_,?_,?_⟩
    · exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ L+2 by omega)
    · rw [Fintype.card_fin]; exact hb.trans e
    · rw [Fintype.card_fin]; exact hg.trans e
    · intro i
      exact sized_of_length ((fraction.length_le_vec r.market.budget i).trans (by omega))
    · intro i j t
      exact sized_of_length ((curve_le r.market.rate i j t).trans (by omega))
    exact sized_of_length (by omega)
  intro i j t
  exact sized_of_length ((curve_le r.market.len i j t).trans (by omega))

end SplcMarket.Binary

#print axioms SplcMarket.Binary.request_length
#print axioms SplcMarket.Binary.dimensions_le
#print axioms SplcMarket.Binary.curve_le
#print axioms SplcMarket.Binary.envelope
#print axioms SplcMarket.Binary.sized_of_length
#print axioms SplcMarket.Binary.input_heights
