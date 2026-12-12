import LineNumber

namespace SplcMarket.Binary
open KuhnLine

variable {I J : Type} {N M k : ℕ} (S : Schedule I J k)
  (u : I ≃ Fin N) (v : J ≃ Fin M) (ε : ℚ)

def instanceTape : Tape := request.put ⟨N,M,k,ε,S.number u v⟩

/-- The first field of a report suffices for allocation-only reductions. -/
def amounts (y : Tape) (j : J) : ℚ := ((Codec.fraction.vec M).get y).1 (v j)

theorem amounts_put (r : Report N M) :
    amounts v ((report N M).put r) = fun j => r.1 (v j) := by
  funext j
  change ((Codec.fraction.vec M).get ((Codec.fraction.vec M).put r.1 ++
    ((Codec.fraction.vec M).vec N).put r.2)).1 (v j) = _
  rw [Codec.left]

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem number_search (h : S.Valid) (he : 0 < ε) :
    (parse (instanceTape S u v ε)).isSome = true ∧
    (∃ y, verify (instanceTape S u v ε) y = true) ∧
    ∀ y, verify (instanceTape S u v ε) y = true →
      ∃ p, S.Equilibrium ε (fun j => amounts v y j) p := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  obtain ⟨j⟩ : Nonempty J := inferInstance
  have hn := Nat.zero_lt_of_lt (u i).isLt
  have hm := Nat.zero_lt_of_lt (v j).isLt
  let q : Input := ⟨⟨N,M,k,ε,S.number u v⟩,hn,hm,he,S.number_valid u v h⟩
  have eq := (parse_iff (instanceTape S u v ε) q).mpr rfl
  obtain ⟨_,⟨w,hw⟩,out⟩ := directed (instanceTape S u v ε)
  refine ⟨by rw [eq]; rfl,⟨_,out w hw⟩,?_⟩
  intro y hy
  rw [verify,eq] at hy
  obtain ⟨r,rfl,a⟩ := (Input.accepts_iff q y).mp hy
  change Report N M at r
  change ∃ p, S.Equilibrium _ (fun j => amounts v ((report N M).put r) j) p
  rw [amounts_put]
  exact ⟨_,S.number_pull u v (x := fun j => r.1 j) (p := fun i j => r.2 i j) a.1⟩

end SplcMarket.Binary

#print axioms SplcMarket.Binary.instanceTape
#print axioms SplcMarket.Binary.amounts
#print axioms SplcMarket.Binary.amounts_put
#print axioms SplcMarket.Binary.number_search
