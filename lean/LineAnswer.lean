import LineReduce
import LineCost

/-! Composition on binary strings, for the fixed and variable accuracy
families. These are correctness and length statements. Circuit generation
cost and hardness of the source game are separate results. -/
namespace ThresholdMarket.Wire
open KuhnLine SplcMarket.Binary

theorem compose {t : Tape} {r : Reduction} (hr : reduces t r) :
    let a := compile r.market
    a.size ≤ vertexBound r.market.length ∧ a.graph.Begins ∧
    (∃ w, a.graph.Solves w) ∧
    ∀ w, a.graph.Solves w →
      let y := a.extract w
      verify r.market y = true ∧ y.length ≤ answerBound r.market.length ∧
      accepts t (r.recover y) ∧ (r.recover y).length = 4*(source t).1 := by
  obtain ⟨b,c⟩ := sizes r.market
  obtain ⟨h,e,f⟩ := directed r.market
  exact ⟨b,h,e,fun w a => ⟨f w a,c _ (f w a),hr.2.2 _ (f w a)⟩⟩

theorem both (t : Tape) (e : ℚ) (he : 0 < e) :
    ∀ r, r = sparseMap t ∨ r = fixedMap e t →
      let a := compile r.market
      a.graph.Begins ∧ (∃ w, a.graph.Solves w) ∧
      ∀ w, a.graph.Solves w →
        let y := a.extract w
        verify r.market y = true ∧ accepts t (r.recover y) ∧
          (r.recover y).length = 4*(source t).1 := by
  intro r hr
  have red : reduces t r := by
    rcases hr with rfl | rfl
    · exact sparse_reduces t
    · exact (fixed_reduces he t).1
  obtain ⟨_,a,b,c⟩ := compose red
  exact ⟨a,b,fun w h => ⟨(c w h).1,(c w h).2.2⟩⟩

end ThresholdMarket.Wire

#print axioms ThresholdMarket.Wire.compose
#print axioms ThresholdMarket.Wire.both
