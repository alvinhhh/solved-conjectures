import InnerMatrix
import InnerGraph
import InnerSemantics

namespace InnerMatrix

theorem not_rf_inner : ¬ IsRF (Inn Carrier) :=
  obstruction P T U Z Q TU UT q_ne_zero p_fixes_q p_fixes_zero fix_zero separation

/-- A negative answer to Araújo et al., Problem 7.3.
The witness already has an identity, and finite generation uses nonempty words. -/
theorem problem_7_3 :
    ∃ (S : Type) (_ : Monoid S), IsFG S ∧ IsRF S ∧ ¬ IsRF (Inn S) :=
  ⟨Carrier, inferInstance, fg, Mat.submonoid_rf exampleMonoid, not_rf_inner⟩

end InnerMatrix

#print axioms InnerMatrix.not_rf_inner
#print axioms InnerMatrix.problem_7_3
