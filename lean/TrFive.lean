import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The last lattice point in the two-layer circuit

A lower triangle has vertices O, O+A, O+B. The upper segment starts
at W and ends at W+U+V. Two complementary steps of that segment and
the lower parallelogram corner fail in different box coordinates.
Their exclusions force the last point into the box.
-/

namespace TradeSpectrum

def fits (n x : ℤ) : Prop := 0 ≤ x ∧ x ≤ n

private theorem sector {U V A B r r' s t : ℤ} (hu : U ≤ 0) (hv : 0 ≤ V)
    (hs : 0 ≤ s) (hr : s < r) (ht : 1 ≤ t) (hr' : t ≤ r')
    (hA : A = t*U-s*V) (hB : B = r*V-r'*U) :
    A ≤ 0 ∧ V-U ≤ B ∧ 0 ≤ A+B-U-V ∧ A+B-U-V ≤ B := by
  have tu := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t-1 by omega) hu
  have sv := mul_nonneg hs hv
  have h1 := mul_nonneg (show 0 ≤ r-s-1 by omega) hv
  have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r'-t+1 by omega) hu
  have h3 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r'-1 by omega) hu
  have h4 := mul_nonneg (show 0 ≤ r-1 by omega) hv
  constructor
  · linarith
  refine ⟨?_,?_,?_⟩ <;> linarith

private theorem coordinate {n O W A B U V p q r r' s t : ℤ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : 0 ≤ s) (hr : s < r) (ht : 1 ≤ t) (hr' : t ≤ r')
    (hA : A = t*U-s*V) (hB : B = r*V-r'*U) (hD : U+V = p*A+q*B)
    (ho : fits n O) (ha : fits n (O+A)) (hb : fits n (O+B))
    (hw : fits n W) (hd : fits n (W+U+V)) :
    (fits n (W+U) ∨ fits n (W+V)) ∧
    ((¬ fits n (W+U) ∨ ¬ fits n (W+V)) →
      fits n (O+A+B) ∧ fits n (O+A+B-U-V)) ∧
    (¬ fits n (O+A+B) → fits n (O+A+B-U-V)) := by
  unfold fits at *
  have paired : (0 ≤ W+U ∧ W+U ≤ n) ∧ (0 ≤ W+V ∧ W+V ≤ n) ∨
      ((0 ≤ W+U ∧ W+U ≤ n) ∨ (0 ≤ W+V ∧ W+V ≤ n)) ∧
      (0 ≤ O+A+B ∧ O+A+B ≤ n) ∧ (0 ≤ O+A+B-U-V ∧ O+A+B-U-V ≤ n) := by
    by_cases h : U ≤ 0 ∧ 0 ≤ V
    · have h0 := sector h.1 h.2 hs hr ht hr' hA hB
      omega
    by_cases h' : 0 ≤ U ∧ V ≤ 0
    · have h0 := sector (neg_nonpos.mpr h'.1) (neg_nonneg.mpr h'.2) hs hr ht hr'
        (A := -A) (B := -B) (by linarith) (by linarith)
      omega
    omega
  refine ⟨by omega,by omega,?_⟩
  intro fail
  rcases show (0 ≤ A ∧ 0 ≤ B) ∨ (A ≤ 0 ∧ B ≤ 0) by omega with pos|neg
  · have a0 := mul_nonneg (show 0 ≤ p-1 by omega) pos.1
    have b0 := mul_nonneg (show 0 ≤ q-1 by omega) pos.2
    have : A+B ≤ U+V := by linarith
    omega
  · have a0 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p-1 by omega) neg.1
    have b0 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q-1 by omega) neg.2
    have : U+V ≤ A+B := by linarith
    omega

def inside (n x : Fin 3 → ℤ) : Prop := ∀ i, fits (n i) (x i)

theorem last_point {n O W A B U V : Fin 3 → ℤ} {p q r r' s t : ℤ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hs : 0 ≤ s) (hr : s < r) (ht : 1 ≤ t) (hr' : t ≤ r')
    (hA : ∀ i, A i = t*U i-s*V i) (hB : ∀ i, B i = r*V i-r'*U i)
    (hD : ∀ i, U i+V i = p*A i+q*B i)
    (ho : inside n O) (ha : inside n (O+A)) (hb : inside n (O+B))
    (hw : inside n W) (hd : inside n (W+U+V))
    (hu : ¬inside n (W+U)) (hv : ¬inside n (W+V)) (hc : ¬inside n (O+A+B)) :
    inside n (O+A+B-U-V) := by
  have localFact := fun i => coordinate hp hq hs hr ht hr' (hA i) (hB i) (hD i)
    (ho i) (ha i) (hb i) (hw i) (hd i)
  obtain ⟨i,fi⟩ := not_forall.mp hu
  obtain ⟨j,fj⟩ := not_forall.mp hv
  obtain ⟨k,fk⟩ := not_forall.mp hc
  have c1 := (localFact i).2.1 (Or.inl fi)
  have c2 := (localFact j).2.1 (Or.inr fj)
  have c3 := (localFact k).2.2 fk
  have hij : i ≠ j := by rintro rfl; exact fj ((localFact i).1.resolve_left fi)
  have hik : i ≠ k := by rintro rfl; exact fk c1.1
  have hjk : j ≠ k := by rintro rfl; exact fk c2.1
  intro l
  rcases show l = i ∨ l = j ∨ l = k by omega with rfl|rfl|rfl
  · exact c1.2
  · exact c2.2
  · exact c3

end TradeSpectrum

#print axioms TradeSpectrum.last_point
