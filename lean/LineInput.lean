import LineFraction
import LineAlgorithm

/-! List the dimensions, precision, aggregate budget, individual
budgets, lengths and slopes. Arrays are in row-major order. -/
namespace SplcMarket.Binary
open KuhnLine Codec

structure Request where
  buyers : ℕ
  goods : ℕ
  slots : ℕ
  error : ℚ
  market : Schedule (Fin buyers) (Fin goods) slots

abbrev Curve (N M k : ℕ) := Fin N → Fin M → Fin k → ℚ

def curve (N M k : ℕ) : Codec (Curve N M k) := ((fraction.vec k).vec M).vec N

def schedule (N M k : ℕ) : Codec (Schedule (Fin N) (Fin M) k) :=
  let c := curve N M k
  (fraction.pair ((fraction.vec N).pair (c.pair c))).map
    (fun v => ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩)
    (fun s => (s.B,s.budget,s.len,s.rate)) (fun _ => rfl)

abbrev Fields (N M k : ℕ) := ℚ × Schedule (Fin N) (Fin M) k

def headers : Codec (Σ N M k, Fields N M k) :=
  count.dep fun N => count.dep fun M => count.dep fun k => fraction.pair (schedule N M k)

def request : Codec Request :=
  headers.map (fun r => ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2⟩)
    (fun r => ⟨r.buyers,r.goods,r.slots,r.error,r.market⟩) (fun _ => rfl)

abbrev Report (N M : ℕ) := (Fin M → ℚ) × (Fin N → Fin M → ℚ)

def report (N M : ℕ) : Codec (Report N M) :=
  (fraction.vec M).pair ((fraction.vec M).vec N)

variable {N M k : ℕ}

def checkSchedule (S : Schedule (Fin N) (Fin M) k) : Bool :=
  decide (0 < S.B ∧ (∀ i, 0 < S.budget i) ∧ (∑ i, S.budget i) = S.B ∧
    (∀ i j t, 0 ≤ S.len i j t) ∧ (∀ i j, ∑ t, S.len i j t = S.B) ∧
    (∀ i j t, 0 ≤ S.rate i j t) ∧
    (∀ i j a b, a ≤ b → S.rate i j b ≤ S.rate i j a))

theorem check_iff (S : Schedule (Fin N) (Fin M) k) :
    checkSchedule S = true ↔ S.Valid := by
  rw [checkSchedule,decide_eq_true_eq]
  refine ⟨?_,fun h => ⟨h.positive,h.budgets,h.total,h.lengths,h.capacity,h.slopes,
    fun i j _ _ l => h.ordered i j l⟩⟩
  rintro ⟨a,b,c,d,e,f,g⟩
  exact ⟨a,b,c,d,e,f,fun i j _ _ => g i j _ _⟩

def Request.Legal (r : Request) : Prop :=
  0 < r.buyers ∧ 0 < r.goods ∧ 0 < r.error ∧ r.market.Valid

instance (r : Request) : Decidable r.Legal :=
  decidable_of_iff (0 < r.buyers ∧ 0 < r.goods ∧ 0 < r.error ∧ checkSchedule r.market = true)
    (by rw [check_iff]; rfl)

abbrev Input := {r : Request // r.Legal}

def parse (t : Tape) : Option Input :=
  match request.decode t with
  | none => none
  | some r => if h : r.Legal then some ⟨r,h⟩ else none

theorem parse_iff (t : Tape) (r : Input) : parse t = some r ↔ request.put r.val = t := by
  constructor
  · unfold parse
    split
    · simp
    · next q eq =>
      split
      · intro h
        rw [← Option.some.inj h]
        exact (request.decode_iff q t).mp eq
      · simp
  · rintro rfl
    simp only [parse,request.decode_put,dite_eq_left r.property]

end SplcMarket.Binary

#print axioms SplcMarket.Binary.Request
#print axioms SplcMarket.Binary.Curve
#print axioms SplcMarket.Binary.curve
#print axioms SplcMarket.Binary.schedule
#print axioms SplcMarket.Binary.Fields
#print axioms SplcMarket.Binary.headers
#print axioms SplcMarket.Binary.request
#print axioms SplcMarket.Binary.Report
#print axioms SplcMarket.Binary.report
#print axioms SplcMarket.Binary.checkSchedule
#print axioms SplcMarket.Binary.check_iff
#print axioms SplcMarket.Binary.Request.Legal
#print axioms SplcMarket.Binary.Input
#print axioms SplcMarket.Binary.parse
#print axioms SplcMarket.Binary.parse_iff
