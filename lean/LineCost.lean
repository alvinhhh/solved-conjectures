import LineHeights

/-! Bounds for the actual string lengths. All variables in these
polynomials refer to the length before the common subdivision. -/
namespace SplcMarket.Binary
open KuhnLine Codec

def axes (L : ℕ) := L*(L*(L*L+1)) + (L+L*L)

def vertexBound (L : ℕ) :=
  axes L * ((L+3)*((2*L+2)*62)) + axes L * axes L + 1

def itemBound (L : ℕ) := 4*((L+2)*((2*L+2)*83)+1)+3

def answerBound (L : ℕ) := L * itemBound L + L * (L * itemBound L)

theorem bit_cap {x a : ℕ} (h : x ≤ 2^a) : Code.bits x ≤ a+1 := by
  by_cases hx : x = 0
  · subst x
    change 1 ≤ a+1
    omega
  apply (Nat.log2_lt hx).mpr
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem item_cap {L N : ℕ} {q : ℚ} (hn : N ≤ L)
    (h : Sized (envelope L) ((2*N+2)*83) q) :
    (fraction.put q).length ≤ itemBound L := by
  have hp : envelope L ^ ((2*N+2)*83) ≤ 2 ^ ((L+2)*((2*L+2)*83)) := by
    rw [envelope,pow_mul 2 (L+2)]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  have a := bit_cap (h.num.trans hp)
  have b := bit_cap (h.den.trans hp)
  rw [fraction_length,itemBound]
  omega

theorem Input.size_le (q : Input) {L : ℕ} (hq : (request.put q.val).length ≤ L) :
    (Input.task q).size ≤ vertexBound L := by
  let := Input.posN q
  let := Input.posM q
  let := (⟨q.val.market.pieces.width_pos.ne'⟩ : NeZero q.val.market.pieces.width)
  obtain ⟨a,b,c⟩ := dimensions_le hq
  let e := Schedule.coordinateOrder q.val.buyers q.val.goods q.val.market.pieces.width
  have hb := q.property.2.2.2.bit_bound q.property.2.2.1 (input_heights hq).1 e
  simp only [Fintype.card_fin,Code.bits,envelope,Nat.log2_two_pow] at hb
  have ht : q.val.buyers * (q.val.goods * (q.val.buyers*q.val.slots+1)) +
      (q.val.buyers + q.val.buyers*q.val.goods) ≤ axes L :=
    Nat.add_le_add (Nat.mul_le_mul a (Nat.mul_le_mul b
      (Nat.add_le_add_right (Nat.mul_le_mul a c) 1)))
      (Nat.add_le_add a (Nat.mul_le_mul a b))
  apply hb.trans
  apply Nat.le_add_right_of_le
  exact Nat.add_le_add (Nat.mul_le_mul ht (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul ht ht)

theorem Input.report_le (q : Input) {L : ℕ} (hq : (request.put q.val).length ≤ L)
    {y : Tape} (hy : Input.accepts q y = true) : y.length ≤ answerBound L := by
  let := Input.posN q
  let := Input.posM q
  obtain ⟨x,rfl,hx⟩ := (Input.accepts_iff q y).mp hy
  have a := q.property.2.2.2.short_report (input_heights hq).1
    (x:=x.1) (p:=x.2) ((Input.decision_iff q x).mpr hx)
  rw [Fintype.card_fin] at a
  obtain ⟨hn,hm,_⟩ := dimensions_le hq
  have amt := fraction.vec_length x.1 (fun j => item_cap hn (a.1 j))
  have cash := (fraction.vec q.val.goods).vec_length x.2
    (fun i => fraction.vec_length (x.2 i) (fun j => item_cap hn (a.2 i j)))
  change ((fraction.vec q.val.goods).put x.1 ++
    ((fraction.vec q.val.goods).vec q.val.buyers).put x.2).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (amt.trans (Nat.mul_le_mul_right _ hm))
    (cash.trans (Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hm)))

theorem sizes (t : Tape) :
    (compile t).size ≤ vertexBound t.length ∧
    ∀ y, verify t y = true → y.length ≤ answerBound t.length := by
  unfold compile verify
  cases h : parse t with
  | none =>
    refine ⟨Nat.succ_pos _,?_⟩
    intro y hy
    obtain rfl := of_decide_eq_true hy
    exact Nat.zero_le _
  | some q =>
    have le := (congrArg List.length ((parse_iff t q).mp h)).le
    exact ⟨Input.size_le q le,fun _ => Input.report_le q le⟩

end SplcMarket.Binary

#print axioms SplcMarket.Binary.axes
#print axioms SplcMarket.Binary.vertexBound
#print axioms SplcMarket.Binary.itemBound
#print axioms SplcMarket.Binary.answerBound
#print axioms SplcMarket.Binary.bit_cap
#print axioms SplcMarket.Binary.item_cap
#print axioms SplcMarket.Binary.Input.size_le
#print axioms SplcMarket.Binary.Input.report_le
#print axioms SplcMarket.Binary.sizes
