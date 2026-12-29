import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
set_option maxRecDepth 2048

namespace EightExcess

/-- Costs for the fifteen residues of three times the excess. -/
def price : ℕ → ℕ
  | 0 => 0
  | 1 => 286
  | 2 => 512
  | 3 => 408
  | 4 => 304
  | 5 => 590
  | 6 => 756
  | 7 => 712
  | 8 => 608
  | 9 => 504
  | 10 => 475
  | 11 => 356
  | 12 => 252
  | 13 => 223
  | _ => 509

def Covers (x : ℕ) : Prop := price (x % 15) ≤ x

instance decCovers (x : ℕ) : Decidable (Covers x) := inferInstanceAs (Decidable (price (x % 15) ≤ x))

theorem price_add : ∀ i j : Fin 15, price ((i.val+j.val)%15) ≤ price i.val + price j.val := by
  decide

theorem Covers.add {x y : ℕ} (hx : Covers x) (hy : Covers y) : Covers (x+y) := by
  unfold Covers at *
  rw [Nat.add_mod]
  exact Nat.le_trans (price_add ⟨x%15,Nat.mod_lt x (by decide)⟩
    ⟨y%15,Nat.mod_lt y (by decide)⟩) (Nat.add_le_add hx hy)

theorem Covers.mult {x : ℕ} (hx : Covers x) (n : ℕ) : Covers (x*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; decide
  | succ n ih => rw [Nat.mul_succ]; exact ih.add hx

/-- Partition k optional positions and l independent bonuses across n groups. -/
theorem groups {a b c R : ℕ}
    (ok : ∀ j : Fin (R+1), ∀ i : Fin 2, Covers (a + b*j.val + c*i.val))
    (n k l : ℕ) (hk : k ≤ R*n) (hl : l ≤ n) :
    Covers (a*n+b*k+c*l) := by
  induction n generalizing k l with
  | zero =>
    rw [Nat.mul_zero] at hk
    have hk0 : k = 0 := by omega
    have hl0 : l = 0 := by omega
    rw [hk0,hl0,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero]
    decide
  | succ n ih =>
    rw [Nat.mul_succ] at hk
    let j := min k R
    let i := min l 1
    have h1 := ih (k-j) (l-i) (by unfold j; omega) (by unfold i; omega)
    have h2 : Covers (a+b*j+c*i) :=
      ok ⟨j,by unfold j; omega⟩ ⟨i,by unfold i; omega⟩
    have ke : k-j+j = k := Nat.sub_add_cancel (Nat.min_le_left k R)
    have le : l-i+i = l := Nat.sub_add_cancel (Nat.min_le_left l 1)
    have id : a*(n+1)+b*k+c*l = (a*n+b*(k-j)+c*(l-i))+(a+b*j+c*i) := by
      calc
        _ = a*(n+1)+b*(k-j+j)+c*(l-i+i) := by rw [ke,le]
        _ = _ := by ring
    rw [id]
    exact h1.add h2

theorem line {a b R : ℕ} (ok : ∀ j : Fin (R+1), Covers (a+b*j.val))
    (n k : ℕ) (hk : k ≤ R*n) : Covers (a*n+b*k) := by
  have h := groups (a := a) (b := b) (c := 0) (R := R)
    (by intro j i; simpa only [Nat.zero_mul, Nat.add_zero] using ok j) n k 0 hk (Nat.zero_le n)
  simpa only [Nat.zero_mul, Nat.add_zero] using h

theorem high {h f z : ℕ} (hz : z ≤ 2*h+2*f) :
    Covers (520*h+223*f+63*z) := by
  let j := min (2*h) z
  have h1 := line (a := 520) (b := 63) (R := 2) (by decide) h j (by unfold j; omega)
  have h2 := line (a := 223) (b := 63) (R := 2) (by decide) f (z-j) (by unfold j; omega)
  have he : 520*h+223*f+63*z = (520*h+63*j)+(223*f+63*(z-j)) := by unfold j; omega
  rw [he]
  exact h1.add h2

/-- Thresholds in order of the excess modulo five. -/
def threshold : ℕ → ℕ
  | 0 => 0
  | 1 => 136
  | 2 => 252
  | 3 => 168
  | _ => 84

theorem threshold_le (D : ℕ) : threshold (D % 5) ≤ 252 := by
  have h : ∀ i : Fin 5, threshold i.val ≤ 252 := by decide
  exact h ⟨D%5,Nat.mod_lt D (by decide)⟩

theorem price_three (D : ℕ) : price ((3*D)%15) = 3 * threshold (D%5) := by
  have h : ∀ i : Fin 5, price (3*i.val) = 3 * threshold i.val := by decide
  rw [show (3*D)%15 = 3*(D%5) by omega]
  exact h ⟨D%5,Nat.mod_lt D (by decide)⟩

/-- The packing inequality. The spare positions on distinct types of
groups may be shared or split arbitrarily within the indicated bounds. -/
theorem packing {D v b T h K S P F q X Y f z : ℕ}
    (hq : q ≤ T) (hp : P ≤ 3*S) (hy : Y ≤ S) (hz : z ≤ 2*h+2*f)
    (cost : 3*D = 15*v+431*b+(446*T+63*q)+(520*h+223*f+63*z)+672*K+
      (252*S+52*P+260*Y)+286*F+609*X) :
    threshold (D%5) ≤ D := by
  have a := Covers.mult (x := 15) (by decide) v
  have b1 := Covers.mult (x := 431) (by decide) b
  have c := line (a := 446) (b := 63) (R := 1) (by decide) T q (by omega)
  have d := high hz
  have e := Covers.mult (x := 672) (by decide) K
  have g := groups (a := 252) (b := 52) (c := 260) (R := 3) (by decide) S P Y hp hy
  have j := Covers.mult (x := 286) (by decide) F
  have k := Covers.mult (x := 609) (by decide) X
  have r : Covers (3*D) := by
    rw [cost]
    exact ((((((a.add b1).add c).add d).add e).add g).add j).add k
  unfold Covers at r
  rw [price_three] at r
  exact Nat.le_of_mul_le_mul_left r (by decide)

/-- Pairing the low incidences rules out every odd case below 252.
The inequality u ≤ d + 2h is the only charge needed from the placement
of the cubic pairs. -/
theorem pay {D v b T h K S P F q dp ds d u : ℕ}
    (hq : q ≤ T) (hp : P ≤ 3*S) (hs : S = 0 → ds = 0) (hu : u ≤ d+2*h)
    (par1 : d%2 = dp%2) (par2 : dp%2 = ds%2)
    (cost : 12*D+252*u = 60*v+1724*b+1784*T+2584*h+2688*K+1008*S+
      208*P+1144*F+252*q+1218*dp+520*ds+698*d) :
    threshold (D%5) ≤ D := by
  by_cases he : 252 ≤ D
  · exact Nat.le_trans (threshold_le D) he
  have low : 1008*S+1218*dp+520*ds+446*d ≤ 3012 := by omega
  have even : d%2 = 0 ∧ dp%2 = 0 ∧ ds%2 = 0 := by
    clear cost hu hp hq he
    by_cases hS : S = 0
    · have := hs hS
      omega
    · omega
  have bound : ds/2 ≤ S := by
    clear cost hu hp hq he
    by_cases hS : S = 0
    · have := hs hS
      omega
    · omega
  clear low hs he par1 par2
  exact packing (v := v) (b := b) (h := h) (K := K) (F := F)
    (X := dp/2) (f := d/2) (z := d+2*h-u) hq hp bound (by omega) (by omega)

/-- Numerical data from counting vertices and incidences. All variables
are natural numbers. The structure assumes neither the final cost identity
nor the two parity conditions used in the lower bound. -/
structure Census (n e : ℕ) where
  n₂ : ℕ
  n₃ : ℕ
  n₄ : ℕ
  n₅ : ℕ
  R : ℕ
  J : ℕ
  M : ℕ
  b : ℕ
  T : ℕ
  h : ℕ
  K : ℕ
  S : ℕ
  P : ℕ
  F : ℕ
  q : ℕ
  dp : ℕ
  ds : ℕ
  d : ℕ
  u : ℕ
  Q : ℕ
  Y : ℕ
  Z : ℕ
  jle : J ≤ R
  qle : q ≤ T
  ple : P ≤ 3*S
  stars : S = 0 → ds = 0
  paid : u ≤ d+2*h
  pairs : Y%2 = 0
  ycount : Y+q = 3*M+F+u
  short : Q+4*b+3*T+u = 3*J+q+h
  zcount : Z+3*h+F+dp+ds = Q+9*M+12*S+2*P+10*K
  slack : d+2*P+2*Q = Y+6*S+ds+2*T
  lows : 2*n₂ = 4*R+2*Z+Y+2*T+dp+ds
  cubics : n₃ = 4*R+Z+Y+3*T
  fours : n₄+b+h = R+J+6*M+7*S+P+6*K
  fives : 5*n₅ = 2*M+4*S+2*K
  order : n = n₂+n₃+n₄+n₅
  edges : 2*e = 2*n₂+3*n₃+4*n₄+5*n₅

theorem Census.parity {n e : ℕ} (c : Census n e) :
    c.d%2 = c.dp%2 ∧ c.dp%2 = c.ds%2 := by
  have h1 := c.slack
  have h2 := c.pairs
  have h3 := c.lows
  omega

theorem Census.identity {n e D : ℕ} (c : Census n e) (eq : 718*e = 1025*n+D) :
    12*D+252*c.u = 60*(c.R-c.J)+1724*c.b+1784*c.T+2584*c.h+2688*c.K+
      1008*c.S+208*c.P+1144*c.F+252*c.q+1218*c.dp+520*c.ds+698*c.d := by
  have v := Nat.sub_add_cancel c.jle
  have h0 := c.ycount
  have h1 := c.short
  have h2 := c.zcount
  have h3 := c.slack
  have h4 := c.lows
  have h5 := c.cubics
  have h6 := c.fours
  have h7 := c.fives
  have h8 := c.order
  have h9 := c.edges
  omega

theorem Census.lower {n e D : ℕ} (c : Census n e) (eq : 718*e = 1025*n+D) :
    threshold (D%5) ≤ D :=
  pay c.qle c.ple c.stars c.paid c.parity.1 c.parity.2 (c.identity eq)

/-- Three ready orders supply the first three increments. -/
def Seed (F : ℕ → ℕ → Prop) (m a : ℕ) : Prop :=
  ∀ j : ℕ, j < 3 → F (m+7*j) (a+5*j)

/-- F m a means that a ready block of order m and excess a exists.
The size of the block is determined by the congruence in aligned. -/
structure Bricks (F : ℕ → ℕ → Prop) : Prop where
  aligned : ∀ {m a}, F m a → ∃ e : ℕ, 718*e = 1025*m+a
  join : ∀ {m n a b}, F m a → F n b → F (m+n) (a+b)
  small : ∀ j : ℕ, 3 ≤ j → j ≤ 5 → F (7*j) (5*j)
  basic : Seed F 718 0
  one : Seed F 334 136
  two : Seed F 640 252
  three : Seed F 666 168
  four : Seed F 692 84
  highZero : F 38 540
  highOne : F 36 436
  highTwo : F 139 407
  highThree : Seed F 158 318
  highFour : Seed F 163 219

variable {F : ℕ → ℕ → Prop}

theorem Bricks.increments (b : Bricks F) (j : ℕ) (hj : 3 ≤ j) : F (7*j) (5*j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j ≤ 5
    · exact b.small j hj small
    have h1 := b.join (ih (j-3) (by omega) (by omega)) (b.small 3 (by decide) (by decide))
    rw [show 7*(j-3)+7*3 = 7*j by omega, show 5*(j-3)+5*3 = 5*j by omega] at h1
    exact h1

theorem Bricks.run (b : Bricks F) {m a : ℕ} (s : Seed F m a) (j : ℕ) :
    F (m+7*j) (a+5*j) := by
  by_cases h : j < 3
  · exact s j h
  have start : F m a := by simpa only [Nat.mul_zero, Nat.add_zero] using s 0 (by decide)
  exact b.join start (b.increments j (by omega))

def Short (F : ℕ → ℕ → Prop) (a : ℕ) : Prop := ∃ m, m ≤ 874 ∧ F m a

theorem Bricks.from_seed (b : Bricks F) {m a D : ℕ} (s : Seed F m a) (j : ℕ)
    (len : m+7*j ≤ 874) (eq : D = a+5*j) : Short F D := by
  rw [eq]
  exact ⟨_,len,b.run s j⟩

theorem Bricks.from_block (b : Bricks F) {m a D : ℕ} (s : F m a) (j : ℕ)
    (hj : 3 ≤ j) (len : m+7*j ≤ 874) (eq : D = a+5*j) : Short F D := by
  rw [eq]
  exact ⟨_,len,b.join s (b.increments j hj)⟩

/-- A short representative for every allowed excess, by five progressions.
No dynamic-programming table is needed. -/
theorem Bricks.representative (b : Bricks F) {D : ℕ} (hd : D < 718)
    (ok : threshold (D%5) ≤ D) : Short F D := by
  have opt : D%5 = 0 ∨ D%5 = 1 ∨ D%5 = 2 ∨ D%5 = 3 ∨ D%5 = 4 := by omega
  rcases opt with h | h | h | h | h
  · by_cases small : D < 15
    · exact b.from_seed b.basic (D/5) (by omega) (by omega)
    by_cases med : D ≤ 620
    · have h1 := b.increments (D/5) (by omega)
      rw [show 5*(D/5) = D by omega] at h1
      exact ⟨7*(D/5),by omega,h1⟩
    exact b.from_block b.highZero ((D-540)/5) (by omega) (by omega) (by omega)
  · rw [h] at ok
    change 136 ≤ D at ok
    by_cases small : D ≤ 521
    · exact b.from_seed b.one ((D-136)/5) (by omega) (by omega)
    exact b.from_block b.highOne ((D-436)/5) (by omega) (by omega) (by omega)
  · rw [h] at ok
    change 252 ≤ D at ok
    by_cases small : D ≤ 417
    · exact b.from_seed b.two ((D-252)/5) (by omega) (by omega)
    exact b.from_block b.highTwo ((D-407)/5) (by omega) (by omega) (by omega)
  · rw [h] at ok
    change 168 ≤ D at ok
    by_cases small : D ≤ 313
    · exact b.from_seed b.three ((D-168)/5) (by omega) (by omega)
    exact b.from_seed b.highThree ((D-318)/5) (by omega) (by omega)
  · rw [h] at ok
    change 84 ≤ D at ok
    by_cases small : D ≤ 214
    · exact b.from_seed b.four ((D-84)/5) (by omega) (by omega)
    exact b.from_seed b.highFour ((D-219)/5) (by omega) (by omega)

theorem Bricks.extend (b : Bricks F) {m a : ℕ} (start : F m a) (j : ℕ) :
    F (m+718*j) a := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using start
  | succ j ih =>
    have block : F 718 0 := b.basic 0 (by decide)
    have h1 := b.join ih block
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact h1

/-- The inverse of 1025 modulo 718 is -145. A representative below
n + 718 cannot exceed n. -/
theorem congruent_order {m n C e a : ℕ} (len : m ≤ 874) (hn : 157 ≤ n)
    (hc : 718*C = 1025*n+a) (he : 718*e = 1025*m+a) :
    ∃ j : ℕ, n = m+718*j := by
  have id : n+718*(207*m+145*C) = m+718*(207*n+145*e) := by
    linarith only [hc,he]
  exact ⟨207*n+145*e-(207*m+145*C),by omega⟩

theorem Bricks.attain (b : Bricks F) {n C a : ℕ} (hn : 157 ≤ n)
    (hc : 718*C = 1025*n+a) (ha : a < 718) (ok : threshold (a%5) ≤ a) : F n a := by
  obtain ⟨m,len,hm⟩ := b.representative ha ok
  obtain ⟨e,he⟩ := b.aligned hm
  obtain ⟨j,hj⟩ := congruent_order len hn hc he
  rw [hj]
  exact b.extend hm j

/-- The arithmetic trigger also puts the graph in the strict low-density
regime, without an additional assumption on the order. -/
theorem trigger {a n e : ℕ} (eq : 718*e = 1025*n+a) (ha : a < threshold (a%5)) :
    a ≤ 247 ∧ 145 ≤ n ∧ 7*e < 10*n := by
  have cheap : 1 ≤ a ∧ a ≤ 247 ∧ 7*a < 718*(5-a%5) := by
    have opt : a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 2 ∨ a%5 = 3 ∨ a%5 = 4 := by omega
    rcases opt with h | h | h | h | h <;> rw [h] at ha <;>
      simp only [threshold] at ha <;> omega
  have mod5 : 5*(145*e) = 5*(205*n)+a+7*e := by omega
  have nz : 1 ≤ a%5 := by
    by_contra! h
    rw [show a%5=0 by omega] at ha
    exact Nat.not_lt_zero _ ha
  have neg : 7*e < 10*n := by
    by_contra! h
    have low : 5-a%5 ≤ 7*e-10*n := by omega
    omega
  exact ⟨cheap.2.1,by omega,neg⟩

def ceiling (n : ℕ) : ℕ := (1025*n+717)/718
def excess (n : ℕ) : ℕ := 718*ceiling n-1025*n
def prediction (n : ℕ) : ℕ :=
  ceiling n + if excess n < threshold (excess n%5) then 1 else 0

theorem exact_division (n : ℕ) : 718*ceiling n = 1025*n+excess n ∧ excess n < 718 := by
  unfold excess ceiling
  omega

/-- At any order with the two adjacent bounds, the local structural
description in the strict low-density regime forces the extra edge
whenever the arithmetic trigger holds. -/
theorem forced {n H : ℕ} (lo : ceiling n ≤ H) (hi : H ≤ ceiling n+1)
    (classify : H = ceiling n → excess n ≤ 247 → 145 ≤ n → 7*H < 10*n → Nonempty (Census n H))
    (ha : excess n < threshold (excess n%5)) : H = ceiling n+1 := by
  obtain ⟨small,large,density⟩ := trigger (exact_division n).1 ha
  by_contra h
  have eq : H = ceiling n := by omega
  obtain ⟨c⟩ := classify eq small large (by omega)
  have eq' : 718*H = 1025*n+excess n := by rw [eq]; exact (exact_division n).1
  exact Nat.not_lt_of_ge (c.lower eq') ha

/-- A conditional reduction of the exact formula to the graph-theoretic
inputs. The parameters of the census and the ready blocks do not assume
the residue classification or its conclusion. -/
theorem arithmetic {F : ℕ → ℕ → Prop} (bricks : Bricks F) {n H : ℕ} (hn : 157 ≤ n)
    (lo : ceiling n ≤ H) (hi : H ≤ ceiling n+1)
    (classify : H = ceiling n → excess n ≤ 247 → 145 ≤ n → 7*H < 10*n → Nonempty (Census n H))
    (ready : F n (excess n) → H ≤ ceiling n) : H = prediction n := by
  unfold prediction
  split
  · rename_i ha
    exact forced lo hi classify ha
  · rename_i ha
    have h := exact_division n
    have ub := ready (bricks.attain hn h.1 h.2 (Nat.le_of_not_gt ha))
    omega

theorem translate (n : ℕ) : prediction (n+718) = prediction n + 1025 := by
  have h : ceiling (n+718) = ceiling n + 1025 := by unfold ceiling; omega
  have e : excess (n+718) = excess n := by unfold excess; rw [h]; omega
  unfold prediction
  rw [e,h]
  omega

theorem value_at_156 : prediction 156 = 223 := by decide

end EightExcess

#print axioms EightExcess.price
#print axioms EightExcess.Covers
#print axioms EightExcess.decCovers
#print axioms EightExcess.price_add
#print axioms EightExcess.Covers.add
#print axioms EightExcess.Covers.mult
#print axioms EightExcess.groups
#print axioms EightExcess.line
#print axioms EightExcess.high
#print axioms EightExcess.threshold
#print axioms EightExcess.threshold_le
#print axioms EightExcess.price_three
#print axioms EightExcess.packing
#print axioms EightExcess.pay
#print axioms EightExcess.Census
#print axioms EightExcess.Census.parity
#print axioms EightExcess.Census.identity
#print axioms EightExcess.Census.lower
#print axioms EightExcess.Seed
#print axioms EightExcess.Bricks
#print axioms EightExcess.Bricks.increments
#print axioms EightExcess.Bricks.run
#print axioms EightExcess.Short
#print axioms EightExcess.Bricks.from_seed
#print axioms EightExcess.Bricks.from_block
#print axioms EightExcess.Bricks.representative
#print axioms EightExcess.Bricks.extend
#print axioms EightExcess.congruent_order
#print axioms EightExcess.Bricks.attain
#print axioms EightExcess.trigger
#print axioms EightExcess.ceiling
#print axioms EightExcess.excess
#print axioms EightExcess.prediction
#print axioms EightExcess.exact_division
#print axioms EightExcess.forced
#print axioms EightExcess.arithmetic
#print axioms EightExcess.translate
#print axioms EightExcess.value_at_156
