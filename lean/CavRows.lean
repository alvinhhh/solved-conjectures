import CavWheel

namespace BinaryTrade

variable {F : Type} [Field F] {x y z r c : F}

theorem Wheel.axes (h : Wheel x y z) (d : cells x y z r c) : r ≠ 0 ∧ c ≠ 0 := by
  obtain ⟨e,p⟩ := d
  refine ⟨e,?_⟩
  rcases p with rfl|rfl|rfl
  · exact mul_ne_zero h.nz e
  · exact mul_ne_zero h.turn.nz e
  · exact mul_ne_zero h.turn.turn.nz e

theorem Wheel.column (h : Wheel x y z) (hc : c ≠ 0) :
    cells x y z r c ↔ r = (1+z)*c ∨ r = (1+y)*c ∨ r = (1+x)*c := by
  constructor
  · rintro ⟨_,rfl|rfl|rfl⟩
    · exact Or.inl h.back.symm
    · exact Or.inr (Or.inr h.turn.back.symm)
    · exact Or.inr (Or.inl h.turn.turn.back.symm)
  · rintro (rfl|rfl|rfl)
    · exact ⟨mul_ne_zero h.turn.turn.plus hc,Or.inl h.forward.symm⟩
    · exact ⟨mul_ne_zero h.turn.plus hc,Or.inr (Or.inr h.turn.turn.forward.symm)⟩
    · exact ⟨mul_ne_zero h.plus hc,Or.inr (Or.inl h.turn.forward.symm)⟩

variable [CharP F 2]

theorem Wheel.rows (h : Wheel x y z) (hr : r ≠ 0) :
    Cycle (cells x y z r) (fun c => r+c) (alternate r) := by
  exact ⟨x*r,y*r,z*r,fun e => h.diff (mul_right_cancel₀ hr e),
    fun e => h.turn.diff (mul_right_cancel₀ hr e),
    fun e => h.turn.turn.diff (mul_right_cancel₀ hr e),
    fun _ => and_iff_right hr,h.other,h.turn.other,h.turn.turn.other⟩

theorem Wheel.cstep (h : Wheel x y z) :
    alternate ((1+z)*c) c = (1+y)*c + c := by
  have a := h.other (r := (1+z)*c)
  rw [h.forward] at a
  calc
    alternate ((1+z)*c) c = (1+y)*((1+z)*c) := by rw [a, add_mul (1 : F) y, one_mul]
    _ = y*c := by rw [← h.link, mul_assoc, h.forward]
    _ = (1+y)*c + c := by rw [add_mul, one_mul, add_comm c, CharTwo.add_cancel_right]

theorem Wheel.columns (h : Wheel x y z) (hc : c ≠ 0) :
    Cycle (fun r => cells x y z r c) (fun r => r+c) (fun r => alternate r c) := by
  exact ⟨(1+z)*c,(1+y)*c,(1+x)*c,
    fun e => h.turn.diff (add_left_cancel (mul_right_cancel₀ hc e.symm)),
    fun e => h.diff (add_left_cancel (mul_right_cancel₀ hc e.symm)),
    fun e => h.turn.turn.diff (add_left_cancel (mul_right_cancel₀ hc e.symm)),
    fun _ => h.column hc,h.cstep,h.turn.turn.cstep,h.turn.cstep⟩

theorem Wheel.rotate (h : Wheel x y z) (d : cells x y z r c) : cells x y z c (r+c) := by
  refine ⟨(h.axes d).2,?_⟩
  rcases d.2 with e|e|e
  · rw [e]
    exact Or.inr (Or.inr h.shift)
  · rw [e]
    exact Or.inl h.turn.shift
  · rw [e]
    exact Or.inr (Or.inl h.turn.turn.shift)

theorem Wheel.symbols (h : Wheel x y z) (s r : F) :
    (∃ c, cells x y z r c ∧ r+c=s) ↔ cells x y z s r := by
  constructor
  · rintro ⟨c,d,rfl⟩
    have a := h.rotate (h.rotate d)
    rwa [add_comm r c, CharTwo.add_cancel_left, add_comm c r] at a
  · intro d
    exact ⟨s+r,h.rotate d, by rw [add_comm s r, CharTwo.add_cancel_left]⟩

private theorem first (h : Wheel x y z) (hr : r ≠ 0) (t : F)
    (p : ∃ j, cells x y z r j ∧ r+j=t)
    (q : ∃ i, cells x y z i (x*r) ∧ i+x*r=t)
    (ht : t ≠ r+x*r) : t = alternate r (x*r) := by
  obtain ⟨j,d,rfl⟩ := p
  obtain ⟨i,e,eq⟩ := q
  rcases d.2 with rfl|rfl|rfl
  · exact (ht rfl).elim
  · exact h.other.symm
  rcases (h.column (mul_ne_zero h.nz hr)).mp e with rfl|rfl|rfl
  · rw [h.back] at eq
    exact (ht eq.symm).elim
  · have b := h.cstep (c := x*r)
    rw [h.back] at b
    exact eq.symm.trans b.symm
  · have a : x*(x*r) = (1+z)*r := by
      rw [add_mul (1:F) x, one_mul, add_comm (x*r), CharTwo.add_cancel_right] at eq
      rw [eq, add_mul, one_mul]
    rw [← mul_assoc] at a
    exact (h.exclusion (mul_right_cancel₀ hr a.symm)).elim

theorem Wheel.unique (h : Wheel x y z) :
    Forced (cells x y z) (fun r c => r+c) alternate := by
  intro r c t d p q ht
  have eq : cells y z x = cells x y z := by
    funext i j
    exact propext cells_turn.symm
  have eq' : cells z x y = cells x y z := by
    funext i j
    exact propext (cells_turn.trans cells_turn).symm
  rcases d with ⟨hr,rfl|rfl|rfl⟩
  · exact first h hr t p q ht
  · rw [← eq] at p q
    exact first h.turn hr t p q ht
  · rw [← eq'] at p q
    exact first h.turn.turn hr t p q ht


omit [CharP F 2] in
theorem Wheel.join (h : Wheel x y z)
    (hp : ∀ t : F, t ≠ 0 → ∃ n : ℕ, (x*(1+x))^n = t) :
    Joined (fun r => r ≠ 0) (cells x y z) := by
  intro Q step r t hr ht hq
  have hm := mul_ne_zero h.nz h.plus
  have move (n : ℕ) : Q ((x*(1+x))^n*r) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using hq
    | succ n ih =>
      let u := (x*(1+x))^n*r
      have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero n hm) hr
      rw [pow_succ', mul_assoc]
      apply step u _ (x*u) ⟨hu,Or.inl rfl⟩ _ ih
      refine ⟨mul_ne_zero hm hu, Or.inr (Or.inl ?_)⟩
      change x*u = y*(x*(1+x)*u)
      rw [mul_comm x (1+x), mul_assoc (1+x), ← mul_assoc y, h.ab, one_mul]
  obtain ⟨n,hn⟩ := hp (t/r) (div_ne_zero ht hr)
  have eq := move n
  rwa [hn, div_mul_cancel₀ _ hr] at eq

theorem Wheel.layout (h : Wheel x y z)
    (hp : ∀ t : F, t ≠ 0 → ∃ n : ℕ, (x*(1+x))^n = t) :
    Layout (fun r => r ≠ 0) (cells x y z) (fun i j => i+j) alternate :=
  ⟨fun _ _ => h.axes, fun _ => h.rows, fun _ => h.columns, h.symbols, h.unique, h.join hp⟩

end BinaryTrade

#print axioms BinaryTrade.Wheel.axes
#print axioms BinaryTrade.Wheel.column
#print axioms BinaryTrade.Wheel.rows
#print axioms BinaryTrade.Wheel.cstep
#print axioms BinaryTrade.Wheel.columns
#print axioms BinaryTrade.Wheel.rotate
#print axioms BinaryTrade.Wheel.symbols
#print axioms BinaryTrade.Wheel.unique
#print axioms BinaryTrade.Wheel.join
#print axioms BinaryTrade.Wheel.layout
