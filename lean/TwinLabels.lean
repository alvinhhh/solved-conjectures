import TwinGeometry
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel

/-!
The sharp embedding of the white square of the twin pattern into `F × ZMod 2`.

With `C x = (x, [x = 0])` and `D (nxt x) = C x + (0, 1)` the labels are
`ρ = 0`, `σ = (0, 1)`, `p_i = C i + D i`, `c_i = s'_i = C i`, `c'_i = s_i = D i`,
and the extra row of a marked pair `{i, j}` gets `C i + C j + (0, 1)`.
-/

namespace TwinTrade

variable {F P : Type} [Field F]

/-! ### The second coordinate -/

private theorem z011 : (0 : ZMod 2) + (1 + 1) = 0 := by decide
private theorem z101 : (1 : ZMod 2) + (0 + 1) = 0 := by decide
private theorem z001 : (0 : ZMod 2) + (0 + 1) = 1 := by decide
private theorem y101 : (1 : ZMod 2) + 0 + 1 = 0 := by decide
private theorem y001 : (0 : ZMod 2) + 0 + 1 = 1 := by decide
private theorem z01 : (0 : ZMod 2) ≠ 1 := by decide
private theorem z10 : (1 : ZMod 2) ≠ 0 := by decide
private theorem zshift : ∀ a : ZMod 2, a ≠ a + 1 := by decide
private theorem zdouble : ∀ a : ZMod 2, a + a = 0 := by decide

open Classical in
/-- Indicator of zero. -/
private noncomputable def ind (x : F) : ZMod 2 := if x = 0 then 1 else 0

private theorem ind_zero : ind (0 : F) = 1 := by
  unfold ind
  exact ite_eq_left rfl

private theorem ind_ne {x : F} (h : x ≠ 0) : ind x = 0 := by
  unfold ind
  exact ite_eq_right h

/-! ### The labels -/

private noncomputable def cLab (x : F) : F × ZMod 2 := (x, ind x)

private noncomputable def dLab (p : Pattern F P) (x : F) : F × ZMod 2 :=
  (p.nxt.symm x, ind (p.nxt.symm x) + 1)

private noncomputable def colLab (p : Pattern F P) : Label F → F × ZMod 2
  | (false, i) => cLab i
  | (true, i) => dLab p i

private noncomputable def symLab (p : Pattern F P) : Label F → F × ZMod 2
  | (false, i) => dLab p i
  | (true, i) => cLab i

private noncomputable def rowLab (p : Pattern F P) : Row F P → F × ZMod 2
  | .inl false => (0, 0)
  | .inl true => (0, 1)
  | .inr (.inl i) => cLab i + dLab p i
  | .inr (.inr q) => cLab (p.idx (q, false)) + cLab (p.idx (q, true)) + (0, 1)

/-! ### The white equations -/

private theorem tw [CharP F 2] (g : F × ZMod 2) : g + g = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero g.1) (zdouble g.2)

private theorem eq_a [CharP F 2] (d : F × ZMod 2) : 0 + d + d = 0 := by
  rw [zero_add]
  exact tw d

private theorem eq_b [CharP F 2] (c d : F × ZMod 2) : c + d + c + d = 0 := by
  have e : c + d + c + d = (c + d) + (c + d) := by abel
  exact e.trans (tw _)

private theorem eq_c [CharP F 2] (c d : F × ZMod 2) : c + d + d + c = 0 := by
  have e : c + d + d + c = (c + d) + (c + d) := by abel
  exact e.trans (tw _)

private theorem eq_d [CharP F 2] (a c : F × ZMod 2) : a + c + (c + a) = 0 := by
  have e : a + c + (c + a) = (a + c) + (a + c) := by abel
  exact e.trans (tw _)

private theorem eq_e [CharP F 2] (x y a : F × ZMod 2) : x + y + a + x + (y + a) = 0 := by
  have e : x + y + a + x + (y + a) = (x + y + a) + (x + y + a) := by abel
  exact e.trans (tw _)

private theorem eq_f [CharP F 2] (x y a : F × ZMod 2) : x + y + a + y + (x + a) = 0 := by
  have e : x + y + a + y + (x + a) = (x + y + a) + (x + y + a) := by abel
  exact e.trans (tw _)

private theorem dLab_nxt (p : Pattern F P) (i : F) :
    dLab p (p.nxt i) = cLab i + ((0 : F), (1 : ZMod 2)) := by
  change (p.nxt.symm (p.nxt i), ind (p.nxt.symm (p.nxt i)) + 1) = (i, ind i) + ((0 : F), (1 : ZMod 2))
  rw [Equiv.symm_apply_apply]
  exact Prod.ext (add_zero i).symm rfl

private theorem labels_eq [CharP F 2] (p : Pattern F P) (x : Cell F P) :
    rowLab p (row x) + colLab p (col p x) + symLab p (white p x) = 0 := by
  rcases x with i | i | i | i | i | ⟨q, b⟩
  · exact eq_a (dLab p i)
  · exact eq_a (cLab i)
  · exact eq_b (cLab i) (dLab p i)
  · exact eq_c (cLab i) (dLab p i)
  · change ((0 : F), (1 : ZMod 2)) + cLab i + dLab p (p.nxt i) = 0
    rw [dLab_nxt]
    exact eq_d _ _
  · cases b
    · have hs : p.sw (p.idx (q, false)) = p.idx (q, true) := p.swap (q, false)
      change cLab (p.idx (q, false)) + cLab (p.idx (q, true)) + ((0 : F), (1 : ZMod 2)) +
        cLab (p.idx (q, false)) + dLab p (p.nxt (p.sw (p.idx (q, false)))) = 0
      rw [hs, dLab_nxt]
      exact eq_e _ _ _
    · have hs : p.sw (p.idx (q, true)) = p.idx (q, false) := p.swap (q, true)
      change cLab (p.idx (q, false)) + cLab (p.idx (q, true)) + ((0 : F), (1 : ZMod 2)) +
        cLab (p.idx (q, true)) + dLab p (p.nxt (p.sw (p.idx (q, true)))) = 0
      rw [hs, dLab_nxt]
      exact eq_f _ _ _

/-! ### Columns and symbols -/

private theorem cLab_inj {x y : F} (h : cLab x = cLab y) : x = y := by
  have e := congrArg Prod.fst h
  exact e

private theorem dLab_inj (p : Pattern F P) {x y : F} (h : dLab p x = dLab p y) : x = y := by
  have e := congrArg Prod.fst h
  have e' : p.nxt.symm x = p.nxt.symm y := e
  exact p.nxt.symm.injective e'

private theorem cLab_ne_dLab (p : Pattern F P) (x y : F) : cLab x ≠ dLab p y := by
  intro h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  have f1 : x = p.nxt.symm y := e1
  have f2 : ind x = ind (p.nxt.symm y) + 1 := e2
  rw [← f1] at f2
  exact zshift (ind x) f2

private theorem colLab_inj (p : Pattern F P) : Function.Injective (colLab p) := by
  rintro ⟨b, i⟩ ⟨d, j⟩ h
  cases b <;> cases d
  · have h' : cLab i = cLab j := h
    rw [cLab_inj h']
  · have h' : cLab i = dLab p j := h
    exact absurd h' (cLab_ne_dLab p i j)
  · have h' : dLab p i = cLab j := h
    exact absurd h'.symm (cLab_ne_dLab p j i)
  · have h' : dLab p i = dLab p j := h
    rw [dLab_inj p h']

private theorem symLab_inj (p : Pattern F P) : Function.Injective (symLab p) := by
  rintro ⟨b, i⟩ ⟨d, j⟩ h
  cases b <;> cases d
  · have h' : dLab p i = dLab p j := h
    rw [dLab_inj p h']
  · have h' : dLab p i = cLab j := h
    exact absurd h'.symm (cLab_ne_dLab p j i)
  · have h' : cLab i = dLab p j := h
    exact absurd h' (cLab_ne_dLab p i j)
  · have h' : cLab i = cLab j := h
    rw [cLab_inj h']

/-! ### Field facts -/

private theorem gen_ne_one {u : F} (hu : Generator u) : u ≠ 1 := by
  intro h
  refine hu.2.1 ?_
  rw [h, one_pow]

private theorem gen_inv_ne_one {u : F} (hu : Generator u) : u⁻¹ ≠ 1 := by
  intro h
  have e := mul_inv_cancel₀ hu.1
  rw [h, mul_one] at e
  exact gen_ne_one hu e

private theorem gen_inv_ne {u : F} (hu : Generator u) : u⁻¹ ≠ u := by
  intro h
  have e := mul_inv_cancel₀ hu.1
  rw [h, ← pow_two] at e
  exact hu.2.1 e

private theorem gen_add_one [CharP F 2] {u : F} (hu : Generator u) : u + 1 ≠ 0 := by
  intro h
  have h2 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero (1 : F)
  have e : u = 1 := by
    calc u = u + (1 + 1) := by rw [h2, add_zero]
      _ = u + 1 + 1 := (add_assoc u 1 1).symm
      _ = 1 := by rw [h, zero_add]
  exact gen_ne_one hu e

private theorem scale_inj [CharP F 2] {u : F} (hu : Generator u) {x y : F}
    (h : u * x + x = u * y + y) : x = y := by
  have e : (u + 1) * x = (u + 1) * y := by
    rw [add_mul, add_mul, one_mul, one_mul]
    exact h
  exact mul_left_cancel₀ (gen_add_one hu) e

private theorem scale_zero [CharP F 2] {u : F} (hu : Generator u) {x : F}
    (h : u * x + x = 0) : x = 0 := by
  have e : u * x + x = u * 0 + 0 := by
    rw [mul_zero, add_zero]
    exact h
  exact scale_inj hu e

/-! ### Row labels in normal form -/

private theorem pRow_nxt (p : Pattern F P) (x : F) :
    rowLab p (.inr (.inl (p.nxt x))) = (p.nxt x + x, ind (p.nxt x) + (ind x + 1)) := by
  change (p.nxt x + p.nxt.symm (p.nxt x), ind (p.nxt x) + (ind (p.nxt.symm (p.nxt x)) + 1)) =
    (p.nxt x + x, ind (p.nxt x) + (ind x + 1))
  rw [Equiv.symm_apply_apply]

private theorem pRow_shape (p : Pattern F P) {u : F} (hu0 : u ≠ 0) (hm : Moves p.nxt u) (x : F) :
    (x = 0 ∧ rowLab p (.inr (.inl (p.nxt x))) = ((1 : F), (0 : ZMod 2))) ∨
    (x = u⁻¹ ∧ rowLab p (.inr (.inl (p.nxt x))) = (u⁻¹, (0 : ZMod 2))) ∨
    (x ≠ 0 ∧ x ≠ u⁻¹ ∧ rowLab p (.inr (.inl (p.nxt x))) = (u * x + x, (1 : ZMod 2))) := by
  by_cases h0 : x = 0
  · refine Or.inl ⟨h0, ?_⟩
    rw [pRow_nxt, h0, hm.1, ind_zero, ind_ne (one_ne_zero : (1 : F) ≠ 0), add_zero (1 : F), z011]
  · by_cases h1 : x = u⁻¹
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      rw [pRow_nxt, h1, hm.2.1, ind_zero, ind_ne (inv_ne_zero hu0), zero_add u⁻¹, z101]
    · refine Or.inr (Or.inr ⟨h0, h1, ?_⟩)
      rw [pRow_nxt, hm.2.2 x h0 h1, ind_ne (mul_ne_zero hu0 h0), ind_ne h0, z001]

private theorem tRow_shape (p : Pattern F P) {u : F} (hu0 : u ≠ 0) {tag : P → Bool}
    (ht : Placed p u tag) (q : P) :
    (tag q = false ∧ rowLab p (.inr (.inr q)) = (u, (0 : ZMod 2))) ∨
    (tag q = true ∧ rowLab p (.inr (.inr q)) = (u * u⁻¹ + u⁻¹, (1 : ZMod 2))) := by
  have e0 : p.idx (q, false) = corner u (tag q) false := ht.2.2 (q, false)
  have e1 : p.idx (q, true) = corner u (tag q) true := ht.2.2 (q, true)
  cases hq : tag q
  · rw [hq] at e0 e1
    have f0 : p.idx (q, false) = 0 := e0
    have f1 : p.idx (q, true) = u := e1
    refine Or.inl ⟨rfl, ?_⟩
    change (p.idx (q, false) + p.idx (q, true) + 0,
      ind (p.idx (q, false)) + ind (p.idx (q, true)) + 1) = (u, (0 : ZMod 2))
    rw [f0, f1, ind_zero, ind_ne hu0, zero_add u, add_zero u, y101]
  · rw [hq] at e0 e1
    have f0 : p.idx (q, false) = 1 := e0
    have f1 : p.idx (q, true) = u⁻¹ := e1
    refine Or.inr ⟨rfl, ?_⟩
    change (p.idx (q, false) + p.idx (q, true) + 0,
      ind (p.idx (q, false)) + ind (p.idx (q, true)) + 1) = (u * u⁻¹ + u⁻¹, (1 : ZMod 2))
    rw [f0, f1, ind_ne (one_ne_zero : (1 : F) ≠ 0), ind_ne (inv_ne_zero hu0),
      mul_inv_cancel₀ hu0, add_zero (1 + u⁻¹), y001]

/-! ### Rows -/

private theorem pRow_ne_rho (p : Pattern F P) {u : F} (hu : Generator u) (hm : Moves p.nxt u)
    (x : F) : rowLab p (.inr (.inl (p.nxt x))) ≠ ((0 : F), (0 : ZMod 2)) := by
  intro h
  rcases pRow_shape p hu.1 hm x with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h
  · exact (one_ne_zero : (1 : F) ≠ 0) (Prod.mk.inj h).1
  · exact inv_ne_zero hu.1 (Prod.mk.inj h).1
  · exact z10 (Prod.mk.inj h).2

private theorem pRow_ne_sigma [CharP F 2] (p : Pattern F P) {u : F} (hu : Generator u)
    (hm : Moves p.nxt u) (x : F) :
    rowLab p (.inr (.inl (p.nxt x))) ≠ ((0 : F), (1 : ZMod 2)) := by
  intro h
  rcases pRow_shape p hu.1 hm x with ⟨-, e⟩ | ⟨-, e⟩ | ⟨h0, -, e⟩ <;> rw [e] at h
  · exact (one_ne_zero : (1 : F) ≠ 0) (Prod.mk.inj h).1
  · exact inv_ne_zero hu.1 (Prod.mk.inj h).1
  · exact h0 (scale_zero hu (Prod.mk.inj h).1)

private theorem tRow_ne_rho (p : Pattern F P) {u : F} (hu : Generator u) {tag : P → Bool}
    (ht : Placed p u tag) (q : P) :
    rowLab p (.inr (.inr q)) ≠ ((0 : F), (0 : ZMod 2)) := by
  intro h
  rcases tRow_shape p hu.1 ht q with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
  · exact hu.1 (Prod.mk.inj h).1
  · exact z10 (Prod.mk.inj h).2

private theorem tRow_ne_sigma [CharP F 2] (p : Pattern F P) {u : F} (hu : Generator u)
    {tag : P → Bool} (ht : Placed p u tag) (q : P) :
    rowLab p (.inr (.inr q)) ≠ ((0 : F), (1 : ZMod 2)) := by
  intro h
  rcases tRow_shape p hu.1 ht q with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h
  · exact z01 (Prod.mk.inj h).2
  · exact inv_ne_zero hu.1 (scale_zero hu (Prod.mk.inj h).1)

private theorem pRow_ne_tRow [CharP F 2] (p : Pattern F P) {u : F} (hu : Generator u)
    {tag : P → Bool} (ht : Placed p u tag) (x : F) (q : P) :
    rowLab p (.inr (.inl (p.nxt x))) ≠ rowLab p (.inr (.inr q)) := by
  intro h
  rcases pRow_shape p hu.1 ht.1 x with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, h1, e⟩ <;>
    rcases tRow_shape p hu.1 ht q with ⟨-, f⟩ | ⟨-, f⟩ <;> rw [e, f] at h
  · exact gen_ne_one hu (Prod.mk.inj h).1.symm
  · exact z01 (Prod.mk.inj h).2
  · exact gen_inv_ne hu (Prod.mk.inj h).1
  · exact z01 (Prod.mk.inj h).2
  · exact z10 (Prod.mk.inj h).2
  · exact h1 (scale_inj hu (Prod.mk.inj h).1)

private theorem pRow_inj [CharP F 2] (p : Pattern F P) {u : F} (hu : Generator u)
    (hm : Moves p.nxt u) {x y : F}
    (h : rowLab p (.inr (.inl (p.nxt x))) = rowLab p (.inr (.inl (p.nxt y)))) : x = y := by
  rcases pRow_shape p hu.1 hm x with ⟨hx, e⟩ | ⟨hx, e⟩ | ⟨-, -, e⟩ <;>
    rcases pRow_shape p hu.1 hm y with ⟨hy, f⟩ | ⟨hy, f⟩ | ⟨-, -, f⟩ <;> rw [e, f] at h
  · exact hx.trans hy.symm
  · exact absurd (Prod.mk.inj h).1.symm (gen_inv_ne_one hu)
  · exact absurd (Prod.mk.inj h).2 z01
  · exact absurd (Prod.mk.inj h).1 (gen_inv_ne_one hu)
  · exact hx.trans hy.symm
  · exact absurd (Prod.mk.inj h).2 z01
  · exact absurd (Prod.mk.inj h).2 z10
  · exact absurd (Prod.mk.inj h).2 z10
  · exact scale_inj hu (Prod.mk.inj h).1

private theorem tRow_inj (p : Pattern F P) {u : F} (hu0 : u ≠ 0) {tag : P → Bool}
    (ht : Placed p u tag) {q r : P}
    (h : rowLab p (.inr (.inr q)) = rowLab p (.inr (.inr r))) : q = r := by
  rcases tRow_shape p hu0 ht q with ⟨hq, e⟩ | ⟨hq, e⟩ <;>
    rcases tRow_shape p hu0 ht r with ⟨hr, f⟩ | ⟨hr, f⟩ <;> rw [e, f] at h
  · exact ht.2.1 (hq.trans hr.symm)
  · exact absurd (Prod.mk.inj h).2 z01
  · exact absurd (Prod.mk.inj h).2 z10
  · exact ht.2.1 (hq.trans hr.symm)

private theorem rowLab_inj [CharP F 2] (p : Pattern F P) {u : F} (hu : Generator u)
    {tag : P → Bool} (ht : Placed p u tag) : Function.Injective (rowLab p) := by
  have hm : Moves p.nxt u := ht.1
  have key : ∀ i : F, ∃ x, p.nxt x = i := fun i => ⟨p.nxt.symm i, p.nxt.apply_symm_apply i⟩
  intro a b h
  rcases a with (_ | _) | i | q
  · rcases b with (_ | _) | j | r
    · rfl
    · have h' : ((0 : F), (0 : ZMod 2)) = (0, 1) := h
      exact absurd (Prod.mk.inj h').2 z01
    · obtain ⟨y, rfl⟩ := key j
      exact absurd h.symm (pRow_ne_rho p hu hm y)
    · exact absurd h.symm (tRow_ne_rho p hu ht r)
  · rcases b with (_ | _) | j | r
    · have h' : ((0 : F), (1 : ZMod 2)) = (0, 0) := h
      exact absurd (Prod.mk.inj h').2 z10
    · rfl
    · obtain ⟨y, rfl⟩ := key j
      exact absurd h.symm (pRow_ne_sigma p hu hm y)
    · exact absurd h.symm (tRow_ne_sigma p hu ht r)
  · obtain ⟨x, rfl⟩ := key i
    rcases b with (_ | _) | j | r
    · exact absurd h (pRow_ne_rho p hu hm x)
    · exact absurd h (pRow_ne_sigma p hu hm x)
    · obtain ⟨y, rfl⟩ := key j
      rw [pRow_inj p hu hm h]
    · exact absurd h (pRow_ne_tRow p hu ht x r)
  · rcases b with (_ | _) | j | r
    · exact absurd h (tRow_ne_rho p hu ht q)
    · exact absurd h (tRow_ne_sigma p hu ht q)
    · obtain ⟨y, rfl⟩ := key j
      exact absurd h.symm (pRow_ne_tRow p hu ht y q)
    · rw [tRow_inj p hu.1 ht h]

/-- The white square of a placed twin pattern over a field of characteristic two
embeds in `F × ZMod 2`. -/
theorem labels [CharP F 2] (p : Pattern F P) (u : F) (hu : Generator u)
    (tag : P → Bool) (ht : Placed p u tag) : Embeds p (F × ZMod 2) :=
  ⟨rowLab p, colLab p, symLab p, rowLab_inj p hu ht, colLab_inj p, symLab_inj p, labels_eq p⟩

end TwinTrade

#print axioms TwinTrade.labels
