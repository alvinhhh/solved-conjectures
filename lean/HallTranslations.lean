import HallProjection

/-! Independent dilations on the second coordinate and an exact test
for all the codes for a fixed graph of directions. -/

namespace HallShift

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q]

def graph (b : Q → P) : Set (P × Q) := {z | z.1 = b z.2}

def steps (f : P → Q) (x : P) := (x, f x)

def row (f : P → Q) (b : Q → P) (t : P) (y : Q) := y - f (b y - t)

theorem row_iff {f : P → Q} {b : Q → P} :
    Code (steps f) (graph b) ↔ ∀ t, Function.Bijective (row f b t) := by
  have e (t u : P) (y : Q) :
      (t, row f b t y) + steps f u ∈ graph b ↔
        t + u = b (row f b t y + f u) := Iff.rfl
  have hit (t : P) (y : Q) : (t, row f b t y) + steps f (b y - t) ∈ graph b := by
    rw [e,row,sub_add_cancel,add_sub_cancel]
  constructor
  · intro h t
    constructor
    · intro y z hrow
      have hz := hit t z
      rw [← hrow] at hz
      have hu := (h (t,row f b t y)).unique (hit _ _) hz
      unfold row at hrow
      rw [hu] at hrow
      simpa only [sub_add_cancel] using congrArg (fun z' => z' + f (b z - t)) hrow
    · intro q
      obtain ⟨i,hi,_⟩ := h (t,q)
      change t + i = b (q + f i) at hi
      refine ⟨q + f i,?_⟩
      rw [row,← hi,add_sub_cancel_left,add_sub_cancel_right]
  · rintro h ⟨t,q⟩
    obtain ⟨y,rfl⟩ := (h t).surjective q
    refine ⟨b y - t,hit t y,?_⟩
    intro u hu
    rw [e] at hu
    have he : u = b (row f b t y + f u) - t := by rw [← hu,add_sub_cancel_left]
    have eq : row f b t y + f u = y := by
      apply (h t).injective
      change row f b t y + f u - f (b (row f b t y + f u) - t) = _
      rw [← he,add_sub_cancel_right]
    rw [eq] at hu
    rw [← hu,add_sub_cancel_left]

theorem nsmul_congr [Fintype P] {m n : ℕ} (h : m ≡ n [MOD Fintype.card P])
    (x : P) : m • x = n • x := by
  have reduce (j : ℕ) : j • x = (j % Fintype.card P) • x := by
    conv => lhs; rw [← Nat.mod_add_div j (Fintype.card P)]
    rw [add_smul,mul_comm,mul_smul,card_nsmul_eq_zero,smul_zero,add_zero]
  rw [reduce m, reduce n, show m % Fintype.card P = n % Fintype.card P from h]

variable [Fintype P] [Fintype Q]

theorem second_only {f : P → Q} {C : Set (P × Q)} (h : Code (steps f) C)
    (cop : (Fintype.card P).Coprime (Fintype.card Q)) (k : ℕ) :
    Code (steps (fun x => k • f x)) C := by
  obtain ⟨n,hp,hq⟩ := Nat.chineseRemainder cop 1 k
  let m := n + Fintype.card P * Fintype.card Q
  have hm : 0 < m := Nat.add_pos_right n (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have ep : m ≡ 1 [MOD Fintype.card P] := by
    change m % Fintype.card P = _
    rw [show m = n + Fintype.card P * Fintype.card Q from rfl,Nat.add_mul_mod_self_left]
    exact hp
  have eq : m ≡ k [MOD Fintype.card Q] := by
    change m % Fintype.card Q = _
    rw [show m = n + Fintype.card P * Fintype.card Q from rfl,Nat.add_mul_mod_self_right]
    exact hq
  have hc : m.Coprime (Fintype.card P) :=
    Nat.coprime_of_mul_modEq_one 1 (by rw [mul_one]; exact ep)
  have e : (fun i => m • steps f i) = steps (fun x => k • f x) := by
    funext i
    apply Prod.ext
    · change m • i = i
      rw [nsmul_congr ep,one_smul]
    · exact nsmul_congr eq (f i)
  rw [← e]
  exact h.multiplier m hm hc

theorem code_graph {f : P → Q} (cop : (Fintype.card P).Coprime (Fintype.card Q))
    {C : Set (P × Q)} (h : Code (steps f) C) :
    ∃! b, C = graph b := by
  have t := transversal h rfl cop
  let b (y : Q) : P := Classical.choose (t y).exists
  have hmem (y : Q) : (b y,y) ∈ C := Classical.choose_spec (t y).exists
  have hu (y : Q) (x : P) (hx : (x,y) ∈ C) : x = b y := (t y).unique hx (hmem y)
  refine ⟨b,?_,?_⟩
  · ext ⟨x,y⟩
    change (x,y) ∈ C ↔ x = b y
    exact ⟨hu y x,fun e => e.symm ▸ hmem y⟩
  · intro b' he
    funext y
    apply hu
    rw [he]
    rfl

end HallShift
