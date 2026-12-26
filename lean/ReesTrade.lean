import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
The two matchings for a color pair in the distinguished two-by-two subarray.
The block indices `false` and `true` mean 0 and 1. Group coordinates are in
the cyclic group of order `2 * Q`. The base color `t` need not be zero.
-/

namespace ReesResolve

abbrev TradeZ (Q : ℕ) := ZMod (2 * Q)
abbrev TradeLine (Q : ℕ) := Bool × TradeZ Q
abbrev TradeCell (Q : ℕ) := TradeLine Q × TradeLine Q

variable {Q s : ℕ}

/-- The only nonzero sandwich entry is in block (1,1). -/
def trade_entry (Q s : ℕ) (i j : Bool) : TradeZ Q :=
  if i && j then s else 0

/-- For the unit step there is a single offset, in block (0,1). -/
def trade_offset (Q s : ℕ) (i j : Bool) : TradeZ Q :=
  if s = 1 ∧ i = false ∧ j = true then 1 else 0

def trade_color (s : ℕ) (x : TradeCell Q) : TradeZ Q :=
  x.2.2 - x.1.2 - trade_offset Q s x.1.1 x.2.1 + trade_entry Q s x.1.1 x.2.1

def trade_symbol (s : ℕ) (x : TradeCell Q) : TradeZ Q :=
  x.1.2 + trade_entry Q s x.1.1 x.2.1 + x.2.2

/-- Equation (1) in the selected subarray. -/
theorem trade_color_iff (x : TradeCell Q) (t : TradeZ Q) :
    trade_color s x = t ↔
      x.2.2 = x.1.2 + t + trade_offset Q s x.1.1 x.2.1 - trade_entry Q s x.1.1 x.2.1 := by
  unfold trade_color
  constructor
  · intro ht
    rw [← ht]
    ring
  · intro ht
    rw [ht]
    ring

/-- Equation (2) applied to the actual product coordinate. -/
theorem trade_symbol_of_color (x : TradeCell Q) (t : TradeZ Q)
    (h : trade_color s x = t) :
    trade_symbol s x = 2 * x.1.2 + t + trade_offset Q s x.1.1 x.2.1 := by
  unfold trade_symbol
  rw [(trade_color_iff x t).mp h]
  ring

/-- Enumerate with multiplicity, even when the function identifies indices. -/
def trade_bag {I X : Type} [Fintype I] (f : I → X) : Multiset X :=
  (Finset.univ : Finset I).val.map f

/-- The target half of the cyclic group, translated by the chosen color. -/
def trade_half (t : TradeZ Q) : Multiset (TradeZ Q) :=
  trade_bag (fun g : Fin Q => 2 * (g.val : TradeZ Q) + t)

private theorem bag_equiv {I J X : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : I → X) (g : J → X) (h : ∀ i, f i = g (e i)) :
    trade_bag f = trade_bag g := by
  unfold trade_bag
  rw [← Finset.univ_map_equiv_to_embedding e, Finset.map_val, Multiset.map_map]
  exact congrArg (fun k : I → X => Multiset.map k Finset.univ.val) (funext h)

private theorem bag_bool {I X : Type} [Fintype I] (f : I × Bool → X) :
    trade_bag f = trade_bag (fun i => f (i, false)) + trade_bag (fun i => f (i, true)) := by
  let e (b : Bool) : I ↪ I × Bool := ⟨fun i => (i, b), fun _ _ h => congrArg Prod.fst h⟩
  let a (b : Bool) := (Finset.univ : Finset I).map (e b)
  have hd : Disjoint (a false) (a true) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, h⟩ := Finset.mem_map.mp hy
    have : true = false := congrArg Prod.snd h
    contradiction
  have hu : Finset.univ = (a false).disjUnion (a true) hd := by
    apply Finset.ext
    rintro ⟨i, b⟩
    cases b <;> simp [a, e]
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  unfold trade_bag
  rw [hu]
  change Multiset.map f (Multiset.map (e false) Finset.univ.val +
    Multiset.map (e true) Finset.univ.val) = _
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

/-- Successor and predecessor within an interval, including a singleton interval. -/
def trade_cycle (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨if i.val + 1 = n then 0 else i.val + 1, by split <;> omega⟩
  invFun i := ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h : i.val + 1 = n <;> simp [h]
    omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    split_ifs <;> omega

theorem trade_half_add_two (t : TradeZ Q) : trade_half (t + 2) = trade_half t := by
  unfold trade_half
  apply bag_equiv (trade_cycle Q)
  intro i
  change 2 * (i.val : TradeZ Q) + (t + 2) =
    2 * (↑(if i.val + 1 = Q then 0 else i.val + 1) : TradeZ Q) + t
  split
  · rename_i h
    have hz : (2 : TradeZ Q) * (↑i.val + 1) = 0 := by
      have hh : (↑(2 * (i.val + 1) : ℕ) : TradeZ Q) = 0 := by
        rw [h]
        exact ZMod.natCast_self _
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hh
    rw [Nat.cast_zero]
    calc
      _ = 2 * ((i.val : TradeZ Q) + 1) + t := by ring
      _ = _ := by rw [hz, mul_zero]
  · rw [Nat.cast_add, Nat.cast_one]
    ring

/-- Shifting by any even residue leaves the same multiset, with no assumption
that the ambient order is a power of two. -/
theorem trade_half_even_shift (t : TradeZ Q) (k : ℕ) :
    trade_half (t + 2 * (k : TradeZ Q)) = trade_half t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : t + 2 * (↑(k + 1) : TradeZ Q) = t + 2 * (k : TradeZ Q) + 2 := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [h, trade_half_add_two, ih]

private def pairNat (i : Fin Q × Bool) : ℕ :=
  2 * i.1.val + if i.2 then 1 else 0

private theorem pair_bound (i : Fin Q × Bool) : pairNat i < 2 * Q := by
  unfold pairNat
  split <;> omega

private theorem pair_injective (t : TradeZ Q) :
    Function.Injective (fun i : Fin Q × Bool => (pairNat i : TradeZ Q) + t) := by
  intro i j h
  have he := congrArg ZMod.val (add_right_cancel h)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (pair_bound i),
    Nat.mod_eq_of_lt (pair_bound j)] at he
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  cases b <;> cases d <;> simp [pairNat] at he ⊢ <;> omega

/-- The translated halves exhaust all residues once each, including at Q = 1. -/
theorem trade_halves [NeZero Q] (t : TradeZ Q) :
    trade_half t + trade_half (t + 1) = (Finset.univ : Finset (TradeZ Q)).val := by
  let f : Fin Q × Bool → TradeZ Q := fun i => (pairNat i : TradeZ Q) + t
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨pair_injective t, ?_⟩
    simp [TradeZ, ZMod.card, Nat.mul_comm]
  let e := Equiv.ofBijective f hf
  have hb : trade_bag f = (Finset.univ : Finset (TradeZ Q)).val := by
    calc
      _ = trade_bag (fun x : TradeZ Q => x) := bag_equiv e _ _ (fun _ => rfl)
      _ = _ := Multiset.map_id' _
  rw [← hb, bag_bool]
  unfold trade_half
  congr 1
  · apply congrArg trade_bag
    funext g
    simp [f, pairNat]
  · apply congrArg trade_bag
    funext g
    simp [f, pairNat]
    ring

/-- In the long-step case this equivalence partitions the half-interval into
consecutive intervals of size s. The outer and inner coordinates are the
interval number and the position in it. -/
def trade_index (hs : s ∣ Q) : Fin (Q / s) × Fin s ≃ Fin Q :=
  finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hs))

theorem trade_index_val (hs : s ∣ Q) (i : Fin (Q / s) × Fin s) :
    (trade_index hs i).val = i.1.val * s + i.2.val := by
  simp [trade_index, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- A matching has one entry for each index. Its column is fixed while its
row index is moved by a permutation. -/
def trade_matching {I : Type} [Fintype I] (r c : I → TradeLine Q)
    (σ : Equiv.Perm I) : Multiset (TradeCell Q) :=
  trade_bag (fun i => (r (σ i), c i))

/-- The two matchings exchange colors. The common multiset consists of the
symbols that cancel in this exchange. Equalities of line multisets apply to
every line, including lines with zero selected entries. -/
structure TradeCertificate (s : ℕ) (t : TradeZ Q) (old new : Multiset (TradeCell Q))
    (common : Multiset (TradeZ Q)) : Prop where
  oldColor : ∀ x ∈ old, trade_color s x = t
  newColor : ∀ x ∈ new, trade_color s x = t + 1
  separated : ∀ x ∈ old, x ∉ new
  oldNodup : old.Nodup
  newNodup : new.Nodup
  rows : old.map Prod.fst = new.map Prod.fst
  columns : old.map Prod.snd = new.map Prod.snd
  rowNodup : (old.map Prod.fst).Nodup
  columnNodup : (old.map Prod.snd).Nodup
  lost : old.map (trade_symbol s) = common + trade_half t
  gained : new.map (trade_symbol s) = common + trade_half (t + 1)

private theorem bag_nodup {I X : Type} [Fintype I] {f : I → X}
    (hf : Function.Injective f) : (trade_bag f).Nodup :=
  (Finset.univ.map (⟨f, hf⟩ : I ↪ X)).nodup

private theorem color_ne [NeZero Q] (t : TradeZ Q) : t ≠ t + 1 := by
  intro h
  have he : (0 : TradeZ Q) = 1 := add_left_cancel (show t + 0 = t + 1 by rw [add_zero, ← h])
  have hq : 1 < 2 * Q := by
    have := NeZero.ne Q
    omega
  have hv : (1 : TradeZ Q).val = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hq] using ZMod.val_natCast (2 * Q) 1
  rw [← he, ZMod.val_zero] at hv
  contradiction

private theorem certify [NeZero Q] {I : Type} [Fintype I]
    (t : TradeZ Q) (r c : I → TradeLine Q) (σ : Equiv.Perm I)
    (common : Multiset (TradeZ Q))
    (hr : Function.Injective r) (hc : Function.Injective c)
    (h₀ : ∀ i, trade_color s (r i, c i) = t)
    (h₁ : ∀ i, trade_color s (r (σ i), c i) = t + 1)
    (hz₀ : trade_bag (fun i => trade_symbol s (r i, c i)) = common + trade_half t)
    (hz₁ : trade_bag (fun i => trade_symbol s (r (σ i), c i)) =
      common + trade_half (t + 1)) :
    TradeCertificate s t (trade_matching r c (Equiv.refl I)) (trade_matching r c σ) common := by
  have hleft : ∀ x ∈ trade_matching r c (Equiv.refl I), trade_color s x = t := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact h₀ i
  have hright : ∀ x ∈ trade_matching r c σ, trade_color s x = t + 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact h₁ i
  have hn (e : Equiv.Perm I) : (trade_matching r c e).Nodup := by
    apply bag_nodup
    intro i j h
    exact hc (congrArg Prod.snd h)
  refine ⟨hleft, hright, ?_, hn _, hn _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hy
    exact color_ne t ((hleft x hx).symm.trans (hright x hy))
  · unfold trade_matching trade_bag
    rw [Multiset.map_map, Multiset.map_map]
    exact (bag_equiv σ (fun i => r (σ i)) r (fun _ => rfl)).symm
  · unfold trade_matching trade_bag
    rw [Multiset.map_map, Multiset.map_map]
    rfl
  · unfold trade_matching trade_bag
    rw [Multiset.map_map]
    exact bag_nodup hr
  · unfold trade_matching trade_bag
    rw [Multiset.map_map]
    exact bag_nodup hc
  · unfold trade_matching trade_bag
    rw [Multiset.map_map]
    exact hz₀
  · unfold trade_matching trade_bag
    rw [Multiset.map_map]
    exact hz₁

private theorem lower_injective (Q : ℕ) :
    Function.Injective (fun i : Fin Q => (i.val : TradeZ Q)) := by
  intro i j h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show i.val < 2 * Q by omega),
    Nat.mod_eq_of_lt (show j.val < 2 * Q by omega)] at he
  exact Fin.ext he

/-! ### Intervals of length at least two -/

abbrev TradeIndex (Q s : ℕ) := Fin (Q / s) × Fin s

def trade_longRow (hs : s ∣ Q) (i : TradeIndex Q s) : TradeLine Q :=
  (if i.2.val = 0 then false else true, (trade_index hs i).val)

def trade_longCol (hs : s ∣ Q) (t : TradeZ Q) (i : TradeIndex Q s) : TradeLine Q :=
  (if i.2.val = 0 then true else false, (↑(trade_index hs i).val : TradeZ Q) + t)

/-- Cyclic predecessor acts only on the position within its interval. -/
def trade_pred (Q s : ℕ) : Equiv.Perm (TradeIndex Q s) :=
  Equiv.prodCongr (Equiv.refl _) (trade_cycle s).symm

theorem trade_pred_val (hs : s ∣ Q) (i : TradeIndex Q s) :
    (trade_index hs (trade_pred Q s i)).val =
      i.1.val * s + if i.2.val = 0 then s - 1 else i.2.val - 1 := by
  rw [trade_index_val]
  rfl

private theorem long_colors (hs : s ∣ Q) (hs₂ : 2 ≤ s) (t : TradeZ Q)
    (i : TradeIndex Q s) :
    trade_color s (trade_longRow hs i, trade_longCol hs t i) = t ∧
    trade_color s (trade_longRow hs (trade_pred Q s i), trade_longCol hs t i) = t + 1 := by
  have hne : s ≠ 1 := by omega
  constructor
  · apply (trade_color_iff _ _).mpr
    by_cases hz : i.2.val = 0 <;>
      simp [trade_longRow, trade_longCol, trade_offset, trade_entry, hne, hz]
  · apply (trade_color_iff _ _).mpr
    have hp : (trade_pred Q s i).2.val = if i.2.val = 0 then s - 1 else i.2.val - 1 := rfl
    have hpi := trade_pred_val hs i
    have hi := trade_index_val hs i
    by_cases hz : i.2.val = 0
    · have hlast : s - 1 ≠ 0 := by omega
      have hs₁ : 1 ≤ s := by omega
      simp [trade_longRow, trade_longCol, trade_offset, trade_entry, hne, hp, hpi, hi,
        hz, hlast, Nat.cast_sub hs₁]
      ring
    · have hi₁ : 1 ≤ i.2.val := by omega
      simp [trade_longRow, trade_longCol, trade_offset, trade_entry, hne, hp, hpi, hi,
        hz, Nat.cast_sub hi₁]
      ring

/-- Both colors and both products at each column, including the wrap to the
last row of the same interval. -/
theorem trade_long_equations (hs : s ∣ Q) (hs₂ : 2 ≤ s) (t : TradeZ Q)
    (i : TradeIndex Q s) :
    trade_color s (trade_longRow hs i, trade_longCol hs t i) = t ∧
    trade_color s (trade_longRow hs (trade_pred Q s i), trade_longCol hs t i) = t + 1 ∧
    trade_symbol s (trade_longRow hs i, trade_longCol hs t i) =
      2 * (↑(trade_index hs i).val : TradeZ Q) + t ∧
    trade_symbol s (trade_longRow hs (trade_pred Q s i), trade_longCol hs t i) =
      2 * (↑(trade_index hs (trade_pred Q s i)).val : TradeZ Q) + (t + 1) := by
  obtain ⟨h₀, h₁⟩ := long_colors hs hs₂ t i
  have hne : s ≠ 1 := by omega
  refine ⟨h₀, h₁, ?_, ?_⟩
  · simpa [trade_longRow, trade_offset, hne] using trade_symbol_of_color _ _ h₀
  · simpa [trade_longRow, trade_offset, hne] using trade_symbol_of_color _ _ h₁

/-- All intervals simultaneously. Their rows and columns are distinct, and
the gained products are reindexed by cyclic predecessor on each interval. -/
theorem trade_long [NeZero Q] (hs : s ∣ Q) (hs₂ : 2 ≤ s) (t : TradeZ Q) :
    TradeCertificate s t
      (trade_matching (trade_longRow hs) (trade_longCol hs t) (Equiv.refl _))
      (trade_matching (trade_longRow hs) (trade_longCol hs t) (trade_pred Q s)) 0 := by
  have he := trade_long_equations hs hs₂ t
  apply certify
  · intro i j h
    exact (trade_index hs).injective (lower_injective Q (congrArg Prod.snd h))
  · intro i j h
    exact (trade_index hs).injective (lower_injective Q (add_right_cancel (congrArg Prod.snd h)))
  · exact fun i => (he i).1
  · exact fun i => (he i).2.1
  · rw [zero_add]
    exact bag_equiv (trade_index hs) _ _ (fun i => (he i).2.2.1)
  · rw [zero_add]
    exact bag_equiv ((trade_pred Q s).trans (trade_index hs)) _ _ (fun i => (he i).2.2.2)

/-! ### Rectangles for step one -/

abbrev TradeUnitIndex (Q : ℕ) := Fin Q × Bool

def trade_unitRow (i : TradeUnitIndex Q) : TradeLine Q :=
  (i.2, (i.1.val : TradeZ Q) + if i.2 then 1 else 0)

def trade_unitCol (t : TradeZ Q) (i : TradeUnitIndex Q) : TradeLine Q :=
  (!i.2, (i.1.val : TradeZ Q) + t + 1)

def trade_flip (Q : ℕ) : Equiv.Perm (TradeUnitIndex Q) where
  toFun i := (i.1, !i.2)
  invFun i := (i.1, !i.2)
  left_inv i := by simp
  right_inv i := by simp

/-- At each column of the rectangle, the first cell is on the diagonal and
the second is off it. The first column has block index 1, the second 0. -/
theorem trade_unit_equations (t : TradeZ Q) (i : TradeUnitIndex Q) :
    trade_color 1 (trade_unitRow i, trade_unitCol t i) = t ∧
    trade_color 1 (trade_unitRow (trade_flip Q i), trade_unitCol t i) = t + 1 ∧
    trade_symbol 1 (trade_unitRow i, trade_unitCol t i) =
      2 * (i.1.val : TradeZ Q) + (if i.2 then t + 2 else t + 1) ∧
    trade_symbol 1 (trade_unitRow (trade_flip Q i), trade_unitCol t i) =
      2 * (i.1.val : TradeZ Q) + (if i.2 then t + 1 else (t + 1) + 2) := by
  obtain ⟨g, b⟩ := i
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases b <;>
    simp [trade_color, trade_symbol, trade_unitRow, trade_unitCol, trade_entry,
      trade_offset, trade_flip] <;> ring

/-- The two cells with product 2g+t+1 give the common term. The remaining
products run over the two translated halves via a cyclic shift by one in g. -/
theorem trade_unit [NeZero Q] (t : TradeZ Q) :
    TradeCertificate 1 t
      (trade_matching trade_unitRow (trade_unitCol t) (Equiv.refl _))
      (trade_matching trade_unitRow (trade_unitCol t) (trade_flip Q)) (trade_half (t + 1)) := by
  have he := trade_unit_equations t
  apply certify
  · rintro ⟨i, b⟩ ⟨j, d⟩ h
    have hb : b = d := congrArg Prod.fst h
    subst d
    have hh : (i.val : TradeZ Q) + (if b then 1 else 0) =
        (j.val : TradeZ Q) + (if b then 1 else 0) := congrArg Prod.snd h
    have hij : i = j := lower_injective Q (add_right_cancel hh)
    rw [hij]
  · rintro ⟨i, b⟩ ⟨j, d⟩ h
    have hb : (!b) = (!d) := congrArg Prod.fst h
    have hd : b = d := by simpa using hb
    have hh : (i.val : TradeZ Q) + t + 1 = (j.val : TradeZ Q) + t + 1 := congrArg Prod.snd h
    have hij : i = j := lower_injective Q (add_right_cancel (add_right_cancel hh))
    rw [hij, hd]
  · exact fun i => (he i).1
  · exact fun i => (he i).2.1
  · rw [bag_bool]
    calc
      _ = trade_half (t + 1) + trade_half (t + 2) := by
        exact congrArg₂ (· + ·)
          (bag_equiv (Equiv.refl (Fin Q)) _ _ (fun i => (he (i, false)).2.2.1))
          (bag_equiv (Equiv.refl (Fin Q)) _ _ (fun i => (he (i, true)).2.2.1))
      _ = _ := by rw [trade_half_add_two]
  · rw [bag_bool]
    calc
      _ = trade_half ((t + 1) + 2) + trade_half (t + 1) := by
        exact congrArg₂ (· + ·)
          (bag_equiv (Equiv.refl (Fin Q)) _ _ (fun i => (he (i, false)).2.2.2))
          (bag_equiv (Equiv.refl (Fin Q)) _ _ (fun i => (he (i, true)).2.2.2))
      _ = _ := by rw [trade_half_add_two]

/-- A local trade for every positive divisor of Q. -/
theorem trade_exists [NeZero Q] (hs : s ∣ Q) (hs₁ : 1 ≤ s) (t : TradeZ Q) :
    ∃ old new common, TradeCertificate s t old new common := by
  by_cases h : s = 1
  · subst s
    exact ⟨_, _, _, trade_unit t⟩
  · exact ⟨_, _, _, trade_long hs (by omega) t⟩

/-! ### The resulting correction -/

private theorem double_val (i : Fin Q) :
    ((2 : TradeZ Q) * i.val).val = 2 * i.val := by
  have h : 2 * i.val < 2 * Q := by omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.mod_eq_of_lt h] using
    ZMod.val_natCast (2 * Q) (2 * i.val)

theorem trade_zero_mem [NeZero Q] (x : TradeZ Q) :
    x ∈ trade_half (0 : TradeZ Q) ↔ x.val % 2 = 0 := by
  unfold trade_half trade_bag
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    rw [add_zero, double_val]
    omega
  · intro hx
    have hlt : x.val < 2 * Q := ZMod.val_lt x
    let i : Fin Q := ⟨x.val / 2, by omega⟩
    refine Multiset.mem_map.mpr ⟨i, ?_, ?_⟩
    · change i ∈ (Finset.univ : Finset (Fin Q))
      exact Finset.mem_univ i
    apply ZMod.val_injective
    rw [add_zero, double_val]
    dsimp [i]
    omega

/-- A pair based at an even color loses exactly one copy of every even
residue and gains exactly one copy of every odd residue in the first color.
Reading the same equations backwards gives the change in the second color. -/
theorem trade_symbol_count [NeZero Q] (k : ℕ) {old new : Multiset (TradeCell Q)}
    {common : Multiset (TradeZ Q)}
    (h : TradeCertificate s (2 * (k : TradeZ Q)) old new common) (x : TradeZ Q) :
    if x.val % 2 = 0 then
      (old.map (trade_symbol s)).count x = (new.map (trade_symbol s)).count x + 1
    else
      (new.map (trade_symbol s)).count x = (old.map (trade_symbol s)).count x + 1 := by
  let t := 2 * (k : TradeZ Q)
  have sum : (trade_half t).count x + (trade_half (t + 1)).count x = 1 := by
    rw [← Multiset.count_add, trade_halves]
    exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)
  have parity : 0 < (trade_half t).count x ↔ x.val % 2 = 0 := by
    have ht : trade_half t = trade_half (0 : TradeZ Q) := by
      simpa only [zero_add] using trade_half_even_shift (0 : TradeZ Q) k
    rw [ht, Multiset.count_pos, trade_zero_mem]
  rw [h.lost, h.gained, Multiset.count_add, Multiset.count_add]
  dsimp only [t] at sum parity
  split <;> omega

/-- With the two untraded symbol multisets left arbitrary, the initial
one-copy excess and deficit disappear simultaneously. For an array of
odd block count B, the base is B-1 full copies of the group. -/
theorem trade_balance [NeZero Q] {t : TradeZ Q} {old new : Multiset (TradeCell Q)}
    {common : Multiset (TradeZ Q)} (h : TradeCertificate s t old new common)
    (a b base : Multiset (TradeZ Q))
    (ha : a + old.map (trade_symbol s) = base + trade_half t + trade_half t)
    (hb : b + new.map (trade_symbol s) = base + trade_half (t + 1) + trade_half (t + 1)) :
    a + new.map (trade_symbol s) = base + (Finset.univ : Finset (TradeZ Q)).val ∧
    b + old.map (trade_symbol s) = base + (Finset.univ : Finset (TradeZ Q)).val := by
  rw [h.lost, ← add_assoc] at ha
  rw [h.gained, ← add_assoc] at hb
  have ha' : a + common = base + trade_half t := add_right_cancel ha
  have hb' : b + common = base + trade_half (t + 1) := add_right_cancel hb
  constructor
  · rw [h.gained, ← add_assoc, ha', add_assoc, trade_halves]
  · rw [h.lost, ← add_assoc, hb', add_assoc, add_comm (trade_half (t + 1)), trade_halves]

/-- Different canonical pairs use disjoint sets of cells. This applies to
any witnesses satisfying the color conditions of the two certificates. -/
theorem trade_pair_disjoint {k l : Fin Q} (hne : k ≠ l)
    {a b c d : Multiset (TradeCell Q)} {u v : Multiset (TradeZ Q)}
    (hk : TradeCertificate s (2 * (k.val : TradeZ Q)) a b u)
    (hl : TradeCertificate s (2 * (l.val : TradeZ Q)) c d v) :
    ∀ x ∈ a + b, x ∉ c + d := by
  have colors (i : Fin Q) {old new : Multiset (TradeCell Q)}
      {common : Multiset (TradeZ Q)}
      (h : TradeCertificate s (2 * (i.val : TradeZ Q)) old new common)
      (x : TradeCell Q) (hx : x ∈ old + new) :
      ∃ b : Bool, trade_color s x = (pairNat (i, b) : TradeZ Q) + 0 := by
    rcases Multiset.mem_add.mp hx with ho | hn
    · exact ⟨false, by simp [pairNat, h.oldColor x ho]⟩
    · exact ⟨true, by simp [pairNat, h.newColor x hn]⟩
  intro x hx hy
  obtain ⟨b₁, h₁⟩ := colors k hk x hx
  obtain ⟨b₂, h₂⟩ := colors l hl x hy
  have he : (k, b₁) = (l, b₂) := pair_injective (0 : TradeZ Q) (h₁.symm.trans h₂)
  exact hne (congrArg Prod.fst he)

#print axioms trade_color_iff
#print axioms trade_symbol_of_color
#print axioms trade_half_add_two
#print axioms trade_half_even_shift
#print axioms trade_halves
#print axioms trade_index_val
#print axioms trade_pred_val
#print axioms trade_long_equations
#print axioms trade_long
#print axioms trade_unit_equations
#print axioms trade_unit
#print axioms trade_exists
#print axioms trade_zero_mem
#print axioms trade_symbol_count
#print axioms trade_balance
#print axioms trade_pair_disjoint

end ReesResolve

#print axioms ReesResolve.TradeZ
#print axioms ReesResolve.TradeLine
#print axioms ReesResolve.TradeCell
#print axioms ReesResolve.trade_entry
#print axioms ReesResolve.trade_offset
#print axioms ReesResolve.trade_color
#print axioms ReesResolve.trade_symbol
#print axioms ReesResolve.trade_bag
#print axioms ReesResolve.trade_half
#print axioms ReesResolve.trade_cycle
#print axioms ReesResolve.trade_index
#print axioms ReesResolve.trade_matching
#print axioms ReesResolve.TradeCertificate
#print axioms ReesResolve.TradeIndex
#print axioms ReesResolve.trade_longRow
#print axioms ReesResolve.trade_longCol
#print axioms ReesResolve.trade_pred
#print axioms ReesResolve.TradeUnitIndex
#print axioms ReesResolve.trade_unitRow
#print axioms ReesResolve.trade_unitCol
#print axioms ReesResolve.trade_flip
