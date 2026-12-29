import CatalanReduced
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Two explicit readings of one alternating-block code. -/
namespace CatalanReturn
open List

abbrev LevelCode := List (ℕ × Bool)

/-- Remove a leading 01 only if another 01 follows it. -/
def trimPairs : Word → ℕ × Word
  | 0::1::0::1::t =>
    let p := trimPairs (0::1::t)
    (p.1 + 1, p.2)
  | w => (0,w)

theorem trim_core {u : Word} (hc : Cat u) (hne : u ≠ []) (r : Bool) :
    trimPairs (node u (bit r)) = (0,node u (bit r)) := by
  obtain ⟨t,rfl⟩ := first_zero hc hne
  cases t <;> cases r <;> rfl

theorem trim_alt (q : ℕ) (t : Word) :
    trimPairs (pairs q (0::1::t)) =
      (q+(trimPairs (0::1::t)).1, (trimPairs (0::1::t)).2) := by
  induction q with
  | zero => simp [pairs]
  | succ q ih =>
    have hp : ∃ v, pairs q (0::1::t) = 0::1::v := by
      cases q <;> exact ⟨_,rfl⟩
    obtain ⟨v,hv⟩ := hp
    rw [pairs, hv, trimPairs, ← hv, ih]
    simp [Nat.succ_add]

theorem trim_layer {u : Word} (hc : Cat u) (hne : u ≠ []) (q : ℕ) (r : Bool) :
    trimPairs (pairs q (node u (bit r))) = (q,node u (bit r)) := by
  have h := trim_core hc hne r
  obtain ⟨t,rfl⟩ := first_zero hc hne
  have hs : ∃ v, node (0::t) (bit r) = 0::1::v := ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := hs
  rw [hv, trim_alt, ← hv, h]
  rfl

def peel (b : Bool) (w : Word) : Word × (ℕ × Bool) :=
  let z := if b then trimPairs w else (0,w)
  let p := cut z.2.tail
  (p.1, z.1 + p.2.length / 2, decide (p.2.length % 2 = 1))

theorem peel_spec {u : Word} (hc : Cat u) (hne : u ≠ []) (b : Bool) (q : ℕ) (r : Bool) :
    peel b (layer b q r u) = (u,q,r) := by
  have hcut (v : Word) (hv : Cat v) : cut (node u v).tail = (u,v) := cut_lift u hv
  cases b with
  | false =>
    simp only [layer, peel, Bool.false_eq_true, ite_false,
      hcut _ (pairs_cat q (bit_cat r)), pairs_length]
    cases r <;> simp [bit]
    omega
  | true =>
    simp only [layer, peel, ite_true, trim_layer hc hne, hcut _ (bit_cat r)]
    cases r <;> simp [bit]

def readCode (b : Bool) : LevelCode → Word
  | [] => [0]
  | (q,r)::z => layer b q r (readCode b z)

def readFuel (b : Bool) : ℕ → Word → LevelCode
  | 0,_ => []
  | n+1,w => if w=[0] then [] else (peel b w).2 :: readFuel b n (peel b w).1

def getCode (b : Bool) (w : Word) : LevelCode := readFuel b w.length w

theorem read_good (b : Bool) (z : LevelCode) : Good b (readCode b z) := by
  induction z with
  | nil => exact good_zero b
  | cons e z ih => exact good_layer ih e.1 e.2

theorem read_not_zero {b : Bool} {u : Word} (hu : Good b u) (q : ℕ) (r : Bool) :
    layer b q r u ≠ [0] := by
  intro h
  have hn := length_pos_iff.mpr hu.2.2.2
  have hh := layer_length b q r u
  rw [h] at hh
  simp only [length_cons, length_nil] at hh
  omega

theorem fuel_read (b : Bool) (z : LevelCode) (n : ℕ) (hn : (readCode b z).length ≤ n) :
    readFuel b n (readCode b z) = z := by
  induction n generalizing z with
  | zero =>
    have he := (read_good b z).2.2.2
    exact False.elim (he (length_eq_zero_iff.mp (by omega)))
  | succ n ih =>
    rcases z with _ | ⟨⟨q,r⟩,z⟩
    · simp [readCode,readFuel]
    have hu := read_good b z
    rw [readCode, readFuel, ite_eq_right (read_not_zero hu q r), peel_spec hu.1 hu.2.2.2]
    rw [readCode, layer_length] at hn
    exact congrArg (List.cons (q,r)) (ih _ (by omega))

theorem code_read (b : Bool) (z : LevelCode) : getCode b (readCode b z) = z :=
  fuel_read b z _ (Nat.le_refl _)

theorem read_fuel {b : Bool} {w : Word} (hw : Good b w) (n : ℕ) (hn : w.length ≤ n) :
    readCode b (readFuel b n w) = w := by
  induction n generalizing w with
  | zero => exact False.elim (hw.2.2.2 (length_eq_zero_iff.mp (by omega)))
  | succ n ih =>
    by_cases hz : w=[0]
    · simp [hz,readCode,readFuel]
    obtain ⟨u,q,r,hu,rfl⟩ := open_layer hw hz
    rw [readFuel, ite_eq_right hz, peel_spec hu.1 hu.2.2.2]
    rw [layer_length] at hn
    exact congrArg (layer b q r) (ih hu (by change u.length ≤ n; omega))

theorem read_code {b : Bool} {w : Word} (hw : Good b w) :
    readCode b (getCode b w) = w := read_fuel hw _ (Nat.le_refl _)

def mass (f : ℕ → ℕ) (w : Word) : ℕ := (w.map f).sum

theorem mass_pairs (f : ℕ → ℕ) (q : ℕ) (w : Word) :
    mass f (pairs q w) = q*(f 0+f 1) + mass f w := by
  induction q with
  | zero => simp [pairs]
  | succ q ih =>
    change f 0 + (f 1 + mass f (pairs q w)) = _
    rw [ih, Nat.succ_mul]
    omega

theorem mass_node (f : ℕ → ℕ) (u v : Word) :
    mass f (node u v) = f 0 + mass (fun i => f (i+1)) u + mass f v := by
  simp [mass, node, liftWord, Function.comp_def, Nat.add_assoc]

theorem mass_layer (f : ℕ → ℕ) (b : Bool) (q : ℕ) (r : Bool) (u : Word) :
    mass f (layer b q r u) =
      f 0 + mass (fun i => f (i+1)) u + q*(f 0+f 1) + mass f (bit r) := by
  cases b <;> simp [layer,mass_node,mass_pairs] <;> omega

def initial (f : ℕ → ℕ) (w : Word) : ℕ := if w=[] then 0 else f 0

theorem stat_pairs (f : ℕ → ℕ) (q : ℕ) {v : Word} (hv : Cat v) :
    stat f (pairs q v) + initial f (pairs q v) =
    q*f 0 + stat f v + initial f v := by
  induction q with
  | zero => simp [pairs]
  | succ q ih =>
    change stat f (node [0] (pairs q v)) + f 0 = _
    rw [stat_node _ _ (pairs_cat q hv), stat_flat _ (by simp [Flat] : Flat [0]), Nat.succ_mul]
    simp only [initial,cons_ne_nil,false_or] at ih ⊢
    omega

theorem stat_layer (f : ℕ → ℕ) (b : Bool) (q : ℕ) (r : Bool) {u : Word} (hu : Cat u) (hn : u ≠ []) :
    stat f (layer b q r u) = stat (fun i => f (i+1)) u + (q+r.toNat)*f 0 := by
  have hb : initial f (bit r) = r.toNat * f 0 := by cases r <;> simp [bit,initial]
  cases b with
  | false =>
    have he := stat_pairs f q (bit_cat r)
    rw [stat_flat _ (bit_flat r), hb] at he
    simp only [layer, Bool.false_eq_true, ite_false, stat_node f u (pairs_cat q (bit_cat r))]
    simp only [initial, hn, false_or, Nat.add_mul] at he ⊢
    omega
  | true =>
    have he := stat_pairs f q (make_cat hu (bit_cat r))
    have hp : pairs q (node u (bit r)) ≠ [] := by
      intro h
      have hlen := pairs_length q (node u (bit r))
      rw [h,length_nil,node_length] at hlen
      omega
    have hz : node u (bit r) ≠ [] := by simp [node]
    rw [stat_node f u (bit_cat r),stat_flat _ (bit_flat r)] at he
    simp only [initial, hn, hp, hz, false_or, ite_false, layer, ite_true, Nat.add_mul] at he hb ⊢
    omega

theorem read_stats (b d : Bool) (z : LevelCode) :
    (readCode b z).length = (readCode d z).length ∧
    (∀ f, mass f (readCode b z) = mass f (readCode d z)) ∧
    (∀ f, stat f (readCode b z) = stat f (readCode d z)) := by
  induction z with
  | nil => exact ⟨rfl,fun _ => rfl, fun _ => rfl⟩
  | cons e z ih =>
    obtain ⟨q,r⟩ := e
    obtain ⟨hl,hm,hs⟩ := ih
    have ub := read_good b z
    have ud := read_good d z
    constructor
    · rw [readCode,readCode,layer_length,layer_length,hl]
    constructor
    · intro f
      rw [readCode,readCode,mass_layer,mass_layer,hm]
    · intro f
      rw [readCode,readCode,stat_layer _ _ _ _ ub.1 ub.2.2.2,
        stat_layer _ _ _ _ ud.1 ud.2.2.2, hs]

end CatalanReturn
