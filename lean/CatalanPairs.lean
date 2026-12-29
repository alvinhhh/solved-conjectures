import CatalanAvoid
import Mathlib.Logic.Equiv.Defs

namespace CatalanReturn

def SameStats (w z : Word) : Prop := z.length = w.length ∧ desc z = desc w

theorem sameStats_refl (w : Word) : SameStats w w := ⟨rfl, rfl⟩

theorem sameLength_empty {w z : Word} (h : z.length = w.length) :
    z = [] ↔ w = [] := by
  constructor
  · intro hz
    apply List.length_eq_zero_iff.mp
    simpa [hz] using h.symm
  · intro hw
    apply List.length_eq_zero_iff.mp
    simpa [hw] using h

theorem sameStats_node {u v x y : Word} (hv : Cat v) (hy : Cat y)
    (huStats : SameStats u x) (hvStats : SameStats v y) :
    SameStats (node u v) (node x y) := by
  rcases huStats with ⟨hlu, hdu⟩
  rcases hvStats with ⟨hlv, hdv⟩
  constructor
  · simp only [node_length, hlu, hlv]
  · rw [desc_node x hy, desc_node u hv, hdu, hdv]
    simp only [sameLength_empty hlu, sameLength_empty hlv]

theorem sameStats_swap {u v x y : Word} (hv : Cat v) (hx : Cat x)
    (huStats : SameStats u x) (hvStats : SameStats v y) :
    SameStats (node u v) (node y x) := by
  rcases huStats with ⟨hlu, hdu⟩
  rcases hvStats with ⟨hlv, hdv⟩
  constructor
  · simp only [node_length, hlu, hlv]
    omega
  · rw [desc_node y hx, desc_node u hv, hdu, hdv]
    simp only [sameLength_empty hlu, sameLength_empty hlv, or_comm, Nat.add_comm]

def pairShape (always backwards : Bool) : Shape :=
  if always then
    if backwards then .p012 else .p001
  else
    if backwards then .p120 else .p101

def PairResult (p : Shape) (w z : Word) : Prop :=
  Cat z ∧ Avoid p z ∧ SameStats w z

def pairStep (always backwards : Bool) (f : Word → Word) (u v : Word) : Word :=
  if always then
    if backwards then node (f v) u else node v (f u)
  else if u = [] then
    node [] (f v)
  else if v = [] then
    node (f u) []
  else
    if backwards then node (f v) u else node v (f u)

def pairFuel (always backwards : Bool) : ℕ → Word → Word
  | 0, w => w
  | _ + 1, [] => []
  | k + 1, _ :: t =>
      pairStep always backwards (pairFuel always backwards k) (cut t).1 (cut t).2

@[simp]
theorem pairFuel_nil (always backwards : Bool) (k : ℕ) :
    pairFuel always backwards k [] = [] := by
  cases k <;> rfl

theorem pairFuel_node (always backwards : Bool) (k : ℕ) (u v : Word)
    (hv : Cat v) :
    pairFuel always backwards (k + 1) (node u v) =
      pairStep always backwards (pairFuel always backwards k) u v := by
  simp only [pairFuel, node, cut_lift u hv]

theorem pairKeepLeft (backwards : Bool) {v y : Word} (hv : Cat v)
    (hy : PairResult (pairShape false backwards) v y) :
    PairResult (pairShape false backwards) (node [] v) (node [] y) := by
  rcases hy with ⟨hy, hay, hsy⟩
  refine ⟨make_cat cat_nil hy, ?_, sameStats_node hv hy (sameStats_refl []) hsy⟩
  apply (avoid_node _ cat_nil hy).mpr
  refine ⟨avoid_nil _, hay, ?_⟩
  cases backwards <;> simp [pairShape, Allowed, Flat]

theorem pairKeepRight (backwards : Bool) {u x : Word}
    (hx : PairResult (pairShape false backwards) u x) :
    PairResult (pairShape false backwards) (node u []) (node x []) := by
  rcases hx with ⟨hx, hax, hsx⟩
  refine ⟨make_cat hx cat_nil, ?_,
    sameStats_node cat_nil cat_nil hsx (sameStats_refl [])⟩
  apply (avoid_node _ hx cat_nil).mpr
  refine ⟨hax, avoid_nil _, ?_⟩
  cases backwards <;> simp [pairShape, Allowed, Flat]

theorem pairSwapForward (always : Bool) {u v x : Word} (hv : Cat v)
    (hf : Flat v) (hx : PairResult (pairShape always true) u x) :
    PairResult (pairShape always true) (node u v) (node v x) := by
  rcases hx with ⟨hx, hax, hsx⟩
  refine ⟨make_cat hv hx, ?_, sameStats_swap hv hx hsx (sameStats_refl v)⟩
  apply (avoid_node _ hv hx).mpr
  refine ⟨flat_avoid _ hf, hax, ?_⟩
  cases always <;> simp [pairShape, Allowed, hf]

theorem pairSwapBackward (always : Bool) {u v y : Word} (hu : Cat u)
    (hv : Cat v) (hf : Flat u) (hy : PairResult (pairShape always false) v y) :
    PairResult (pairShape always false) (node u v) (node y u) := by
  rcases hy with ⟨hy, hay, hsy⟩
  refine ⟨make_cat hy hu, ?_, sameStats_swap hv hu (sameStats_refl u) hsy⟩
  apply (avoid_node _ hy hu).mpr
  refine ⟨hay, flat_avoid _ hf, ?_⟩
  cases always <;> simp [pairShape, Allowed, hf]

theorem pairFuel_spec (always backwards : Bool) (k : ℕ) {w : Word}
    (hc : Cat w) (ha : Avoid (pairShape always backwards) w)
    (hk : w.length ≤ k) :
    PairResult (pairShape always (!backwards)) w (pairFuel always backwards k w) := by
  induction k generalizing always backwards w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact ⟨cat_nil, avoid_nil _, sameStats_refl []⟩
  | succ k ih =>
    by_cases hw : w = []
    · subst w
      simpa only [pairFuel_nil] using
        (show PairResult (pairShape always (!backwards)) [] [] from
          ⟨cat_nil, avoid_nil _, sameStats_refl []⟩)
    obtain ⟨u, v, rfl, hu, hv⟩ := first_return hc hw
    have hn := node_length u v
    have hku : u.length ≤ k := by omega
    have hkv : v.length ≤ k := by omega
    obtain ⟨hau, hav, hr⟩ := (avoid_node _ hu hv).mp ha
    have su := ih (always := always) (backwards := backwards) (w := u) hu hau hku
    have sv := ih (always := always) (backwards := backwards) (w := v) hv hav hkv
    simp only [pairFuel_node always backwards k u v hv]
    cases always with
    | false =>
      by_cases hu0 : u = []
      · subst u
        simpa [pairStep] using pairKeepLeft (!backwards) hv sv
      by_cases hv0 : v = []
      · subst v
        simpa [pairStep, hu0] using pairKeepRight (!backwards) su
      cases backwards with
      | false =>
        have hf : Flat v := by simpa [pairShape, Allowed, hu0] using hr
        simpa [pairStep, hu0, hv0] using pairSwapForward false hv hf su
      | true =>
        have hf : Flat u := by simpa [pairShape, Allowed, hv0] using hr
        simpa [pairStep, hu0, hv0] using pairSwapBackward false hu hv hf sv
    | true =>
      cases backwards with
      | false =>
        have hf : Flat v := by simpa [pairShape, Allowed] using hr
        simpa [pairStep] using pairSwapForward true hv hf su
      | true =>
        have hf : Flat u := by simpa [pairShape, Allowed] using hr
        simpa [pairStep] using pairSwapBackward true hu hv hf sv

theorem pairFuel_inverse (always backwards : Bool) (k : ℕ) {w : Word}
    (hc : Cat w) (ha : Avoid (pairShape always backwards) w)
    (hk : w.length ≤ k) :
    pairFuel always (!backwards) k (pairFuel always backwards k w) = w := by
  induction k generalizing always backwards w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simp
  | succ k ih =>
    by_cases hw : w = []
    · subst w
      simp
    obtain ⟨u, v, rfl, hu, hv⟩ := first_return hc hw
    have hn := node_length u v
    have hku : u.length ≤ k := by omega
    have hkv : v.length ≤ k := by omega
    obtain ⟨hau, hav, _⟩ := (avoid_node _ hu hv).mp ha
    have su := pairFuel_spec always backwards k hu hau hku
    have sv := pairFuel_spec always backwards k hv hav hkv
    have hcu := su.1
    have hcv := sv.1
    have iu := ih (always := always) (backwards := backwards) (w := u) hu hau hku
    have iv := ih (always := always) (backwards := backwards) (w := v) hv hav hkv
    have eu := sameLength_empty su.2.2.1
    have ev := sameLength_empty sv.2.2.1
    simp only [pairFuel_node always backwards k u v hv]
    cases always <;> cases backwards
    all_goals
      by_cases hu0 : u = [] <;> by_cases hv0 : v = []
      all_goals
        simp_all [pairStep, pairFuel_node]

def pairMap (always backwards : Bool) (w : Word) : Word :=
  pairFuel always backwards w.length w

theorem pairMap_spec (always backwards : Bool) {w : Word}
    (hc : Cat w) (ha : Avoid (pairShape always backwards) w) :
    PairResult (pairShape always (!backwards)) w (pairMap always backwards w) :=
  pairFuel_spec always backwards w.length hc ha (Nat.le_refl _)

theorem pairMap_inverse (always backwards : Bool) {w : Word}
    (hc : Cat w) (ha : Avoid (pairShape always backwards) w) :
    pairMap always (!backwards) (pairMap always backwards w) = w := by
  have hs := pairMap_spec always backwards hc ha
  change pairFuel always (!backwards) (pairMap always backwards w).length
    (pairFuel always backwards w.length w) = w
  rw [hs.2.2.1]
  exact pairFuel_inverse always backwards w.length hc ha (Nat.le_refl _)

def map101120 : Word → Word := pairMap false false

def map120101 : Word → Word := pairMap false true

def map001012 : Word → Word := pairMap true false

def map012001 : Word → Word := pairMap true true

theorem map101120_spec {w : Word} (hc : Cat w) (ha : Avoid .p101 w) :
    Cat (map101120 w) ∧ Avoid .p120 (map101120 w) ∧
      (map101120 w).length = w.length ∧ desc (map101120 w) = desc w :=
  pairMap_spec false false hc ha

theorem map120101_spec {w : Word} (hc : Cat w) (ha : Avoid .p120 w) :
    Cat (map120101 w) ∧ Avoid .p101 (map120101 w) ∧
      (map120101 w).length = w.length ∧ desc (map120101 w) = desc w :=
  pairMap_spec false true hc ha

theorem map001012_spec {w : Word} (hc : Cat w) (ha : Avoid .p001 w) :
    Cat (map001012 w) ∧ Avoid .p012 (map001012 w) ∧
      (map001012 w).length = w.length ∧ desc (map001012 w) = desc w :=
  pairMap_spec true false hc ha

theorem map012001_spec {w : Word} (hc : Cat w) (ha : Avoid .p012 w) :
    Cat (map012001 w) ∧ Avoid .p001 (map012001 w) ∧
      (map012001 w).length = w.length ∧ desc (map012001 w) = desc w :=
  pairMap_spec true true hc ha

theorem map120101_map101120 {w : Word} (hc : Cat w) (ha : Avoid .p101 w) :
    map120101 (map101120 w) = w :=
  pairMap_inverse false false hc ha

theorem map101120_map120101 {w : Word} (hc : Cat w) (ha : Avoid .p120 w) :
    map101120 (map120101 w) = w :=
  pairMap_inverse false true hc ha

theorem map012001_map001012 {w : Word} (hc : Cat w) (ha : Avoid .p001 w) :
    map012001 (map001012 w) = w :=
  pairMap_inverse true false hc ha

theorem map001012_map012001 {w : Word} (hc : Cat w) (ha : Avoid .p012 w) :
    map001012 (map012001 w) = w :=
  pairMap_inverse true true hc ha

def AvoidFiber (p : Shape) (n d : ℕ) :=
  {w : Word // Cat w ∧ Avoid p w ∧ w.length = n ∧ desc w = d}

def pairFiberMap (always backwards : Bool) (n d : ℕ)
    (w : AvoidFiber (pairShape always backwards) n d) :
    AvoidFiber (pairShape always (!backwards)) n d :=
  let hs := pairMap_spec always backwards w.property.1 w.property.2.1
  ⟨pairMap always backwards w.val, hs.1, hs.2.1,
    hs.2.2.1.trans w.property.2.2.1, hs.2.2.2.trans w.property.2.2.2⟩

theorem pairFiberMap_leftInverse (always : Bool) (n d : ℕ)
    (w : AvoidFiber (pairShape always false) n d) :
    pairFiberMap always true n d (pairFiberMap always false n d w) = w := by
  apply Subtype.ext
  exact pairMap_inverse always false w.property.1 w.property.2.1

theorem pairFiberMap_rightInverse (always : Bool) (n d : ℕ)
    (w : AvoidFiber (pairShape always true) n d) :
    pairFiberMap always false n d (pairFiberMap always true n d w) = w := by
  apply Subtype.ext
  exact pairMap_inverse always true w.property.1 w.property.2.1

def pairFiberEquiv (always : Bool) (n d : ℕ) :
    AvoidFiber (pairShape always false) n d ≃ AvoidFiber (pairShape always true) n d where
  toFun := pairFiberMap always false n d
  invFun := pairFiberMap always true n d
  left_inv := pairFiberMap_leftInverse always n d
  right_inv := pairFiberMap_rightInverse always n d

def equiv101120 (n d : ℕ) : AvoidFiber .p101 n d ≃ AvoidFiber .p120 n d :=
  pairFiberEquiv false n d

def equiv001012 (n d : ℕ) : AvoidFiber .p001 n d ≃ AvoidFiber .p012 n d :=
  pairFiberEquiv true n d

end CatalanReturn
