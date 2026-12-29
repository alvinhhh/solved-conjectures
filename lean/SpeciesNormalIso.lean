import SpeciesAnchor
import SpeciesCount
import SpeciesNatural
import Mathlib.Logic.Equiv.Fintype

/-!
# Uniqueness of representatives at a normal form

A partition whose row classes are singletons can be extended to a wire.
The idempotent case admits every diagonal colouring. These statements also
apply to the stabilizers of reduced partial Brauer partitions.
-/

namespace NormalDiagram

open DiagramInner InnerCuts Equiv

variable {X : Type} {P Q G H : Partition X}

theorem sep_extend [Finite X] (s : Separate G) :
    ∃ e : Perm X, ∀ u, Fits G u (recolor e u) := by
  let T := {z : X × X // (rows G).r (z.1,false) (z.2,true)}
  have hi : Function.Injective (fun z : T => z.val.1) := by
    rintro ⟨⟨i,j⟩,a⟩ ⟨⟨k,l⟩,b⟩ (rfl : i = k)
    have e : j = l := s _ _ _ ((rows G).iseqv.trans ((rows G).iseqv.symm a) b)
    subst l
    rfl
  have hj : Function.Injective (fun z : T => z.val.2) := by
    rintro ⟨⟨i,j⟩,a⟩ ⟨⟨k,l⟩,b⟩ (rfl : j = l)
    have e : i = k := s _ _ _ ((rows G).iseqv.trans a ((rows G).iseqv.symm b))
    subst k
    rfl
  obtain ⟨e,he⟩ := Perm.exists_extending_pair _ _ hi hj
  have step (u : Palette X) (i j : X) (h : (rows G).r (i,false) (j,true)) :
      u i ↔ recolor e u j := by
    have a : e i = j := he ⟨(i,j),h⟩
    rw [← a]
    exact wire_forward e u i
  refine ⟨e,fun u => fits_of_bits ?_⟩
  intro i j c d k
  cases c <;> cases d
  · rw [s i j false k]
  · exact step _ _ _ k
  · exact (step _ _ _ ((rows G).iseqv.symm k)).symm
  · rw [s i j true k]

private theorem fit_power (e : Perm X) (h : ∀ u, Fits G u (recolor e u)) (k : ℕ) (u : Palette X) :
    Fits (G^k) u (recolor (e^k) u) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ,pow_succ' e]
    exact ⟨_,ih,h _⟩

theorem sep_diagonal [Finite X] (s : Separate G) (i : G*G = G) (u : Palette X) :
    Fits G u u := by
  obtain ⟨e,h⟩ := sep_extend s
  obtain ⟨k,hk,he⟩ := RegInner.hasIdempotentPowers_of_finite (Perm X) e
  have o : e^k = 1 := mul_left_cancel (show e^k * e^k = e^k * 1 by rw [mul_one]; exact he)
  have g : G^k = G := by
    clear he o
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    clear hk
    induction m with
    | zero => exact pow_one G
    | succ m ih => rw [pow_succ G (m+1),ih,i]
  have r := fit_power e h k u
  rw [g,o] at r
  exact r

private theorem rev_fit (l : ∀ u, Fits (G*H) u u) (r : ∀ u, Fits (H*G) u u)
    (x y : Palette X) (h : Fits G x y) : Fits (H*G*H) y x := by
  obtain ⟨w,f,g⟩ := fits_mul.mp (l x)
  obtain ⟨z,p,q⟩ := fits_mul.mp (r y)
  exact ⟨w,⟨z,p,rectangle q h f⟩,g⟩

theorem sep_matches [Finite X] (l : Separate (G*H)) (r : Separate (H*G))
    (il : G*H*(G*H) = G*H) (ir : H*G*(H*G) = H*G)
    (p : unitAt (G*H) P) (a : H*P*G = Q) :
    ∃ e : Perm X, ∀ i j c d, (rows Q).r (e i,c) (e j,d) ↔ (rows P).r (i,c) (j,d) := by
  have sg : Separate G := by
    intro i j c h
    cases c
    · apply l i j false
      apply eq_bits.mpr
      rintro u v ⟨w,k,_⟩
      exact eq_bits.mp h u w k
    · apply r i j true
      apply eq_bits.mpr
      rintro u v ⟨w,_,k⟩
      exact eq_bits.mp h w v k
  obtain ⟨e,he⟩ := sep_extend sg
  have b (x : Palette X) := rev_fit (sep_diagonal l il) (sep_diagonal r ir) x _ (he x)
  have fwd : H*G*H*P*G = Q := by
    rw [mul_assoc H G H,mul_assoc H (G*H) P,p.1,a]
  have bwd : G*Q*(H*G*H) = P := by
    have t : G*Q*H = P := by rw [← a]; exact (backwards _ _ _ p).2
    rw [mul_assoc H G H,← mul_assoc (G*Q),t,p.2]
  refine ⟨e,(matches_iff e).mp ?_⟩
  intro x y
  constructor
  · intro h
    rw [← fwd]
    exact ⟨y,⟨x,b x,h⟩,he y⟩
  · intro h
    rw [← bwd]
    exact ⟨_,⟨_,he x,h⟩,b y⟩

theorem relabel_natural (e : Perm X)
    (h : ∀ i j c d, (rows Q).r (e i,c) (e j,d) ↔ (rows P).r (i,c) (j,d)) :
    Natural P Q := by
  refine natural_iff.mpr ⟨wire e,wire e.symm,?_,(wire_mul e).mpr ((matches_iff e).mpr h)⟩
  simp [wire_id,unitAt]

theorem normal_iso [Finite X] (p : Normal (rows P)) (q : Normal (rows Q)) :
    Natural P Q ↔
      ∃ e : Perm X, ∀ i j c d, (rows Q).r (e i,c) (e j,d) ↔ (rows P).r (i,c) (j,d) := by
  constructor
  · intro h
    obtain ⟨g,k,s,a,l,r⟩ := normalize_pair h
    have t := (backwards _ _ _ s).1
    rw [a] at t
    exact sep_matches (separate_of_normal p s.1 s.2 l) (separate_of_normal q t.1 t.2 r) l r s a
  · rintro ⟨e,h⟩
    exact relabel_natural e h

end NormalDiagram
