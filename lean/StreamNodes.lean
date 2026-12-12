import StreamPoly
import StreamWindow
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! The two ends of each window give a small absolute value at some
real node. Different competitors can use different nodes. -/
noncomputable section
namespace BinomialRows.Stream
open Polynomial
variable {α : Type*} {z : α} {d n P a ℓ Z : ℕ}

def Agrees (n a ℓ : ℕ) (c e : Grid z d P) (s : ℤ) (t : Other z → ℤ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < a + width d ℓ →
    ∃ i' : ℕ, i' ≤ n ∧ (i' : ℤ) = i+s ∧
      ∀ j, (rankAt n (e j) i' : ℤ) = rankAt n (c j) i + t j

theorem middle_node {u v x y ε : ℝ} {Q : ℝ[X]} (he : 0 ≤ ε)
    (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v)
    (hl : Q.eval x ≤ ε) (hh : -ε ≤ Q.eval y) :
    ∃ w ∈ Set.Icc u v, |Q.eval w| ≤ ε := by
  by_cases h : -ε ≤ Q.eval x
  · exact ⟨x,hx,abs_le.mpr ⟨h,hl⟩⟩
  by_cases g : Q.eval y ≤ ε
  · exact ⟨y,hy,abs_le.mpr ⟨hh,g⟩⟩
  obtain ⟨w,hw,hw'⟩ := isPreconnected_Icc.intermediate_value hx hy
    Q.continuous.continuousOn (show (0:ℝ) ∈ Set.Icc (Q.eval x) (Q.eval y) from
      ⟨by linarith,by linarith⟩)
  change Q.eval w = 0 at hw'
  exact ⟨w,hw,by rw [hw',abs_zero]; exact he⟩

variable [NeZero P] {c e : Grid z d P} {s : ℤ} {t : Other z → ℤ}

theorem edge_error (hℓ : 0 < ℓ) (col : Column d P) (i : ℕ) (top : Bool)
    (hx : (raw n col i : ZMod P) ∈ zone P ℓ Z top) :
    (if top then 1 - errorAt n col i else errorAt n col i) ≤ (Z:ℝ) / ℓ := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have hl : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have h := (mem_zone _ _).mp hx
  rw [edge,ZMod.val_natCast] at h
  rw [error_eq]
  cases top
  · simp only [Bool.false_eq_true,ite_false] at *
    field_simp
    exact_mod_cast h
  · simp only [ite_true] at *
    have he : ((P - raw n col i % P : ℕ) : ℝ) =
        (P:ℝ) - (raw n col i % P : ℕ) := Nat.cast_sub (Nat.mod_lt _ (NeZero.pos P)).le
    have hh := (show ((P - raw n col i % P : ℕ) : ℝ) * ℓ ≤ (P:ℝ) * Z by exact_mod_cast h)
    rw [he] at hh
    field_simp
    linarith

theorem Agrees.node (ha : Agrees n a ℓ c e s t) (hℓ : 0 < ℓ) (hgood : Passes n a ℓ Z c)
    (j : Other z) (i : Fin (d+1)) :
    ∃ x ∈ Set.Icc (win a ℓ i.val : ℝ) ((win a ℓ i.val : ℝ) + ℓ),
      |(comparison n (c j) (e j) s (t j)).eval x| ≤ (Z:ℝ)/ℓ := by
  let b := win a ℓ i.val
  let Q := comparison n (c j) (e j) s (t j)
  have hi (k : Fin ℓ) : ((b+k.val : ℕ) : ℝ) ∈ Set.Icc (b:ℝ) ((b:ℝ)+ℓ) := by
    exact ⟨by exact_mod_cast Nat.le_add_right b k.val,
      by exact_mod_cast Nat.add_le_add_left k.isLt.le b⟩
  have hs (k : Fin ℓ) : ∃ v, Q.eval ((b+k.val : ℕ):ℝ) =
      errorAt n (c j) (b+k.val) - errorAt n (e j) v := by
    have he : b+ℓ ≤ a + width d ℓ := win_end _ _ _
    obtain ⟨v,_,hv,ht⟩ := ha (b+k.val) (by unfold b win; omega) (by omega)
    exact ⟨v,comparison_at _ _ _ hv (ht j)⟩
  obtain ⟨x,hx⟩ := hgood j i false
  obtain ⟨y,hy⟩ := hgood j i true
  apply middle_node (Q:=Q) (by positivity) (hi x) (hi y)
  · have hx' : errorAt n (c j) (b+x.val) ≤ (Z:ℝ)/ℓ :=
      edge_error (n:=n) hℓ (c j) _ false hx
    obtain ⟨v,hv⟩ := hs x
    rw [hv]
    exact (sub_le_self _ (error_bounds n (e j) v).1).trans hx'
  · have hy' : 1-errorAt n (c j) (b+y.val) ≤ (Z:ℝ)/ℓ :=
      edge_error (n:=n) hℓ (c j) _ true hy
    obtain ⟨v,hv⟩ := hs y
    rw [hv]
    linarith [(error_bounds n (e j) v).2]

end BinomialRows.Stream

#print axioms BinomialRows.Stream.Agrees
#print axioms BinomialRows.Stream.middle_node
#print axioms BinomialRows.Stream.edge_error
#print axioms BinomialRows.Stream.Agrees.node
