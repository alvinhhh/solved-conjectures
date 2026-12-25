import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Basic

/-!
# Probe model for threshold-stable roommates

Agents are `Fin (2 * n)`.  Row `a` of an instance is a bijection of the agent set fixing the
convention that `a` itself receives value `0`; every other agent then receives a genuine rank
in `1, …, 2 * n - 1`, exactly as in the usual definition of a roommates instance.

A deterministic algorithm is a decision tree whose internal nodes ask either for the rank of a
name in a row or for the name at a position of a row; both answers cost one probe.
-/

namespace RoomProbe

/-- The agents of an instance on `2 * n` agents. -/
abbrev Agent (n : Nat) : Type := Fin (2 * n)

/-- A roommates instance: `rank a b` is the position of `b` in the list of `a`, and `a` itself
is the unique agent receiving value `0`. -/
structure Instance (n : Nat) where
  rank : Agent n → Agent n ≃ Agent n
  self : ∀ a, (rank a a).val = 0

/-- A perfect matching, given by its fixed point free partner involution. -/
structure Matching (n : Nat) where
  partner : Agent n → Agent n
  invol : ∀ a, partner (partner a) = a
  irrefl : ∀ a, partner a ≠ a

/-- The unmatched pair `u v` blocks with strength `t`: both ends improve by at least `t`. -/
def Blocks {n : Nat} (I : Instance n) (M : Matching n) (t : Nat) (u v : Agent n) : Prop :=
  u ≠ v ∧ M.partner u ≠ v ∧
    (I.rank u v).val + t ≤ (I.rank u (M.partner u)).val ∧
    (I.rank v u).val + t ≤ (I.rank v (M.partner v)).val

/-- The matching has no blocking pair of strength `t`. -/
def Stable {n : Nat} (I : Instance n) (M : Matching n) (t : Nat) : Prop :=
  ∀ u v, ¬ Blocks I M t u v

/-- `b` is one of the next `n - 1` agents clockwise from `a` on the cycle of length `2 * n`. -/
def Forward {n : Nat} (a b : Agent n) : Prop :=
  ∃ j, 1 ≤ j ∧ j + 1 ≤ n ∧ (b.val = a.val + j ∨ b.val + 2 * n = a.val + j)

/-- Revealed entries: `K a b = some r` records that `b` has value `r` in row `a`. -/
abbrev Knowledge (n : Nat) : Type := Agent n → Agent n → Option (Agent n)

/-- The instance agrees with every revealed entry. -/
def Consistent {n : Nat} (I : Instance n) (K : Knowledge n) : Prop :=
  ∀ a b r, K a b = some r → I.rank a b = r

/-- The other agents whose entry in row `a` is revealed. -/
def revealed {n : Nat} (K : Knowledge n) (a : Agent n) : Finset (Agent n) :=
  Finset.univ.filter (fun b => b ≠ a ∧ (K a b).isSome = true)

/-- The invariant of a row within the cap `h`: at most `h` other names are revealed and each
of them is either placed at rank at least `n + h` or is a forward name. -/
def Light {n : Nat} (K : Knowledge n) (h : Nat) (a : Agent n) : Prop :=
  (revealed K a).card ≤ h ∧ ∀ b r, b ≠ a → K a b = some r → n + h ≤ r.val ∨ Forward a b

/-- Deterministic adaptive algorithms.  `rankOf a b` asks for the value of `b` in row `a`,
`nameAt a p` asks for the agent with value `p` in row `a`, and `out` stops with an output. -/
inductive Algo (n : Nat) : Type where
  | out : (Agent n → Agent n) → Algo n
  | rankOf : Agent n → Agent n → (Agent n → Algo n) → Algo n
  | nameAt : Agent n → Agent n → (Agent n → Algo n) → Algo n

/-- The output of the algorithm on an instance together with its number of probes. -/
def Algo.run {n : Nat} (I : Instance n) : Algo n → (Agent n → Agent n) × Nat
  | .out f => (f, 0)
  | .rankOf a b k => ((Algo.run I (k (I.rank a b))).1, (Algo.run I (k (I.rank a b))).2 + 1)
  | .nameAt a p k =>
      ((Algo.run I (k ((I.rank a).symm p))).1, (Algo.run I (k ((I.rank a).symm p))).2 + 1)

/-- The entry of row `x` at name `y` is touched by some probe of the run on `I`. -/
def Algo.Probed {n : Nat} (I : Instance n) : Algo n → Agent n → Agent n → Prop
  | .out _, _, _ => False
  | .rankOf a b k, x, y => (x = a ∧ y = b) ∨ Algo.Probed I (k (I.rank a b)) x y
  | .nameAt a p k, x, y =>
      (x = a ∧ y = (I.rank a).symm p) ∨ Algo.Probed I (k ((I.rank a).symm p)) x y

open Classical in
/-- Everything the run on `I` has learned. -/
noncomputable def Algo.knowledge {n : Nat} (I : Instance n) (T : Algo n) : Knowledge n :=
  fun a b => if Algo.Probed I T a b then some (I.rank a b) else none

open Classical in
theorem Algo.knowledge_apply {n : Nat} (I : Instance n) (T : Algo n) (a b : Agent n) :
    Algo.knowledge I T a b = if Algo.Probed I T a b then some (I.rank a b) else none :=
  rfl

theorem Algo.run_rankOf {n : Nat} (I : Instance n) (a b : Agent n) (k : Agent n → Algo n) :
    Algo.run I (.rankOf a b k) =
      ((Algo.run I (k (I.rank a b))).1, (Algo.run I (k (I.rank a b))).2 + 1) :=
  rfl

theorem Algo.run_nameAt {n : Nat} (I : Instance n) (a p : Agent n) (k : Agent n → Algo n) :
    Algo.run I (.nameAt a p k) =
      ((Algo.run I (k ((I.rank a).symm p))).1,
        (Algo.run I (k ((I.rank a).symm p))).2 + 1) :=
  rfl

theorem Algo.probed_rankOf {n : Nat} (I : Instance n) (a b : Agent n) (k : Agent n → Algo n)
    (x y : Agent n) :
    Algo.Probed I (.rankOf a b k) x y ↔
      (x = a ∧ y = b) ∨ Algo.Probed I (k (I.rank a b)) x y :=
  Iff.rfl

theorem Algo.probed_nameAt {n : Nat} (I : Instance n) (a p : Agent n) (k : Agent n → Algo n)
    (x y : Agent n) :
    Algo.Probed I (.nameAt a p k) x y ↔
      (x = a ∧ y = (I.rank a).symm p) ∨ Algo.Probed I (k ((I.rank a).symm p)) x y :=
  Iff.rfl

theorem mem_revealed {n : Nat} {K : Knowledge n} {a b : Agent n} :
    b ∈ revealed K a ↔ b ≠ a ∧ ∃ r, K a b = some r := by
  unfold revealed
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, Option.isSome_iff_exists.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Finset.mem_univ b, h1, Option.isSome_iff_exists.mpr h2⟩

/-- Genuine ranks: another agent never receives value `0`. -/
theorem Instance.rank_pos {n : Nat} (I : Instance n) (a b : Agent n) (hab : b ≠ a) :
    1 ≤ (I.rank a b).val := by
  have h0 : (I.rank a b).val ≠ 0 := by
    intro hb
    apply hab
    apply (I.rank a).injective
    apply Fin.ext
    rw [hb, I.self a]
  omega

/-- Genuine ranks: every rank `1 ≤ r < 2 * n` is taken in row `a` by another agent. -/
theorem Instance.rank_surj {n : Nat} (I : Instance n) (a r : Agent n) (hr : 1 ≤ r.val) :
    ∃ b, b ≠ a ∧ I.rank a b = r := by
  refine ⟨(I.rank a).symm r, ?_, (I.rank a).apply_symm_apply r⟩
  intro hb
  have h1 : I.rank a ((I.rank a).symm r) = r := (I.rank a).apply_symm_apply r
  rw [hb] at h1
  have h2 := I.self a
  rw [h1] at h2
  omega

/-- No two agents are forward from each other. -/
theorem forward_asymm {n : Nat} (a b : Agent n) (hab : Forward a b) : ¬ Forward b a := by
  rintro ⟨i, hi1, hi2, hi⟩
  obtain ⟨j, hj1, hj2, hj⟩ := hab
  have ha := a.isLt
  have hb := b.isLt
  omega

end RoomProbe

#print axioms RoomProbe.Agent
#print axioms RoomProbe.Instance
#print axioms RoomProbe.Matching
#print axioms RoomProbe.Blocks
#print axioms RoomProbe.Stable
#print axioms RoomProbe.Forward
#print axioms RoomProbe.Knowledge
#print axioms RoomProbe.Consistent
#print axioms RoomProbe.revealed
#print axioms RoomProbe.Light
#print axioms RoomProbe.Algo
#print axioms RoomProbe.Algo.run
#print axioms RoomProbe.Algo.Probed
#print axioms RoomProbe.Algo.knowledge
#print axioms RoomProbe.Algo.knowledge_apply
#print axioms RoomProbe.Algo.run_rankOf
#print axioms RoomProbe.Algo.run_nameAt
#print axioms RoomProbe.Algo.probed_rankOf
#print axioms RoomProbe.Algo.probed_nameAt
#print axioms RoomProbe.mem_revealed
#print axioms RoomProbe.Instance.rank_pos
#print axioms RoomProbe.Instance.rank_surj
#print axioms RoomProbe.forward_asymm
