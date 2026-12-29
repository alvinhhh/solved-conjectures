import Mathlib.Tactic.Tauto
import TrapAttack
import TrapPrizes

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} {w : V → ℝ} {g : V → V → Prop}
    {S A B C : Finset V} {x : V} {p q : Finset V → ℝ}

/-- A nonnegative measure represented by vertex weights. -/
def Raw (p : Finset V → ℝ) : Prop :=
  ∃ α : V → ℝ, (∀ i, 0 ≤ α i) ∧ ∀ S, mass α S = p S

theorem Raw.weight (hw : ∀ i, 0 ≤ w i) : Raw (mass w) := ⟨w, hw, fun _ ↦ rfl⟩

theorem Raw.add (hp : Raw p) (hq : Raw q) : Raw (fun S ↦ p S + q S) := by
  obtain ⟨α, hα, h⟩ := hp
  obtain ⟨β, hβ, k⟩ := hq
  refine ⟨fun i ↦ α i + β i, fun i ↦ add_nonneg (hα i) (hβ i), ?_⟩
  intro S
  dsimp only
  rw [← h, ← k]
  exact sum_add_distrib

theorem Raw.scale (hp : Raw p) {b : ℝ} (hb : 0 ≤ b) : Raw (fun S ↦ b * p S) := by
  obtain ⟨α, hα, h⟩ := hp
  refine ⟨fun i ↦ b * α i, fun i ↦ mul_nonneg hb (hα i), ?_⟩
  intro S
  dsimp only
  rw [← h]
  exact (mul_sum _ _ _).symm

theorem positive_mass (hw : ∀ i, 0 ≤ w i) (A : Finset V) : 0 ≤ mass w A :=
  sum_nonneg fun i _ ↦ hw i

variable [DecidableEq V]

theorem Raw.dot (x : V) : Raw (mark x) := by
  refine ⟨fun i ↦ if i = x then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split <;> norm_num
  · intro S
    simp [mass, mark]

theorem Raw.restrict (hw : ∀ i, 0 ≤ w i) (A : Finset V) :
    Raw (fun S ↦ mass w (S ∩ A)) := by
  refine ⟨fun i ↦ if i ∈ A then w i else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hw i
    · exact le_rfl
  · intro S
    have E : S.filter (· ∈ A) = S ∩ A := by ext; simp
    unfold mass
    rw [← sum_filter, E]

theorem Raw.outside (hw : ∀ i, 0 ≤ w i) (A : Finset V) :
    Raw (fun S ↦ mass w (S \ A)) := by
  refine ⟨fun i ↦ if i ∉ A then w i else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hw i
    · exact le_rfl
  · intro S
    have E : S.filter (· ∉ A) = S \ A := by ext; simp
    unfold mass
    rw [← sum_filter, E]

theorem portion (w : V → ℝ) (S A : Finset V) :
    mass w (S \ A) + mass w (S ∩ A) = mass w S := by
  have E : S \ (S ∩ A) = S \ A := by ext; simp only [mem_sdiff, mem_inter]; tauto
  rw [← E]
  exact split_mass w inter_subset_left

theorem trim (a : Arm g A x) (S : Finset V) : Anchored g S x (A.erase x) := by
  intro i hi j _ e
  have h := mem_erase.mp hi
  have ja := (a.exit i h.2 j e).resolve_right h.1
  by_cases eq : j = x
  · exact Or.inr eq
  · exact Or.inl (mem_erase.mpr ⟨eq, ja⟩)

theorem Arm.single (a : Arm g A x) (h : Joined g S) (missed : x ∉ S)
    (touch : ¬ Disjoint S A) : S ⊆ A := by
  obtain ⟨i, si, ai⟩ := not_disjoint_iff.mp touch
  have ie := mem_erase.mpr (show i ≠ x ∧ i ∈ A from
    ⟨fun eq ↦ missed (eq ▸ si), ai⟩)
  exact (stay h Subset.rfl (trim a S) missed ie si).trans (erase_subset _ _)

/-- Connected excursions through the outside cannot separate a region in an arm. -/
theorem Arm.inside (a : Arm g A x) (sym : ∀ ⦃i j⦄, g i j → g j i)
    (h : Joined g S) : Joined g (S ∩ A) := by
  have q : Anchored g S x (S \ A) := by
    intro i hi j hj e
    by_cases ja : j ∈ A
    · exact Or.inr ((a.exit j ja i (sym e)).resolve_left (mem_sdiff.mp hi).2)
    · exact Or.inl (mem_sdiff.mpr ⟨hj, ja⟩)
  have E : S \ (S \ A) = S ∩ A := by ext; simp only [mem_sdiff, mem_inter]; tauto
  rw [← E]
  exact anchor_remainder sym h q

def Lottery (g : V → V → Prop) (w : V → ℝ) (m : ℝ) : Prop :=
  ∃ (S : Fin 4 → Finset V) (p : Fin 4 → ℝ),
    (∀ i, Joined g (S i)) ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ t, ∑ i, mark t (S i) ≤ 2 ∧
        m ≤ ∑ i, p i * mass w (S i) * (1 - mark t (S i))

variable [Fintype V]

def Defense (g : V → V → Prop) (w : V → ℝ) (U : ℝ) : Prop :=
  ∃ α : V → ℝ, (∀ i, 0 ≤ α i) ∧ mass α univ = 1 ∧
    ∀ S, Joined g S → mass w S * (1 - mass α S) ≤ U

def Certificate (g : V → V → Prop) (w : V → ℝ) : Prop :=
  ∃ m : ℝ, 0 ≤ m ∧ Lottery g w m ∧ Defense g w (134 / 125 * m)

omit [DecidableEq V] in
theorem Raw.yields {U : ℝ} (hp : Raw p) (one : p univ = 1)
    (bound : ∀ S, Joined g S → mass w S * (1-p S) ≤ U) :
    Defense g w U := by
  obtain ⟨α, ha, am⟩ := hp
  exact ⟨α, ha, (am _).trans one, fun S j ↦ by rw [am]; exact bound S j⟩

theorem away (w : V → ℝ) (A : Finset V) :
    mass w (univ \ A) + mass w A = mass w univ := split_mass w (subset_univ A)

omit [Fintype V] in
theorem two (S T : Finset V) (js : Joined g S) (jt : Joined g T)
    (dis : Disjoint S T) {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (one : a + b = 1) (la : m ≤ a * mass w S) (lb : m ≤ b * mass w T) :
    Lottery g w m := by
  refine ⟨![S,T,∅,∅], ![a,b,0,0], ?_, ?_, ?_, ?_⟩
  · intro i
    have emp : Joined g (∅ : Finset V) := by intro _ _ i hi; simp at hi
    fin_cases i
    · exact js
    · exact jt
    · exact emp
    · exact emp
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact le_rfl
    · exact le_rfl
  · rw [Fin.sum_univ_four]
    change a + b + 0 + 0 = 1
    simpa only [add_zero] using one
  · intro t
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have em : mark t ∅ = 0 := miss (notMem_empty t)
    change mark t S + mark t T + mark t ∅ + mark t ∅ ≤ 2 ∧
      m ≤ a * mass w S * (1 - mark t S) + b * mass w T * (1 - mark t T)
      + 0 * mass w ∅ * (1 - mark t ∅) + 0 * mass w ∅ * (1 - mark t ∅)
    rw [em]
    constructor
    · linarith only [(mark_bounds t S).2, (mark_bounds t T).2]
    by_cases st : t ∈ S
    · simpa only [hit st, miss (disjoint_left.mp dis st), sub_self, sub_zero,
        mul_zero, zero_add, zero_mul, mul_one, add_zero] using lb
    by_cases tt : t ∈ T
    · simpa only [miss st, hit tt, sub_self, sub_zero, mul_zero, add_zero, mul_one, zero_mul] using la
    rw [miss st, miss tt]
    simp only [zero_mul, add_zero, sub_zero, mul_one]
    exact le_add_of_le_of_nonneg la (hm.trans lb)

end RootGame
end

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

namespace RootGame

def Count3 (r : ℝ) := r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3

theorem Count3.nonneg {r : ℝ} (h : Count3 r) : 0 ≤ r := by
  rcases h with e | e | e | e <;> rw [e] <;> norm_num

theorem Count3.groups {r : ℝ} (h : Count3 r) : r = 0 ∨ r = 1 ∨ 2 ≤ r := by
  rcases h with e | e | e | e
  · exact Or.inl e
  · exact Or.inr (.inl e)
  · exact Or.inr (.inr e.ge)
  · exact Or.inr (.inr (by linarith only [e]))

noncomputable def gateFee (s r a : ℝ) :=
  (11 / 40)*s + (17 / 375)*r + (13 / 1000)*a

theorem inside_cap {s r a : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h : s ≤ 97 / 100 ∨ (s ≤ 503 / 500 ∧ 1 ≤ a)) :
    s * (1 - gateFee s r a) ≤ 268 / 375 := by
  unfold gateFee
  rcases h with c | ⟨c, hit⟩
  · refine (capped (11/40) 1 (97/100) hs c (by norm_num)
      (by linarith only [hr,ha]) (by norm_num)).trans ?_
    norm_num
  · refine (capped (11/40) (1-13/1000) (503/500) hs c (by norm_num)
      (by linarith only [hr,hit]) (by norm_num)).trans ?_
    norm_num

theorem outside_cap {s r a : ℝ} (hs : 0 ≤ s) (hr : Count3 r) (ha : Count3 a)
    (lim : s + (247/250)*(3-r) + (649/1000)*(r-a) ≤ 3)
    (total : s + (247/250)*(3-r) ≤ 3) :
    s * (1 - gateFee s r a) ≤ 268 / 375 := by
  have ah := ha.nonneg
  have rh := hr.nonneg
  have trivial : s * (1 - gateFee s r a) ≤ s := by
    have m : 0 ≤ gateFee s r a := by unfold gateFee; linarith only [hs,rh,ah]
    linarith only [mul_nonneg hs m]
  rcases hr with er | er | er | er
  · exact trivial.trans (by linarith only [total,er])
  · unfold gateFee
    refine (capped (11/40) (1-17/375) (128/125) hs (by linarith only [total,er])
      (by norm_num) (by linarith only [ah,er]) (by norm_num)).trans ?_
    norm_num
  · rcases ha.groups with ea | ea | ea
    · exact trivial.trans (by linarith only [lim,er,ea])
    · unfold gateFee
      refine (capped (11/40) (1-34/375-13/1000) (1363/1000) hs
        (by linarith only [lim,er,ea]) (by norm_num)
        (by linarith only [er,ea]) (by norm_num)).trans ?_
      norm_num
    · unfold gateFee
      exact peak (11/40) (1-34/375-26/1000) _ hs (by norm_num)
        (by linarith only [er,ea]) (by norm_num)
  · unfold gateFee
    exact peak (11/40) (1-51/375) _ hs (by norm_num)
      (by linarith only [er,ah]) (by norm_num)

end RootGame
