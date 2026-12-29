import TrapGame
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} {g : V → V → Prop} {w : V → ℝ} {S : Finset V}
    {m u : ℝ}

/-- Connectivity phrased in terms of finite walks with both ends of each edge in S. -/
def Walks (g : V → V → Prop) (S : Finset V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ g a b) i j

theorem walks_iff_joined : Walks g S ↔ Joined g S := by
  constructor
  · intro h p step i hi pi j hj
    have reach := h i hi j hj
    clear hj
    induction reach with
    | refl => exact pi
    | tail _ e ih => exact step _ e.1 _ e.2.1 e.2.2 ih
  · intro h i hi j hj
    exact h (Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ g a b) i)
      (fun _ ha _ hb e r ↦ r.tail ⟨ha,hb,e⟩) i hi .refl j hj

variable [DecidableEq V]

/-- The four slots can be padded by unused entries. Only nonempty connected
regions carry positive probability. The load bound includes every slot. -/
def SmallPlay (g : V → V → Prop) (w : V → ℝ) (m : ℝ) : Prop :=
  ∃ (A : Fin 4 → Finset V) (p : Fin 4 → ℝ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, 0 < p i → (A i).Nonempty ∧ Walks g (A i)) ∧
    ∀ t, ∑ i, mark t (A i) ≤ 2 ∧
      m ≤ ∑ i, p i * mass w (A i) * (1 - mark t (A i))

variable [Fintype V] [Nonempty V]

theorem zero_play (all : Joined g univ) :
    SmallPlay g w 0 := by
  refine ⟨![univ,∅,∅,∅], ![1,0,0,0], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [Fin.sum_univ_four]
    norm_num
  · intro i
    fin_cases i
    · exact fun _ ↦ ⟨univ_nonempty,walks_iff_joined.mpr all⟩
    · norm_num
    · norm_num
    · norm_num
  · intro t
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [mark]

omit [Fintype V] in
theorem Lottery.nonempty_support (a : Lottery g w m) (hm : 0 < m) :
    SmallPlay g w m := by
  obtain ⟨A,p,j,hp,one,load⟩ := a
  let q : Fin 4 → ℝ := fun i ↦ if (A i).Nonempty then p i else 0
  let Z := ∑ i, q i
  have hq (i) : 0 ≤ q i := by unfold q; split <;> first | exact hp i | exact le_rfl
  have peq (i) : q i * mass w (A i) = p i * mass w (A i) := by
    by_cases h : (A i).Nonempty
    · simp only [q,ite_eq_left h]
    · simp [not_nonempty_iff_eq_empty.mp h, mass]
  have z1 : Z ≤ 1 := by
    refine le_trans ?_ one.le
    exact sum_le_sum fun i _ ↦ by
      unfold q
      split
      · exact le_rfl
      · exact hp i
  have zp : 0 < Z := by
    by_contra! zz
    have zero : Z = 0 := le_antisymm zz (sum_nonneg fun i _ ↦ hq i)
    have eq (i) : q i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ ↦ hq j)).mp zero i (mem_univ i)
    obtain ⟨t⟩ := ‹Nonempty V›
    have h := (load t).2
    simp only [← peq,eq,zero_mul,sum_const_zero] at h
    exact hm.not_ge h
  refine ⟨A, fun i ↦ q i / Z, fun i ↦ div_nonneg (hq i) zp.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self zp.ne'
  · intro i hi
    refine ⟨?_,walks_iff_joined.mpr (j i)⟩
    by_contra empty
    simp only [q,ite_eq_right empty,zero_div,lt_self_iff_false] at hi
  intro t
  refine ⟨(load t).1, ?_⟩
  have key (i) : q i / Z * mass w (A i) * (1 - mark t (A i)) =
      p i * mass w (A i) * (1 - mark t (A i)) / Z := by
    rw [← peq]
    ring
  simp_rw [key]
  rw [← Finset.sum_div, le_div_iff₀ zp]
  exact (mul_le_of_le_one_right hm.le z1).trans (load t).2

omit [Nonempty V] in
theorem total_mark (α : V → ℝ) (A : Finset V) :
    (∑ t, α t * mark t A) = mass α A := by
  simp only [mark, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have eq : univ.filter (· ∈ A) = A := by ext; simp
  rw [eq]
  rfl

omit [Nonempty V] in
theorem average_one {α : V → ℝ} (one : mass α univ = 1) (c : ℝ) (A : Finset V) :
    (∑ t, α t * (c * (1 - mark t A))) = c * (1 - mass α A) := by
  calc
    _ = c * ((∑ t, α t) - ∑ t, α t * mark t A) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun t _ ↦ by ring
    _ = _ := by rw [total_mark, show ∑ t, α t = 1 from one]

/-- The competing distribution can use an arbitrary finite family of attacks. -/
def Rival (g : V → V → Prop) (w : V → ℝ) (b : ℝ) : Prop :=
  ∃ (n : ℕ) (S : Fin n → Finset V) (p : Fin n → ℝ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, 0 < p i → (S i).Nonempty ∧ Walks g (S i)) ∧
    ∀ t, b ≤ ∑ i, p i * mass w (S i) * (1 - mark t (S i))

omit [Fintype V] [Nonempty V] in
theorem SmallPlay.rival (h : SmallPlay g w m) : Rival g w m := by
  obtain ⟨S,p,hp,one,leg,win⟩ := h
  exact ⟨4,S,p,hp,one,leg,fun t ↦ (win t).2⟩

omit [Nonempty V] in
theorem Defense.bounds (d : Defense g w u) (a : Rival g w m) : m ≤ u := by
  obtain ⟨α,ha,one,cap⟩ := d
  obtain ⟨n,S,p,hp,prob,leg,win⟩ := a
  calc
    m = ∑ t, α t * m := by
      rw [← sum_mul, show ∑ t, α t = 1 from one, one_mul]
    _ ≤ ∑ t, α t * ∑ i, p i * mass w (S i) * (1 - mark t (S i)) :=
      sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (win t) (ha t)
    _ = ∑ i, p i * (mass w (S i) * (1 - mass α (S i))) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [average_one one, mul_assoc]
    _ ≤ ∑ i, p i * u := by
      refine sum_le_sum fun i _ ↦ ?_
      rcases (hp i).eq_or_lt with z | pos
      · rw [← z, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (cap _ (walks_iff_joined.mp (leg i pos).2)) (hp i)
    _ = u := by rw [← sum_mul, prob, one_mul]

end RootGame
end
