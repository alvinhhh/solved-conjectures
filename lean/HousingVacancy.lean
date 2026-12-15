import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Simpson stability in one house. A unit may use a label only if exactly
one applicant there carries it. Every offered label matters for deviations. -/

noncomputable section
namespace HousingVacancy
open Finset

def gap (x T Q : ℤ) : ℤ := (2*x+1)*T^2 - (2*T+1)*Q

theorem vacancy_test (x T Q : ℤ) :
    Q*(T+1)^2 < (Q+2*x+1)*T^2 ↔ 0 < gap x T Q := by
  unfold gap
  constructor <;> intro h <;> linarith

theorem occupied_test (i j Q : ℤ) :
    Q < Q - i^2 - j^2 + (i-1)^2 + (j+1)^2 ↔ i ≤ j := by
  have e : Q - i^2 - j^2 + (i-1)^2 + (j+1)^2 = Q + 2*(j-i+1) := by ring
  rw [e]
  omega

theorem remove_safe {x d T Q : ℤ} (hd : x < d) (ht : 1 ≤ T) (hq : 0 ≤ Q)
    (h : 0 < gap x T Q) : 0 < gap x (T-1) (Q-2*d+1) := by
  have e : gap x (T-1) (Q-2*d+1) = gap x T Q + 2*Q + 2*(2*T-1)*(d-x-1) := by
    unfold gap
    ring
  rw [e]
  have ha : 0 ≤ 2*(2*T-1) := by omega
  have hb : 0 ≤ d-x-1 := by omega
  linarith [mul_nonneg ha hb]

theorem gap_up {x y T Q : ℤ} (h : 0 < gap x T Q) (hxy : x ≤ y) : 0 < gap y T Q := by
  unfold gap at *
  linarith [mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg T)]

variable {U L : Type*} [Fintype U] [Fintype L] [DecidableEq L]

def hits (a : U → Option L) (l : L) : ℤ := ∑ u, if a u = some l then 1 else 0
def vac (a : U → Option L) : ℤ := ∑ u, if a u = none then 1 else 0
def load (c : L → ℤ) (a : U → Option L) (l : L) : ℤ := c l + hits a l
def total (d : L → ℤ) := ∑ l, d l
def squares (d : L → ℤ) := ∑ l, (d l)^2
def price (x : ℤ) (d : L → ℤ) : Option L → ℤ
  | none => x
  | some i => d i
def cost (x : ℤ) (c : L → ℤ) (a : U → Option L) := squares (load c a) + 2*x*vac a

theorem payments (x : ℤ) (d : L → ℤ) (a : U → Option L) :
    (∑ u, price x d (a u)) = (∑ l, d l * hits a l) + x*vac a := by
  simp only [hits, vac, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset L)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro u _
  cases h : a u <;> simp [price]

theorem cost_difference (x : ℤ) (c : L → ℤ) (a b : U → Option L) :
    cost x c b - cost x c a =
      (∑ l, (load c b l - load c a l)^2) +
      2 * ∑ u, (price x (load c a) (b u) - price x (load c a) (a u)) := by
  rw [Finset.sum_sub_distrib, payments, payments]
  have h : squares (load c b) - squares (load c a) =
      (∑ l, (load c b l - load c a l)^2) +
        2*((∑ l, load c a l * hits b l) - ∑ l, load c a l * hits a l) := by
    unfold squares
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro l _
    unfold load
    ring
  unfold cost
  linarith

theorem rigidity {x : ℤ} {c : L → ℤ} {a b : U → Option L}
    (hmin : ∀ u, price x (load c a) (a u) ≤ price x (load c a) (b u))
    (hcost : cost x c b ≤ cost x c a) :
    load c b = load c a ∧ ∀ u, price x (load c a) (b u) = price x (load c a) (a u) := by
  let f := fun l => (load c b l - load c a l)^2
  let g := fun u => price x (load c a) (b u) - price x (load c a) (a u)
  have hf : ∀ l ∈ univ, 0 ≤ f l := fun l _ => sq_nonneg _
  have hg : ∀ u ∈ univ, 0 ≤ g u := fun u _ => sub_nonneg.mpr (hmin u)
  have e : (∑ l, f l) + 2 * ∑ u, g u ≤ 0 := by
    rw [← cost_difference x c a b]
    exact sub_nonpos.mpr hcost
  have h1 := Finset.sum_nonneg hf
  have h2 := Finset.sum_nonneg hg
  have fe := (Finset.sum_eq_zero_iff_of_nonneg hf).mp (by linarith)
  have ge := (Finset.sum_eq_zero_iff_of_nonneg hg).mp (by linarith)
  constructor
  · funext l
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (fe l (mem_univ l)))
  · intro u
    exact sub_eq_zero.mp (ge u (mem_univ u))

def Valid (eligible offer : U → L → Prop) (a : U → Option L) : Prop :=
  ∀ u i, a u = some i → eligible u i ∧ offer u i

def Stable (c : L → ℤ) (eligible offer : U → L → Prop) (a : U → Option L) : Prop :=
  Valid eligible offer a ∧ ∀ u j, offer u j →
    match a u with
    | some i => load c a i ≤ load c a j
    | none => 0 < gap (load c a j) (total (load c a)) (squares (load c a))

def Safe (x : ℤ) (d : L → ℤ) : Prop :=
  0 < gap x (total d) (squares d) ∨ ∀ l, d l < x

/-- An intermediate assignment during capping. -/
def Stage (x : ℤ) (c : L → ℤ) (eligible offer : U → L → Prop) (a : U → Option L) : Prop :=
  Valid eligible offer a ∧ Safe x (load c a) ∧
  ∀ u j, offer u j → min x (price x (load c a) (a u)) ≤ load c a j

def Best (x : ℤ) (c : L → ℤ) (eligible offer : U → L → Prop) (a : U → Option L) : Prop :=
  Valid eligible offer a ∧ ∀ b, Valid eligible offer b → cost x c a ≤ cost x c b

variable {x : ℤ} {c : L → ℤ} {a b : U → Option L} {eligible offer : U → L → Prop}

theorem transfer (ha : Stage x c eligible offer a)
    (cap : ∀ u, price x (load c a) (a u) ≤ x) (hb : Best x c eligible offer b) :
    Stable c eligible offer b := by
  have cheap : ∀ u j, offer u j → price x (load c a) (a u) ≤ load c a j := by
    intro u j ho
    simpa only [min_eq_right (cap u)] using ha.2.2 u j ho
  have against : ∀ u, price x (load c a) (a u) ≤ price x (load c a) (b u) := by
    intro u
    cases hu : b u with
    | none => exact cap u
    | some j => exact cheap u j (hb.1 u j hu).2
  obtain ⟨eq,pay⟩ := rigidity against (hb.2 a ha.1)
  refine ⟨hb.1, ?_⟩
  intro u j ho
  rw [eq]
  have hh := (pay u).le.trans (cheap u j ho)
  cases hu : b u with
  | some i => rw [hu] at hh; exact hh
  | none =>
    rw [hu] at hh
    change x ≤ load c a j at hh
    rcases ha.2.1 with hg | hlt
    · exact gap_up hg hh
    · exact (not_lt.mpr hh (hlt j)).elim

omit [Fintype L] in
theorem nonneg_load (hc : ∀ i, 0 ≤ c i) (a : U → Option L) (l : L) : 0 ≤ load c a l := by
  refine add_nonneg (hc l) (Finset.sum_nonneg ?_)
  intro u _
  split <;> omega

theorem lower_stage [DecidableEq U] (hc : ∀ l, 0 ≤ c l)
    (ha : Stage x c eligible offer a) (u : U)
    (high : x < price x (load c a) (a u)) :
    ∃ b, Stage x c eligible offer b ∧ total (load c b) < total (load c a) := by
  cases hu : a u with
  | none => rw [hu] at high; exact (lt_irrefl x high).elim
  | some i =>
    rw [hu] at high
    change x < load c a i at high
    let b := Function.update a u none
    have hu' : b u = none := by simp [b]
    have unchanged (v : U) (h : v ≠ u) : b v = a v := by simp [b,h]
    have loads (l : L) : load c b l = load c a l - if i = l then 1 else 0 := by
      have he : hits a l - hits b l = if i = l then 1 else 0 := by
        unfold hits
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
        · simp [hu,hu']
        · intro v _ h
          rw [unchanged v h, sub_self]
        · simp
      unfold load
      omega
    have t : total (load c b) = total (load c a)-1 := by
      unfold total
      simp only [loads, Finset.sum_sub_distrib]
      simp
    have q : squares (load c b) = squares (load c a)-2*load c a i+1 := by
      have he : squares (load c a) - squares (load c b) = 2*load c a i-1 := by
        unfold squares
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [loads]; ring
        · intro j _ h
          simp [loads, Ne.symm h]
        · simp
      omega
    have hupp (j : L) : load c b j ≤ load c a j := by
      rw [loads]
      split <;> omega
    refine ⟨b, ⟨?_, ?_, ?_⟩, by omega⟩
    · intro v j h
      by_cases he : v = u
      · subst v; rw [hu'] at h; contradiction
      · rw [unchanged v he] at h
        exact ha.1 v j h
    · rcases ha.2.1 with h | h
      · left
        rw [t,q]
        have pos : 1 ≤ total (load c a) := by
          have hn : 0 ≤ total (load c b) :=
            Finset.sum_nonneg fun l _ => nonneg_load hc b l
          omega
        exact remove_safe high pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) h
      · exact Or.inr (fun l => (hupp l).trans_lt (h l))
    · intro v j ho
      by_cases he : i = j
      · subst j
        refine (min_le_left _ _).trans ?_
        simp only [loads, ↓reduceIte]
        omega
      simp only [loads, he, ↓reduceIte, sub_zero]
      have h := ha.2.2 v j ho
      by_cases hv : v = u
      · subst v
        rw [hu] at h
        change min x (load c a i) ≤ _ at h
        rw [min_eq_left high.le] at h
        exact (min_le_left _ _).trans h
      rw [unchanged v hv]
      apply le_trans _ h
      apply min_le_min le_rfl
      cases a v with
      | none => exact le_rfl
      | some l => exact hupp l

theorem cap_and_transfer (hc : ∀ l, 0 ≤ c l)
    (ha : Stage x c eligible offer a) (hb : Best x c eligible offer b) :
    Stable c eligible offer b := by
  classical
  let s := univ.filter (Stage x c eligible offer)
  have ne : s.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image s (fun w => total (load c w)) ne
  have hs := (mem_filter.mp hz).2
  apply transfer hs _ hb
  intro u
  by_contra! h
  obtain ⟨w,hw,lt⟩ := lower_stage hc hs u h
  exact (not_lt.mpr (hmin w (mem_filter.mpr ⟨mem_univ _,hw⟩))) lt

omit [Fintype L] in
theorem count_range (c : L → ℤ) (a : U → Option L) (l : L) :
    c l ≤ load c a l ∧ load c a l ≤ c l + Fintype.card U := by
  have lo : 0 ≤ hits a l := Finset.sum_nonneg (fun u _ => by split <;> omega)
  have hi : hits a l ≤ ∑ _u : U, (1 : ℤ) :=
    Finset.sum_le_sum (fun u _ => by split <;> omega)
  simp only [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one] at hi
  unfold load
  omega

def Trial (B : ℤ) (c : L → ℤ) (offer : U → L → Prop) (x : ℤ) : Prop :=
  x = B ∨ ∃ u l, offer u l ∧ c l ≤ x ∧ x ≤ c l + Fintype.card U

theorem price_exists {B : ℤ}
    (hB : ∀ l, c l + Fintype.card U < B) (ha : Stable c eligible offer a) :
    ∃ x, Trial B c offer x ∧ Stage x c eligible offer a := by
  classical
  let s := univ.filter (fun l => ∃ u, a u = none ∧ offer u l)
  by_cases ne : s.Nonempty
  · obtain ⟨l,hl,hm⟩ := Finset.exists_min_image s (load c a) ne
    obtain ⟨w,hw,ho⟩ := (mem_filter.mp hl).2
    have ok := ha.2 w l ho
    rw [hw] at ok
    refine ⟨load c a l, Or.inr ⟨w,l,ho,count_range c a l⟩,
      ha.1, Or.inl ok, ?_⟩
    intro u j hj
    cases hu : a u with
    | none =>
      exact (min_le_left _ _).trans (hm j (mem_filter.mpr ⟨mem_univ _,u,hu,hj⟩))
    | some i =>
      have h := ha.2 u j hj
      rw [hu] at h
      exact (min_le_right _ _).trans h
  · refine ⟨B, Or.inl rfl, ha.1,
      Or.inr (fun l => (count_range c a l).2.trans_lt (hB l)), ?_⟩
    intro u j hj
    cases hu : a u with
    | none => exact (ne ⟨j,mem_filter.mpr ⟨mem_univ _,u,hu,hj⟩⟩).elim
    | some i =>
      have h := ha.2 u j hj
      rw [hu] at h
      exact (min_le_right _ _).trans h

theorem optimum_exists (x : ℤ) (c : L → ℤ) (eligible offer : U → L → Prop) :
    ∃ a, Best x c eligible offer a := by
  classical
  let s := univ.filter (Valid eligible offer)
  have ne : s.Nonempty := ⟨fun _ => none, mem_filter.mpr ⟨mem_univ _, by
    intro u i hi
    contradiction⟩⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s (cost x c) ne
  exact ⟨a, (mem_filter.mp ha).2, fun b hb => hmin b (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩

/-- A single arbitrary minimizer per trial suffices. The right-hand side
tests the assignments returned by those trials against every original offer. -/
theorem one_approval {B : ℤ} (hc : ∀ l, 0 ≤ c l)
    (hB : ∀ l, c l + Fintype.card U < B)
    (solve : ℤ → U → Option L)
    (hsolve : ∀ x, Trial B c offer x → Best x c eligible offer (solve x)) :
    (∃ a, Stable c eligible offer a) ↔
      ∃ x, Trial B c offer x ∧ Stable c eligible offer (solve x) := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨x,trial,stage⟩ := price_exists hB ha
    exact ⟨x,trial,cap_and_transfer hc stage (hsolve x trial)⟩
  · rintro ⟨x,_,h⟩
    exact ⟨solve x,h⟩

#print axioms vacancy_test
#print axioms occupied_test
#print axioms remove_safe
#print axioms gap_up
#print axioms payments
#print axioms cost_difference
#print axioms rigidity
#print axioms transfer
#print axioms nonneg_load
#print axioms lower_stage
#print axioms cap_and_transfer
#print axioms count_range
#print axioms price_exists
#print axioms optimum_exists
#print axioms one_approval

end HousingVacancy
