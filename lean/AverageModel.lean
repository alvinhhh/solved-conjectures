import TransportExact
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Prod

/-! Joint optimization of both average degrees in uniform discrete transport.
The four-corner condition follows §3.1 of Johnson and Steinerberger. -/
noncomputable section
namespace Transport.Average
open Finset
variable {A B : Type} [Fintype A] [Fintype B] {m n : ℕ}

def colDegree (p : A → B → ℝ) (j : B) : ℕ := (univ.filter fun i => 0 < p i j).card

def edges (p : A → B → ℝ) : ℕ := ∑ j, colDegree p j

theorem edges_eq (p : A → B → ℝ) : edges p = ∑ i, degree p i := by
  simp only [edges, colDegree, degree, card_filter]
  exact sum_comm

/-- The set ranges over every optimizer for every admissible real cost matrix. -/
def supports (m n : ℕ) : Set ℕ :=
  {e | ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
      (c p : A → B → ℝ), Fintype.card A = m ∧ Fintype.card B = n ∧
      Rectangles c ∧ Minimizes c p ∧ edges p = e}

def D (m n : ℕ) : ℕ := sSup (supports m n) - n

theorem supports_bounded (m n : ℕ) : BddAbove (supports m n) := by
  refine ⟨n * m, ?_⟩
  rintro _ ⟨A,B,tA,tB,c,p,rfl,rfl,_,_,rfl⟩
  calc
    edges p ≤ ∑ _j : B, Fintype.card A := sum_le_sum fun j _ =>
      (card_filter_le _ _).trans card_univ.le
    _ = _ := by simp

theorem supports_nonempty (hm : 1 ≤ m) (hmn : m ≤ n) : (supports m n).Nonempty := by
  obtain ⟨A,B,tA,tB,c,p,i,hA,hB,hr,ho,_⟩ := attained m n hm hmn
  exact ⟨edges p,A,B,tA,tB,c,p,hA,hB,hr,ho,rfl⟩

theorem supports_iff (hn : 0 < n) {e : ℕ} : e ∈ supports m n ↔
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (p : A → B → ℝ),
      Fintype.card A = m ∧ Fintype.card B = n ∧ Margins p ∧ Free p ∧ edges p = e := by
  constructor
  · rintro ⟨A,B,tA,tB,c,p,hA,hB,hr,ho,rfl⟩
    have hb : (0 : ℝ) < Fintype.card B := by rw [hB]; exact_mod_cast hn
    have opt := (rescale hb).mp ho
    let q := fun i j => (Fintype.card B : ℝ) * p i j
    refine ⟨A,B,tA,tB,q,hA,hB,opt.1,optimal_free hr opt,?_⟩
    simp only [edges, colDegree, q, mul_pos_iff_of_pos_left hb]
  · rintro ⟨A,B,tA,tB,p,hA,hB,hp,hf,rfl⟩
    have hb : (0 : ℝ) < Fintype.card B := by rw [hB]; exact_mod_cast hn
    let q := fun i j => p i j / (Fintype.card B : ℝ)
    refine ⟨A,B,tA,tB,exposingCost p,q,hA,hB,exposingCost_rectangles hf,?_,?_⟩
    · rw [rescale hb]
      change Optimal _ (fun i j => (Fintype.card B : ℝ) * q i j)
      simpa only [q, mul_div_cancel₀ _ hb.ne'] using exposingCost_optimal hp
    · simp only [edges, colDegree, q, div_pos_iff_of_pos_right hb]

theorem colDegree_pos {p : A → B → ℝ} (hp : Margins p) (j : B) : 1 ≤ colDegree p j := by
  apply card_pos.mpr
  by_contra h
  have z : ∑ i, p i j ≤ 0 := sum_nonpos fun i _ => le_of_not_gt fun hi =>
    h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  rw [hp.2.2] at z
  norm_num at z

theorem exact_D (hm : 1 ≤ m) (hmn : m ≤ n) : IsGreatest (supports m n) (n + D m n) := by
  have b := supports_bounded m n
  have h := Nat.sSup_mem (supports_nonempty hm hmn) b
  obtain ⟨A,B,tA,tB,p,_,hb,hp,_,he⟩ := (supports_iff (by omega : 0 < n)).mp h
  have hle : n ≤ sSup (supports m n) := by
    rw [← he]
    calc
      n = ∑ _j : B, 1 := by simp [hb]
      _ ≤ edges p := sum_le_sum fun j _ => colDegree_pos hp j
  rw [D, Nat.add_sub_of_le hle]
  exact ⟨h,fun _ hx => le_csSup b hx⟩

theorem le_D (hm : 1 ≤ m) (hmn : m ≤ n) {p : A → B → ℝ}
    (ha : Fintype.card A = m) (hb : Fintype.card B = n) (hp : Margins p) (hf : Free p) :
    edges p ≤ n + D m n :=
  (exact_D hm hmn).2 ((supports_iff (by omega : 0 < n)).mpr
    ⟨A,B,inferInstance,inferInstance,p,ha,hb,hp,hf,rfl⟩)

def line (m n h : ℕ) : ℝ := ((h:ℝ)-1)*n/2 + (m:ℝ)*(m-1)/(2*h)

private theorem cut_exists (m n : ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧ (n = 0 ∨ m*(m-1) ≤ h*(h+1)*n) := by
  refine ⟨m+1, by omega, ?_⟩
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  exact (Nat.mul_le_mul (by omega : m ≤ m+1) (by omega : m-1 ≤ m+1+1)).trans
    (Nat.le_mul_of_pos_right _ (by omega))

def cut (m n : ℕ) : ℕ := Nat.find (cut_exists m n)
def U (m n : ℕ) : ℝ := line m n (cut m n)

theorem cut_spec (m : ℕ) (hn : 0 < n) :
    1 ≤ cut m n ∧ cut m n * (cut m n - 1) * n ≤ m * (m-1) ∧
    m * (m-1) ≤ cut m n * (cut m n + 1) * n := by
  obtain ⟨hh,hu⟩ := Nat.find_spec (cut_exists m n)
  refine ⟨hh,?_,hu.resolve_left hn.ne'⟩
  by_cases hc : cut m n ≤ 1
  · simp [Nat.sub_eq_zero_of_le hc]
  have h := Nat.find_min (cut_exists m n) (show cut m n - 1 < cut m n by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ cut m n), mul_comm (cut m n - 1)] at h
  exact le_of_not_ge fun he => h ⟨by omega, Or.inr he⟩

end Transport.Average
