import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace DegreeMonotoneLimit
open Filter Topology
open scoped Classical

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
variable {n k q : ℕ}

def edges (G : Graph n) : ℕ := G.edgeFinset.card

def degree (G : Graph n) (x : Fin n) : ℕ := G.degree x

/-- Order counts vertices, with all comparisons in the ambient labelling. -/
def Increasing (G : Graph n) (d : Fin n → ℕ) (p : Fin k → Fin n) : Prop :=
  Function.Injective p ∧ ∀ i j : Fin k, j.val = i.val + 1 →
    G.Adj (p i) (p j) ∧ d (p i) ≤ d (p j)

def HasPath (G : Graph n) (d : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ p : Fin k → Fin n, Increasing G d p

def insertEdge (G : Graph n) (x y : Fin n) : Graph n :=
  G ⊔ SimpleGraph.fromRel (fun a b => a = x ∧ b = y)

def Saturated (G : Graph n) (k : ℕ) : Prop :=
  ¬ HasPath G (degree G) k ∧ ∀ x y, x ≠ y → ¬ G.Adj x y →
    HasPath (insertEdge G x y) (degree (insertEdge G x y)) k

def raised (G : Graph n) (x v : Fin n) : ℕ :=
  degree G v + if v = x then 1 else 0

def Ready (G : Graph n) (k : ℕ) : Prop :=
  ∀ x, HasPath G (raised G x) k ∨
    ∃ p : Fin (k - 1) → Fin n, Increasing G (raised G x) p ∧
      ∃ i : Fin (k - 1), i.val + 1 = k - 1 ∧ p i = x

/-- A maximal path-free graph suffices, even without monotonicity of the property. -/
theorem saturated_exists (n : ℕ) (hk : 2 ≤ k) : ∃ G : Graph n, Saturated G k := by
  let S : Set (Graph n) := {G | ¬ HasPath G (degree G) k}
  have hs : S.Nonempty := by
    refine ⟨⊥, ?_⟩
    rintro ⟨p, _, hp⟩
    exact (hp ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).1
  obtain ⟨G, hG, hmax⟩ := S.toFinite.exists_maximal hs
  refine ⟨G, hG, ?_⟩
  intro x y hxy hmiss
  by_contra hf
  have hle : insertEdge G x y ≤ G := hmax (show insertEdge G x y ∈ S from hf) le_sup_left
  exact hmiss (hle (show (insertEdge G x y).Adj x y from Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩))

def costs (n k : ℕ) : Set ℕ := {e | ∃ G : Graph n, Saturated G k ∧ edges G = e}

def h (n k : ℕ) : ℕ := sInf (costs n k)

def ratio (k n : ℕ) : ℝ := (h n k : ℝ) / n

theorem h_attained (n : ℕ) (hk : 2 ≤ k) :
    ∃ G : Graph n, Saturated G k ∧ edges G = h n k := by
  obtain ⟨G, hG⟩ := saturated_exists n hk
  exact Nat.sInf_mem (show (costs n k).Nonempty from ⟨edges G, G, hG, rfl⟩)

theorem h_le {G : Graph n} (hG : Saturated G k) : h n k ≤ edges G :=
  Nat.sInf_le (show edges G ∈ costs n k from ⟨G, hG, rfl⟩)

/-- Realizable upper budgets for disjoint unions. -/
def Budget (k n : ℕ) (b : ℝ) : Prop :=
  ∃ G : Graph n, Ready G k ∧ Saturated G k ∧ (edges G : ℝ) ≤ b

def Block (G : Graph n) (k : ℕ) : Prop :=
  0 < n ∧ G.Connected ∧ Ready G k ∧ Saturated G k

def density (G : Graph n) : ℝ := (edges G : ℝ) / n

def values (k : ℕ) : Set ℝ :=
  {d | ∃ n, ∃ G : Graph n, Block G k ∧ density G = d}

def c (k : ℕ) : ℝ := sInf (values k)

def boundedValues (k D : ℕ) : Set ℝ :=
  {d | ∃ n, ∃ G : Graph n, Block G k ∧ (∀ v, degree G v ≤ D) ∧ density G = d}

def restricted (k D : ℕ) : ℝ := sInf (boundedValues k D)

theorem bounded_subset (k D : ℕ) : boundedValues k D ⊆ values k := by
  rintro d ⟨m, G, hG, _, rfl⟩
  exact ⟨m, G, hG, rfl⟩

theorem values_below (k : ℕ) : BddBelow (values k) := by
  refine ⟨0, ?_⟩
  rintro d ⟨m, G, _, rfl⟩
  unfold density
  positivity

theorem c_le_restricted {D : ℕ} (hne : (boundedValues k D).Nonempty) :
    c k ≤ restricted k D :=
  le_csInf hne fun _ hd => csInf_le (values_below k) (bounded_subset k D hd)

/-- The two padding graphs and the disjoint-union rule, stated as finite graph inputs. -/
structure Packing (q : ℕ) : Prop where
  add : ∀ {a b : ℕ} {x y : ℝ}, Budget (q+1) a x → Budget (q+1) b y →
    Budget (q+1) (a+b) (x+y)
  small : Budget (q+1) q ((q : ℝ) / 2 * q)
  large : Budget (q+1) (q+1) ((q : ℝ) / 2 * (q+1 : ℕ))

theorem empty_budget (hk : 0 < k) : Budget k 0 0 := by
  refine ⟨⊥, fun x => Fin.elim0 x, ⟨?_, fun x => Fin.elim0 x⟩, ?_⟩
  · rintro ⟨p, _⟩
    exact Fin.elim0 (p ⟨0, hk⟩)
  · simp [edges]

theorem copies (P : Packing q) {a : ℕ} {x : ℝ} (ha : Budget (q+1) a x) (t : ℕ) :
    Budget (q+1) (a*t) (x*t) := by
  induction t with
  | zero => simpa using (empty_budget (Nat.succ_pos q))
  | succ t ih =>
    rw [Nat.mul_succ, Nat.cast_succ, mul_add, mul_one]
    exact P.add ih ha

theorem padding (P : Packing q) (hq : 0 < q) (hn : q*q ≤ n) :
    Budget (q+1) n ((q : ℝ) / 2 * n) := by
  let r := n % q
  let t := n / q - r
  have hr : r < q := Nat.mod_lt n hq
  have hdiv : q ≤ n / q := (Nat.le_div_iff_mul_le hq).mpr hn
  have ht : t + r = n / q := Nat.sub_add_cancel (by omega)
  have he : q*t + (q+1)*r = n := by
    calc
      _ = r + q*(t+r) := by ring
      _ = n := by rw [ht]; exact Nat.mod_add_div n q
  have hp := P.add (copies P P.small t) (copies P P.large r)
  rw [← he]
  push_cast at hp ⊢
  convert hp using 1
  ring

theorem sparse (P : Packing q) (hq : 0 < q) (hn : q*q ≤ n) :
    (h n (q+1) : ℝ) ≤ (q : ℝ) / 2 * n := by
  obtain ⟨G, _, hG, hb⟩ := padding P hq hn
  exact (Nat.cast_le.mpr (h_le hG)).trans hb

/-- A block of order s needs fewer than q²+s padding vertices, independently of n. -/
theorem pack_block (P : Packing q) (hq : 0 < q) {s : ℕ} {G : Graph s}
    (hG : Block G (q+1)) (hn : q*q ≤ n) :
    (h n (q+1) : ℝ) ≤ density G * n + (q : ℝ)/2 * (q*q+s : ℕ) := by
  let t := (n - q*q) / s
  let a := q*q + (n - q*q) % s
  have ha : q*q ≤ a := Nat.le_add_right _ _
  have hab : a ≤ q*q+s := Nat.add_le_add_left (Nat.mod_lt _ hG.1).le _
  have he : a + s*t = n := by
    unfold a t
    rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hn]
  have hsn : s*t ≤ n := by omega
  have bg : Budget (q+1) s (edges G) := ⟨G, hG.2.2.1, hG.2.2.2, le_rfl⟩
  have build := P.add (padding P hq ha) (copies P bg t)
  rw [he] at build
  obtain ⟨H, _, hH, hb⟩ := build
  refine (Nat.cast_le.mpr (h_le hH)).trans (hb.trans ?_)
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr hG.1
  have cost : (edges G : ℝ)*t = density G * (↑(s*t) : ℝ) := by
    rw [Nat.cast_mul, ← mul_assoc, density, div_mul_cancel₀ _ hs.ne']
  rw [cost, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsn)
    (by unfold density; positivity))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) (by positivity))

theorem absorb (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, C < δ * m := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [mul_comm]
  exact (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hm))

theorem upper (P : Packing q) (hq : 0 < q) (hne : (values (q+1)).Nonempty)
    {b : ℝ} (hb : c (q+1) < b) : ∀ᶠ m in atTop, ratio (q+1) m < b := by
  obtain ⟨d, ⟨s, G, hG, rfl⟩, hd⟩ := exists_lt_of_csInf_lt hne hb
  filter_upwards [eventually_ge_atTop (q*q), eventually_gt_atTop 0,
    absorb ((q : ℝ)/2 * (q*q+s : ℕ)) (sub_pos.mpr hd)] with m hm hm0 he
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hm0 : 0 < (m : ℝ))).mpr
  linarith only [pack_block P hq hG hm, he]

/-- A nonempty sum of connected ready saturated blocks, with both totals exact. -/
inductive Accounting (k D : ℕ) : ℕ → ℕ → Prop
  | single {s : ℕ} (G : Graph s) (hb : Block G k) (hd : ∀ v, degree G v ≤ D) :
      Accounting k D s (edges G)
  | join {a b x y : ℕ} : Accounting k D a x → Accounting k D b y →
      Accounting k D (a+b) (x+y)

/-- Component averaging. No attainment of either real infimum is required. -/
theorem account_bound {D e : ℕ} (A : Accounting k D n e) :
    (boundedValues k D).Nonempty ∧ restricted k D * n ≤ (e : ℝ) := by
  induction A with
  | @single s G hb hd =>
    have hv : density G ∈ boundedValues k D := ⟨s, G, hb, hd, rfl⟩
    refine ⟨⟨_, hv⟩, ?_⟩
    apply (le_div_iff₀ (show 0 < (s : ℝ) from Nat.cast_pos.mpr hb.1)).mp
    exact csInf_le ((values_below k).mono (bounded_subset k D)) hv
  | join _ _ ih ij =>
    refine ⟨ih.1, ?_⟩
    rw [Nat.cast_add, Nat.cast_add, mul_add]
    exact add_le_add ih.2 ij.2

def Components (k : ℕ) : Prop :=
  ∀ {n D : ℕ} {J : Graph n}, 0 < n → Ready J k → Saturated J k →
    (∀ v, degree J v ≤ D) → Accounting k D n (edges J)

/-- All counts are unnormalized. W is charged by the sum w of its degrees. -/
structure Cut (q M : ℕ) (ρ C : ℝ) {m j : ℕ} (G : Graph m) (J : Graph j) where
  T : ℕ
  U : ℕ
  w : ℕ
  L : ℕ
  F : ℕ
  copies_pos : 0 < T
  output_pos : 0 < j
  ready : Ready J (q+1)
  saturated : Saturated J (q+1)
  degrees : ∀ v, degree J v ≤ M+1
  high : (U : ℝ) ≤ q*ρ*m
  low : (w : ℝ) ≤ q*ρ*m + C
  general : (4:ℝ)/3*m ≤ edges G + C
  special : 0 < F → (7:ℝ)/5*m ≤ edges G + C
  vertices : (T : ℝ)*((m : ℝ)-U-w) + L + F ≤ j
  cost : (edges J : ℝ) ≤ (T : ℝ)*((edges G : ℝ) + 4*(q : ℝ)*w + 12*(q : ℝ)*edges G/M) +
    (4:ℝ)/3*L + (15:ℝ)/11*F

/-- Uniformity in m is necessary only for M and the additive counting error C. -/
def Reconstruction (q : ℕ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → 4*(q : ℝ)*ρ ≤ 1 →
    ∃ (M : ℕ) (C : ℝ), 0 < M ∧ 1/(M : ℝ) ≤ ρ ∧ 0 ≤ C ∧
      ∀ᶠ m : ℕ in atTop, ∀ G : Graph m, Saturated G (q+1) →
        edges G = h m (q+1) → (edges G : ℝ) ≤ (q : ℝ)/2*m →
        ∃ j, ∃ J : Graph j, Nonempty (Cut q M ρ C G J)

/-- Charge lost vertices at the target density. The three leading errors have
coefficients 4, 6 and 1. At least half the main term remains to absorb them. -/
theorem core_charge {q m x ρ C M u w δ : ℝ}
    (hq : 0 ≤ q) (hm : 0 ≤ m) (hx : 0 ≤ x) (hs : x ≤ q/2)
    (hr : 0 ≤ ρ) (hr' : 4*q*ρ ≤ 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (hM : 1/M ≤ ρ) (hu : u ≤ q*ρ*m) (hw : w ≤ q*ρ*m+C)
    (habs : (5*q+22*q^2*ρ+δ)*C ≤ δ/2*m) :
    x*m + 4*q*w + 12*q*(x*m)/M ≤ (x+22*q^2*ρ+δ)*(m-u-w) := by
  let z := 22*q^2*ρ+δ
  have hz : 0 ≤ z := by unfold z; positivity
  have h1 : 4*q*w ≤ 4*q*(q*ρ*m+C) :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  have h2 : 12*q*(x*m)/M ≤ 6*q^2*ρ*m := by
    calc
      _ = 12*q*(x*m)*(1/M) := by ring
      _ ≤ 12*q*(x*m)*ρ := mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 12*q*m*ρ by positivity)]
  have h3 : (x+z)*(u+w) ≤ (q/2+z)*(2*q*ρ*m+C) :=
    calc
      _ ≤ (x+z)*(2*q*ρ*m+C) := mul_le_mul_of_nonneg_left
        (by linarith only [hu, hw]) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hs]) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hr' (show 0 ≤ z*m by positivity)
  unfold z at h3 h4
  linarith only [h1, h2, h3, h4, habs, mul_nonneg hq hc]

/-- Neither multiplicity nor the number of diversion vertices is bounded here. -/
theorem cut_bound {M m j : ℕ} {ρ C δ : ℝ} {G : Graph m} {J : Graph j}
    (A : Cut q M ρ C G J) (hm : 0 < (m : ℝ))
    (hs : (edges G : ℝ) ≤ (q : ℝ)/2*m)
    (hr : 0 < ρ) (hr' : 4*(q : ℝ)*ρ ≤ 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (hM : 1/(M : ℝ) ≤ ρ) (ha : C ≤ δ*m)
    (hb : (5*(q : ℝ)+22*(q : ℝ)^2*ρ+δ)*C ≤ δ/2*m) :
    (edges J : ℝ) ≤ (density G + 22*(q : ℝ)^2*ρ + δ)*j := by
  let x := density G
  let y := x + 22*(q : ℝ)^2*ρ + δ
  have hx : 0 ≤ x := by unfold x density; positivity
  have he : x*m = edges G := div_mul_cancel₀ _ hm.ne'
  have hs' : x ≤ (q : ℝ)/2 := (div_le_iff₀ hm).mpr hs
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : x+δ ≤ y := by
    unfold y
    linarith only [show 0 ≤ 22*(q : ℝ)^2*ρ by positivity]
  have base := core_charge (Nat.cast_nonneg q) hm.le hx hs' hr.le hr' hc hd hM A.high A.low hb
  rw [he] at base
  have hL : (4:ℝ)/3 ≤ y := by
    apply le_trans _ hxy
    apply le_of_mul_le_mul_right _ hm
    linarith only [A.general, he, ha]
  have hF : (15:ℝ)/11 * A.F ≤ y * A.F := by
    by_cases hf : 0 < A.F
    · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have h7 : (7:ℝ)/5 ≤ x+δ := by
        apply le_of_mul_le_mul_right _ hm
        linarith only [A.special hf, he, ha]
      linarith only [h7, hxy]
    · simp [Nat.eq_zero_of_not_pos hf]
  refine A.cost.trans ?_
  calc
    _ ≤ (A.T : ℝ)*(y*((m : ℝ)-A.U-A.w)) + y*A.L + y*A.F :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left base (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _))) hF
    _ = y*((A.T : ℝ)*((m : ℝ)-A.U-A.w)+A.L+A.F) := by ring
    _ ≤ y*j := mul_le_mul_of_nonneg_left A.vertices hy

/-- The degree cap is fixed before the residual tolerance δ is chosen. -/
theorem uniform_bound (P : Packing q) (K : Components (q+1))
    (R : Reconstruction q) (hq : 0 < q) {ρ : ℝ}
    (hr : 0 < ρ) (hr' : 4*(q : ℝ)*ρ ≤ 1) :
    ∃ M : ℕ, 0 < M ∧ 1/(M : ℝ) ≤ ρ ∧ (boundedValues (q+1) (M+1)).Nonempty ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop,
        restricted (q+1) (M+1) ≤ ratio (q+1) m + 22*(q : ℝ)^2*ρ + δ := by
  obtain ⟨M, C, hM, hMρ, hC, hbuild⟩ := R ρ hr hr'
  have both : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop,
      (boundedValues (q+1) (M+1)).Nonempty ∧
      restricted (q+1) (M+1) ≤ ratio (q+1) m + 22*(q : ℝ)^2*ρ + δ := by
    intro δ hd
    filter_upwards [hbuild, eventually_ge_atTop (q*q), eventually_gt_atTop 0,
      absorb C hd, absorb ((5*(q : ℝ)+22*(q : ℝ)^2*ρ+δ)*C) (half_pos hd)]
      with m build hm hm0 ha hb
    obtain ⟨G, hg, he⟩ := h_attained m (show 2 ≤ q+1 by omega)
    have hs := sparse P hq hm
    rw [← he] at hs
    obtain ⟨j, J, ⟨A⟩⟩ := build G hg he hs
    obtain ⟨hne, hlo⟩ := account_bound (K A.output_pos A.ready A.saturated A.degrees)
    have hu := cut_bound A (Nat.cast_pos.mpr hm0) hs hr hr' hC hd hMρ ha.le hb.le
    have heq : density G = ratio (q+1) m := by rw [density, ratio, he]
    rw [heq] at hu
    exact ⟨hne, le_of_mul_le_mul_right (hlo.trans hu) (Nat.cast_pos.mpr A.output_pos)⟩
  obtain ⟨_, hne, _⟩ := (both 1 one_pos).exists
  exact ⟨M, hM, hMρ, hne, fun δ hd => (both δ hd).mono fun _ hx => hx.2⟩

/-- Choose ρ once. The same cap works for every residual tolerance. -/
theorem approximate (P : Packing q) (K : Components (q+1))
    (R : Reconstruction q) (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ 1/(M : ℝ) ≤ min (1/(4*(q : ℝ))) (ε/(22*(q : ℝ)^2)) ∧
      (boundedValues (q+1) (M+1)).Nonempty ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop,
        restricted (q+1) (M+1) ≤ ratio (q+1) m + ε + δ := by
  let ρ := min (1/(4*(q : ℝ))) (ε/(22*(q : ℝ)^2))
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr : 0 < ρ := lt_min (by positivity) (by positivity)
  have hr' : 4*(q : ℝ)*ρ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*(q : ℝ))).mp (min_le_left _ _)
  have herr : 22*(q : ℝ)^2*ρ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 22*(q : ℝ)^2)).mp (min_le_right _ _)
  obtain ⟨M, hM, hMρ, hn, hh⟩ := uniform_bound P K R hq hr hr'
  refine ⟨M, hM, hMρ, hn, ?_⟩
  intro δ hd
  filter_upwards [hh δ hd] with m hm
  linarith only [hm, herr]

theorem lower (P : Packing q) (K : Components (q+1))
    (R : Reconstruction q) (hq : 0 < q) {a : ℝ} (ha : a < c (q+1)) :
    ∀ᶠ m in atTop, a < ratio (q+1) m := by
  have he : 0 < (c (q+1)-a)/3 := by linarith only [ha]
  obtain ⟨M, _, _, hn, hh⟩ := approximate P K R hq he
  filter_upwards [hh _ he] with m hm
  linarith only [hm, ha, c_le_restricted hn]

/-- Separation from c by more than ε contradicts packing at the midpoint. -/
theorem degree_cap (P : Packing q) (K : Components (q+1))
    (R : Reconstruction q) (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ 1/(M : ℝ) ≤ min (1/(4*(q : ℝ))) (ε/(22*(q : ℝ)^2)) ∧
      (boundedValues (q+1) (M+1)).Nonempty ∧
      c (q+1) ≤ restricted (q+1) (M+1) ∧ restricted (q+1) (M+1) ≤ c (q+1) + ε := by
  obtain ⟨M, hM, hr, hn, hh⟩ := approximate P K R hq he
  refine ⟨M, hM, hr, hn, c_le_restricted hn, ?_⟩
  by_contra! hbad
  let δ := (restricted (q+1) (M+1) - (c (q+1) + ε))/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hbad)
  have hv := hn.mono (bounded_subset (q+1) (M+1))
  obtain ⟨m, hm, hu⟩ := ((hh δ hd).and (upper P hq hv (lt_add_of_pos_right _ hd))).exists
  unfold δ at hm hu
  linarith only [hm, hu]

/-- Exact limit identification for the minimum number of edges on n vertices. -/
theorem limit_eq_inf (P : Packing q) (K : Components (q+1))
    (R : Reconstruction q) (hq : 0 < q) :
    (values (q+1)).Nonempty ∧
    Tendsto (fun n : ℕ => (h n (q+1) : ℝ) / n) atTop (𝓝 (sInf (values (q+1)))) := by
  obtain ⟨M, _, _, hn, _⟩ := approximate P K R hq (show (0:ℝ) < 1 from one_pos)
  have hv := hn.mono (bounded_subset (q+1) (M+1))
  exact ⟨hv, tendsto_order.mpr ⟨fun _ ha => lower P K R hq ha,
    fun _ hb => upper P hq hv hb⟩⟩

theorem exists_limit (hk : 7 ≤ k) (P : Packing (k-1)) (K : Components k)
    (R : Reconstruction (k-1)) :
    ∃ l : ℝ, l = sInf (values k) ∧ Tendsto (fun n : ℕ => (h n k : ℝ) / n) atTop (𝓝 l) := by
  have hk' : k-1+1 = k := by omega
  have hK : Components (k-1+1) := by rw [hk']; exact K
  have hlim := (limit_eq_inf P hK R (by omega)).2
  rw [hk'] at hlim
  exact ⟨_, rfl, hlim⟩

end DegreeMonotoneLimit
