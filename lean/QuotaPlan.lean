import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coverage of balls at a fixed eligibility threshold. -/
noncomputable section
namespace MovingCenters

variable {X : Type*} [DecidableEq X]

structure Dist (X : Type*) where
  d : X → X → ℝ
  nonneg : ∀ i j, 0 ≤ d i j
  symm : ∀ i j, d i j = d j i
  tri : ∀ i j k, d i k ≤ d i j + d j k

def Covers (D : Dist X) (M N C : Finset X) (q : ℕ) (b : ℝ) :=
  ∀ y ∈ M, ∀ R : ℝ, 0 ≤ R → ∀ S : Finset X, S ⊆ N → q ≤ S.card →
    (∀ i ∈ S, D.d y i ≤ R) → ∃ c ∈ C, D.d y c ≤ b * R

def Fair (D : Dist X) (M N C : Finset X) (q : ℕ) (b : ℝ) :=
  ∀ y ∈ M, ∀ S : Finset X, S ⊆ N → q ≤ S.card →
    ∃ i ∈ S, ∃ c ∈ C, D.d i c ≤ b * D.d i y

def Cost (A B : Finset X) : ℕ := (B \ A).card

def Reserved (D : Dist X) (A₀ A B U : Finset X) (f : X → X) :=
  (∀ a ∈ A \ A₀, f a ∈ B \ U ∧ ∀ b ∈ U, D.d a (f a) ≤ D.d a b) ∧
  Set.InjOn f ↑(A \ A₀)

def Blend (D : Dist X) (A₀ A B U : Finset X) :=
  U ⊆ B ∧ (U = ∅ ∨ ∃ f, Reserved D A₀ A B U f)

def Required (B U : Finset X) (p : X → X) := (B \ U) ∪ U.image p

def Parents (D : Dist X) (A₀ B₀ : Finset X) (p : X → X) :=
  ∀ b ∈ B₀, p b ∈ A₀ ∧ ∀ a ∈ A₀, D.d b (p b) ≤ D.d b a

end MovingCenters
end

/-! Epoch lengths, quotas and batch sizes for moving centers. -/
noncomputable section
namespace MovingCenters

def period (k : ℕ) := (k + 8) / 9

def quota (n k : ℕ) := (n + k - 1) / k

def baseQuota (n k : ℕ) := max 1 (quota (n - 2 * period k) k)

def batches (n k : ℕ) := n + 2 * period k - k * baseQuota n k

theorem period_bounds {k : ℕ} (hk : 12 ≤ k) :
    0 < period k ∧ 6 * period k ≤ k ∧ k ≤ 9 * period k := by
  unfold period
  omega

private theorem quota_covers {k : ℕ} (hk : 0 < k) (n : ℕ) :
    n ≤ k * quota n k := by
  have h := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self ((n + k - 1) / k))
  rw [Nat.succ_mul, Nat.mul_comm _ k] at h
  unfold quota
  omega

private theorem baseQuota_pos (n k : ℕ) : 0 < baseQuota n k :=
  le_max_left 1 _

private theorem epoch_bound {k : ℕ} (hk : 0 < k) (n : ℕ) :
    n ≤ k * baseQuota n k + 2 * period k := by
  have h : n - 2 * period k ≤ k * baseQuota n k :=
    (quota_covers hk _).trans (Nat.mul_le_mul_left k (le_max_right _ _))
  omega

theorem batch_feasible {k : ℕ} (hk : 12 ≤ k) (n : ℕ) :
    batches n k * (baseQuota n k + 1) ≤ n := by
  have hbound := epoch_bound (by omega : 0 < k) n
  have hperiod := (period_bounds hk).2.1
  have hsize : batches n k + 2 * period k ≤ k := by
    unfold batches
    omega
  have hcapacity := Nat.mul_le_mul_right (baseQuota n k) hsize
  rw [Nat.add_mul] at hcapacity
  have hreserve : 2 * period k ≤ 2 * period k * baseQuota n k :=
    Nat.le_mul_of_pos_right _ (baseQuota_pos n k)
  rw [Nat.mul_succ]
  by_cases h : batches n k = 0
  · simp [h]
  · unfold batches at *
    omega

theorem update_bounds {k n i j r : ℕ} (hk : 12 ≤ k) (hij : i + j ≤ 2 * period k)
    (hr : r + j = n + i) (hrp : 0 < r) :
    0 < baseQuota n k ∧ baseQuota n k ≤ quota r k ∧
      (r - k * baseQuota n k ≤ batches n k - j) ∧
      (k * baseQuota n k < r → baseQuota n k < quota r k) := by
  have hcover := quota_covers (by omega : 0 < k) r
  refine ⟨baseQuota_pos n k, max_le ?_ ?_, ?_, ?_⟩
  · exact Nat.pos_of_mul_pos_left (hrp.trans_le hcover)
  · exact Nat.div_le_div_right (by omega : n - 2 * period k + k - 1 ≤ r + k - 1)
  · unfold batches
    omega
  · intro h
    exact Nat.lt_of_mul_lt_mul_left (h.trans_le hcover)

#print axioms period_bounds
#print axioms batch_feasible
#print axioms update_bounds

end MovingCenters
end

/-! Coverage at a fixed quota by a maximal family of qualified groups. -/

noncomputable section
namespace MovingCenters

variable {X : Type*} (D : Dist X) (M N C A : Finset X) (q : ℕ) (rho : X → ℝ)

variable
  (hattain : q ≤ N.card → ∀ i ∈ N, ∃ G : Finset X, G ⊆ N ∧ G.card = q ∧ i ∈ G ∧
    ∃ y ∈ M, ∀ j ∈ G, D.d y j ≤ rho i)
  (hmin : ∀ G : Finset X, G ⊆ N → G.card = q → ∀ y ∈ M, ∀ R : ℝ, 0 ≤ R →
    (∀ j ∈ G, D.d y j ≤ R) → ∀ i ∈ G, rho i ≤ R)
  (hmax : ∀ G : Finset X, G ⊆ N → G.card = q → ∀ y ∈ M, ∀ R : ℝ, 0 ≤ R →
    (∀ j ∈ G, D.d y j ≤ R) → (∀ j ∈ G, R ≤ 2 * rho j) → ∃ j ∈ G, j ∈ A)

include hattain hmin hmax

/-- Induct by taking a counterexample of least radius. Its minimizing group
must be qualified, since any smaller-radius violation would give a short path. -/
private theorem qualified_near (hn : q ≤ N.card)
    (hnear : ∀ j ∈ A, ∃ c ∈ C, D.d j c ≤ 18 * rho j) :
    ∀ i ∈ N, ∃ c ∈ C, D.d i c ≤ 20 * rho i := by
  classical
  intro a ha
  by_contra hfail
  let bad := N.filter fun i => ¬ ∃ c ∈ C, D.d i c ≤ 20 * rho i
  have hbad : bad.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hfail⟩⟩
  obtain ⟨i, hi, hleast⟩ := Finset.exists_min_image bad rho hbad
  obtain ⟨hiN, hfar⟩ := Finset.mem_filter.mp hi
  obtain ⟨G, hGN, hcard, hiG, y, hy, hball⟩ := hattain hn i hiN
  have hr : 0 ≤ rho i := (D.nonneg y i).trans (hball i hiG)
  have hstep : ∀ j ∈ G, D.d i j ≤ 2 * rho i := by
    intro j hj
    linarith only [D.tri i y j, D.symm i y, hball i hiG, hball j hj]
  have hqual : ∀ j ∈ G, rho i ≤ 2 * rho j := by
    intro j hj
    by_contra hsmall
    have hjbad : j ∈ bad := by
      refine Finset.mem_filter.mpr ⟨hGN hj, ?_⟩
      rintro ⟨c, hc, hjc⟩
      apply hfar
      refine ⟨c, hc, ?_⟩
      linarith only [D.tri i j c, hstep j hj, hjc, hsmall, hr]
    linarith only [hleast j hjbad, hsmall, hr]
  obtain ⟨j, hj, hjA⟩ := hmax G hGN hcard y hy (rho i) hr hball hqual
  obtain ⟨c, hc, hjc⟩ := hnear j hjA
  have hrj := hmin G hGN hcard y hy (rho i) hr hball j hj
  apply hfar
  refine ⟨c, hc, ?_⟩
  linarith only [D.tri i j c, hstep j hj, hjc, hrj]

/-- If every assigned agent has a center within 18 times its minimum radius,
then all balls containing at least the quota have coverage factor 21. -/
theorem qualified_cover_of_assigned (hq : 0 < q)
    (hnear : ∀ j ∈ A, ∃ c ∈ C, D.d j c ≤ 18 * rho j) :
    Covers D M N C q 21 := by
  intro y hy R hR S hSN hqS hball
  obtain ⟨G, hGS, hcard⟩ := Finset.exists_subset_card_eq hqS
  have hGN : G ⊆ N := fun _ hj => hSN (hGS hj)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < G.card by rw [hcard]; exact hq)
  have hn := hqS.trans (Finset.card_le_card hSN)
  have hri := hmin G hGN hcard y hy R hR (fun j hj => hball j (hGS hj)) i hi
  obtain ⟨c, hc, hic⟩ := qualified_near D M N C A q rho hattain hmin hmax hn hnear i (hGN hi)
  refine ⟨c, hc, ?_⟩
  linarith only [D.tri y i c, hball i (hGS hi), hic, hri]

/-- Each assigned agent lies in a qualified group whose enclosing site has a
selected center within eight group radii. Maximality gives factor 21. -/
theorem qualified_cover (hq : 0 < q)
    (hassigned : ∀ i ∈ A, ∃ G : Finset X, G ⊆ N ∧ G.card = q ∧ i ∈ G ∧
      ∃ y ∈ M, ∃ R : ℝ, (∀ j ∈ G, D.d y j ≤ R) ∧ (∀ j ∈ G, R ≤ 2 * rho j) ∧
        ∃ c ∈ C, D.d y c ≤ 8 * R) :
    Covers D M N C q 21 := by
  apply qualified_cover_of_assigned D M N C A q rho hattain hmin hmax hq
  intro i hi
  obtain ⟨G, _, _, hiG, y, _, R, hball, hqual, c, hc, hclose⟩ := hassigned i hi
  refine ⟨c, hc, ?_⟩
  linarith only [D.tri i y c, D.symm i y, hball i hiG, hqual i hiG, hclose]

#print axioms qualified_cover

end MovingCenters
end

noncomputable section
namespace MovingCenters

variable {X : Type*} [DecidableEq X]

private theorem nearest (f : X → ℝ) (N : Finset X) (q : ℕ) (h : q ≤ N.card) :
    ∃ S : Finset X, S ⊆ N ∧ S.card = q ∧
      ∀ i ∈ S, ∀ z ∈ N, z ∉ S → f i ≤ f z := by
  induction q generalizing N with
  | zero => exact ⟨∅, by simp⟩
  | succ q ih =>
    obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image N f
      (Finset.card_pos.mp (by omega))
    obtain ⟨S, hS, hcard, hnear⟩ := ih (N.erase y) (by
      rw [Finset.card_erase_of_mem hy]
      omega)
    have hyS : y ∉ S := fun hy' => (Finset.mem_erase.mp (hS hy')).1 rfl
    refine ⟨insert y S, Finset.insert_subset hy (hS.trans (Finset.erase_subset y N)),
      by rw [Finset.card_insert_of_notMem hyS, hcard], ?_⟩
    intro i hi z hz hzS
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hmin z hz
    · exact hnear i hi z (Finset.mem_erase.mpr
        ⟨fun he => hzS (Finset.mem_insert.mpr (.inl he)), hz⟩)
        (fun hz' => hzS (Finset.mem_insert_of_mem hz'))

theorem choose_leaders (D : Dist X) (N : Finset X) (q p : ℕ) (h : p * (q+1) ≤ N.card) :
    ∃ L : Finset X, ∃ F : X → Finset X, L ⊆ N ∧ L.card = p ∧
      (∀ x ∈ L, F x ⊆ N \ L ∧ (F x).card = q) ∧
      (∀ x ∈ L, ∀ z ∈ L, x ≠ z → Disjoint (F x) (F z) ∧
        ((∀ i ∈ F x, D.d x i ≤ D.d x z) ∨ (∀ i ∈ F z, D.d z i ≤ D.d z x))) := by
  induction p generalizing N with
  | zero => exact ⟨∅, fun _ => ∅, by simp⟩
  | succ p ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
    have hsize := Finset.card_erase_of_mem hx
    obtain ⟨S, hS, hcard, hnear⟩ := nearest (D.d x) (N.erase x) q (by omega)
    let M := N.erase x \ S
    have hM : p * (q+1) ≤ M.card := by
      dsimp [M]
      rw [Finset.card_sdiff_of_subset hS, hcard, hsize]
      omega
    obtain ⟨L, F, hL, hcount, hF, hpairs⟩ := ih M hM
    have hMN : M ⊆ N.erase x := Finset.sdiff_subset
    have hLN := hL.trans hMN
    have hne : ∀ z ∈ L, z ≠ x := fun z hz => (Finset.mem_erase.mp (hLN hz)).1
    have haux : ∀ z ∈ L, Disjoint S (F z) ∧ ∀ i ∈ S, D.d x i ≤ D.d x z := by
      intro z hz
      refine ⟨Finset.disjoint_left.mpr ?_, fun i hi =>
        hnear i hi z (hLN hz) (Finset.mem_sdiff.mp (hL hz)).2⟩
      intro i hi hiF
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ((hF z hz).1 hiF)).1).2 hi
    refine ⟨insert x L, fun z => if z = x then S else F z,
      Finset.insert_subset hx (hLN.trans (Finset.erase_subset x N)),
      by rw [Finset.card_insert_of_notMem (fun hxL => hne x hxL rfl), hcount], ?_, ?_⟩
    · intro z hzIns
      dsimp only
      rcases Finset.mem_insert.mp hzIns with rfl | hz
      · rw [ite_eq_left rfl]
        refine ⟨?_, hcard⟩
        intro i hi
        obtain ⟨hne', hiN⟩ := Finset.mem_erase.mp (hS hi)
        refine Finset.mem_sdiff.mpr ⟨hiN, ?_⟩
        intro hiL
        exact (Finset.mem_insert.mp hiL).elim hne'
          (fun hi' => (Finset.mem_sdiff.mp (hL hi')).2 hi)
      · rw [ite_eq_right (hne z hz)]
        refine ⟨?_, (hF z hz).2⟩
        intro i hi
        obtain ⟨hiM, hiL⟩ := Finset.mem_sdiff.mp ((hF z hz).1 hi)
        obtain ⟨hne', hiN⟩ := Finset.mem_erase.mp (hMN hiM)
        exact Finset.mem_sdiff.mpr ⟨hiN, fun hi' => (Finset.mem_insert.mp hi').elim hne' hiL⟩
    · intro y hyIns z hzIns hyz
      dsimp only
      rcases Finset.mem_insert.mp hyIns with rfl | hy <;>
        rcases Finset.mem_insert.mp hzIns with rfl | hz
      · exact (hyz rfl).elim
      · rw [ite_eq_left rfl, ite_eq_right (hne z hz)]
        exact ⟨(haux z hz).1, .inl (haux z hz).2⟩
      · rw [ite_eq_right (hne y hy), ite_eq_left rfl]
        exact ⟨(haux y hy).1.symm, .inr (haux y hy).2⟩
      · rw [ite_eq_right (hne y hy), ite_eq_right (hne z hz)]
        exact hpairs y hy z hz hyz

#print axioms choose_leaders

end MovingCenters
end

noncomputable section
namespace MovingCenters

variable {X : Type*} [DecidableEq X] {D : Dist X} {M N C A₀ B₀ A B U O : Finset X}
  {q h : ℕ} {p : X → X} {b : ℝ}

omit [DecidableEq X] in
theorem Covers.fair (hc : Covers D M N C q b) (hq : 0 < q) :
    Fair D M N C q (b+1) := by
  intro y hy S hS hcard
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (D.d y)
    (Finset.card_pos.mp (hq.trans_le hcard))
  obtain ⟨c, hmem, hdist⟩ := hc y hy (D.d y i) (D.nonneg y i) S hS hcard hmax
  refine ⟨i, hi, c, hmem, (D.tri i y c).trans ?_⟩
  rw [D.symm y i] at hdist
  linarith

theorem blend_cover (ha : Covers D M N A q b) (hb : Covers D M N B q b)
    (hb0 : 0 ≤ b) (hp : Parents D A₀ B₀ p) (hu : U ⊆ B₀)
    (blend : Blend D A₀ A B U) (keep : Required B U p ⊆ C) :
    Covers D M N C q (3*b) := by
  intro y hy R hR S hS hcard hball
  obtain ⟨z, hz, dyz⟩ := hb y hy R hR S hS hcard hball
  by_cases hzu : z ∈ U
  · obtain ⟨a, haA, dya⟩ := ha y hy R hR S hS hcard hball
    by_cases ha₀ : a ∈ A₀
    · refine ⟨p z, keep (Finset.mem_union_right _ (Finset.mem_image_of_mem p hzu)), ?_⟩
      have hnear := (hp z (hu hzu)).2 a ha₀
      linarith only [D.tri y z (p z), hnear, D.tri z y a, D.symm z y, dyz, dya]
    · obtain hempty | ⟨f, hf⟩ := blend.2
      · simp [hempty] at hzu
      obtain ⟨hactive, hnear⟩ := hf.1 a (Finset.mem_sdiff.mpr ⟨haA, ha₀⟩)
      refine ⟨f a, keep (Finset.mem_union_left _ hactive), ?_⟩
      linarith only [D.tri y a (f a), hnear z hzu, D.tri a y z, D.symm a y, dyz, dya]
  · refine ⟨z, keep (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzu⟩)), ?_⟩
    linarith only [dyz, mul_nonneg hb0 hR]

private theorem two_omitted {S : Finset X} (hcard : h ≤ S.card)
    (hh : q ≤ h) (ho : O.Nonempty → q < h) (few : ¬ q ≤ (S \ O).card) :
    ∃ x ∈ S ∩ O, ∃ z ∈ S ∩ O, x ≠ z := by
  have hsum := Finset.card_sdiff_add_card_inter S O
  have hpos : 0 < (S ∩ O).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hlt := ho ⟨x, (Finset.mem_inter.mp hx).2⟩
  exact Finset.one_lt_card.mp (by omega)

theorem omit_cover (hc : Covers D M (N \ O) C q b) (hb0 : 0 ≤ b)
    (hh : q ≤ h) (ho : O.Nonempty → q < h)
    (pair : ∀ x ∈ O, ∀ z ∈ O, x ≠ z → ∃ w ∈ ({x,z} : Finset X),
      ∃ F : Finset X, F ⊆ N \ O ∧ q ≤ F.card ∧ ∀ i ∈ F, D.d w i ≤ D.d x z) :
    Covers D M N C h (3*b) := by
  intro y hy R hR S hS hcard hball
  by_cases enough : q ≤ (S \ O).card
  · have hsub : S \ O ⊆ N \ O := by
      intro i hi
      obtain ⟨his, hio⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨hS his, hio⟩
    obtain ⟨c, hmem, hdist⟩ := hc y hy R hR (S \ O) hsub enough
      (fun i hi => hball i (Finset.mem_sdiff.mp hi).1)
    refine ⟨c, hmem, ?_⟩
    linarith only [hdist, mul_nonneg hb0 hR]
  obtain ⟨x, hx, z, hz, hne⟩ := two_omitted hcard hh ho enough
  obtain ⟨hxs, hxo⟩ := Finset.mem_inter.mp hx
  obtain ⟨hzs, hzo⟩ := Finset.mem_inter.mp hz
  obtain ⟨w, hw, F, hF, hsize, hclose⟩ := pair x hxo z hzo hne
  have hws : w ∈ S := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hxs
    · exact hzs
  have hbig : ∀ i ∈ F, D.d y i ≤ 3 * R := by
    intro i hi
    linarith only [D.tri y w i, hball w hws, hclose i hi, D.tri x y z,
      D.symm x y, hball x hxs, hball z hzs]
  obtain ⟨c, hmem, hdist⟩ := hc y hy (3 * R) (by linarith) F hF hsize hbig
  exact ⟨c, hmem, by linarith only [hdist]⟩

#print axioms Covers.fair
#print axioms blend_cover
#print axioms omit_cover

end MovingCenters
end
