import ClusterKernel

/-! The labels are k disjoint triples and their 3k spokes sharing two coupons. -/
namespace Cluster
noncomputable section
open Finset
open scoped ENNReal

abbrev Point (k : ℕ) := Bool ⊕ (Fin k × Fin 3)
abbrev Label (k : ℕ) := Fin k × Option (Fin 3)
abbrev Region (k : ℕ) := Finset (Point k)
abbrev Law (k : ℕ) := Region k → ℝ

variable {k : ℕ}

def packet : Label k → Region k
  | (i, none) => {.inr (i,0), .inr (i,1), .inr (i,2)}
  | (i, some j) => {.inl false, .inl true, .inr (i,j)}

def renamed (σ : Equiv.Perm (Point k)) (l : Label k) := (packet l).map σ.toEmbedding

theorem number_of_coupons (k : ℕ) : Fintype.card (Point k) = 3*k+2 := by
  simp [Point, Fintype.card_sum, Fintype.card_prod]; omega

theorem packet_size (l : Label k) : (packet l).card = 3 := by
  rcases l with ⟨i, _|j⟩ <;> simp [packet]

theorem renamed_size (σ : Equiv.Perm (Point k)) (l : Label k) : (renamed σ l).card = 3 := by
  rw [renamed, card_map, packet_size]

theorem center_mem (a : Bool) (i : Fin k) (j : Fin 3) :
    Sum.inl a ∈ packet (i, some j) := by
  cases a <;> simp [packet]

theorem peripheral_mem (i h : Fin k) (j : Fin 3) :
    Sum.inr (i,j) ∈ packet (h, none) ↔ i = h := by
  have hall : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases hall j with rfl | rfl | rfl <;> simp [packet]

theorem packet_injective : Function.Injective (@packet k) := by
  rintro ⟨i, _|j⟩ ⟨h, _|l⟩ he
  · have hi : Sum.inr (i, (0:Fin 3)) ∈ packet (h, none) := by
      rw [← he, peripheral_mem]
    rw [(peripheral_mem _ _ _).mp hi]
  · have hi := center_mem false h l
    rw [← he] at hi
    simp [packet] at hi
  · have hi := center_mem false i j
    rw [he] at hi
    simp [packet] at hi
  · have hi : Sum.inr (i,j) ∈ packet (h, some l) := by
      rw [← he]
      simp [packet]
    simp [packet] at hi
    rw [hi.1, hi.2]

theorem renamed_injective (σ : Equiv.Perm (Point k)) : Function.Injective (renamed σ) :=
  (Finset.map_injective σ.toEmbedding).comp packet_injective

def weight (b : ℝ) (a : Fin k → ℝ) : Label k → ℝ
  | (_, none) => b
  | (i, some _) => a i

theorem weight_sum (b : ℝ) (a : Fin k → ℝ) :
    ∑ l, weight b a l = k*b + 3*∑ i, a i := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, weight, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, sum_add_distrib, ← mul_sum]

theorem weight_valid {b : ℝ} {a : Fin k → ℝ} (hb : 0 ≤ b) (ha : ∀ i, 0 ≤ a i)
    (he : k*b + 3*∑ i, a i = 1) : Valid (weight b a) := by
  refine ⟨?_, (weight_sum b a).trans he⟩
  rintro ⟨i, _|j⟩
  · exact hb
  · exact ha i

def anchors (i : Fin k) : Finset (Label k) := {(i,none)}
def spoke (i : Fin k) (j : Fin 3) : Finset (Label k) := {(i,some j)}
def representatives (i : Fin k) : Finset (Label k) := {(i,none), (i,some 0)}
def rays (k : ℕ) : Finset (Label k) := univ.filter (fun l => l.2 ≠ none)

theorem rays_mass (b : ℝ) (a : Fin k → ℝ) :
    ∑ l ∈ rays k, weight b a l = 3 * ∑ i, a i := by
  rw [rays, sum_filter, Fintype.sum_prod_type]
  simp [Fintype.sum_option, weight, mul_sum]

theorem rays_unseen (R : Finset (Label k)) : rays k ⊆ R ↔ ∀ i j, (i,some j) ∈ R := by
  constructor
  · exact fun h i j => h (by simp [rays])
  · intro h
    rintro ⟨i,_|j⟩ h'
    · simp [rays] at h'
    · exact h i j

theorem disjoint_anchors (i j : Fin k) (h : i ≠ j) : Disjoint (anchors i) (anchors j) := by
  simp [anchors, h]

theorem disjoint_spokes (i : Fin k) (j l : Fin 3) (h : j ≠ l) :
    Disjoint (spoke i j) (spoke i l) := by
  simp [spoke, h]

theorem disjoint_representatives (i j : Fin k) (h : i ≠ j) :
    Disjoint (representatives i) (representatives j) := by
  simp [representatives, Ne.symm h]

/-- This test uses the actual set of triples and detects an uncovered coupon. -/
def leftOver (D : Label k → Region k) (R : Finset (Label k)) : Region k :=
  univ.filter fun c => ∀ l, c ∈ D l → l ∈ R

theorem leftOver_erase (D : Label k → Region k) (R : Finset (Label k)) (l : Label k) :
    leftOver D (R.erase l) = leftOver D R \ D l := by
  ext c
  simp only [leftOver, mem_filter, mem_univ, true_and, mem_sdiff, mem_erase]
  constructor
  · intro h
    exact ⟨fun j hj => (h j hj).2, fun he => (h l he).1 rfl⟩
  · rintro ⟨h, hn⟩ j hj
    exact ⟨fun e => hn (e ▸ hj), h j hj⟩

theorem leftOver_univ (D : Label k → Region k) : leftOver D univ = univ := by
  ext
  simp [leftOver]

def Done (R : Finset (Label k)) : Prop :=
  (∃ i j, (i,some j) ∉ R) ∧ ∀ i, (i,none) ∉ R ∨ ∀ j, (i,some j) ∉ R

theorem done_iff (R : Finset (Label k)) : leftOver packet R = ∅ ↔ Done R := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro hn
    constructor
    · by_contra! h
      apply hn (.inl false)
      simp only [leftOver, mem_filter, mem_univ, true_and]
      rintro ⟨i,_|j⟩ hi
      · simp [packet] at hi
      · exact h i j
    · intro i
      by_cases ha : (i,none) ∈ R
      · right
        intro j hs
        apply hn (.inr (i,j))
        simp only [leftOver, mem_filter, mem_univ, true_and]
        rintro ⟨h,_|l⟩ hi
        · rw [peripheral_mem] at hi
          exact hi ▸ ha
        · simp [packet] at hi
          rw [← hi.1, ← hi.2]
          exact hs
      · exact .inl ha
  · rintro ⟨⟨i,j,h⟩,ha⟩ c hc
    simp only [leftOver, mem_filter, mem_univ, true_and] at hc
    rcases c with a | ⟨t,l⟩
    · exact h (hc _ (center_mem a i j))
    · rcases ha t with ht | ht
      · exact ht (hc (t,none) ((peripheral_mem _ _ _).mpr rfl))
      · exact ht l (hc (t,some l) (by simp [packet]))

theorem leftOver_rename (σ : Equiv.Perm (Point k)) (R : Finset (Label k)) :
    leftOver (renamed σ) R = (leftOver packet R).map σ.toEmbedding := by
  ext c
  obtain ⟨x,rfl⟩ := σ.surjective c
  simp [leftOver, renamed]

def incomplete (k : ℕ) : Reward (Label k) := fun R => if leftOver packet R = ∅ then 0 else 1

theorem incomplete_zero {R : Finset (Label k)} (h : Done R) : incomplete k R = 0 :=
  ite_eq_left ((done_iff R).mpr h)

theorem incomplete_one {R : Finset (Label k)} (h : ¬ Done R) : incomplete k R = 1 :=
  ite_eq_right (mt (done_iff R).mp h)

theorem incomplete_nonneg (k : ℕ) (R : Finset (Label k)) : 0 ≤ incomplete k R := by
  unfold incomplete
  split <;> norm_num

end
end Cluster

/-! Probability laws on three-element subsets and their literal draw-by-draw recursion. -/
namespace Cluster
noncomputable section
open Finset
open scoped ENNReal

variable {k : ℕ}

def IsTripleLaw (μ : Law k) : Prop :=
  (∀ A, 0 ≤ μ A) ∧ (∑ A, μ A) = 1 ∧ (∀ A, A.card ≠ 3 → μ A = 0)

def draw (μ : Law k) : ℕ → Region k → ℝ
  | 0 => fun S => if S = ∅ then 0 else 1
  | n+1 => fun S => ∑ A, μ A * draw μ n (S \ A)

def expectedDraws (μ : Law k) : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (draw μ n univ)

def Minimum (μ : Law k) : Prop :=
  IsTripleLaw μ ∧ ∀ ν : Law k, IsTripleLaw ν → expectedDraws μ ≤ expectedDraws ν

def law (p : Label k → ℝ) (D : Label k → Region k) (S : Region k) : ℝ :=
  ∑ i, if D i = S then p i else 0

theorem law_mass (p : Label k → ℝ) {D : Label k → Region k} (hd : Function.Injective D)
    (i : Label k) : law p D (D i) = p i := by
  simp [law, hd.eq_iff]

theorem law_zero (p : Label k → ℝ) (D : Label k → Region k) (A : Region k) (h : ∀ i, D i ≠ A) :
    law p D A = 0 := sum_eq_zero fun i _ => ite_eq_right (h i)

theorem law_valid {p : Label k → ℝ} (hp : Valid p) {D : Label k → Region k}
    (hD : ∀ i, (D i).card = 3) : IsTripleLaw (law p D) := by
  refine ⟨fun A => ?_, ?_, fun A h => ?_⟩
  · unfold law
    refine sum_nonneg fun i _ => ?_
    split
    · exact hp.1 i
    · exact le_rfl
  · unfold law
    rw [sum_comm]
    simpa using hp.2
  · exact law_zero p D A fun i e => h (e ▸ hD i)

theorem law_draw (p : Label k → ℝ) (D : Label k → Region k) (n : ℕ) (R : Finset (Label k)) :
    draw (law p D) n (leftOver D R) =
      run p n (fun s => if leftOver D s = ∅ then 0 else 1) R := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [draw, run]
    simp only [law, sum_mul, ite_mul, zero_mul, ← ih, leftOver_erase]
    rw [sum_comm]
    simp

theorem literal_expectation (p : Label k → ℝ) :
    expectedDraws (law p packet) = total p (incomplete k) := by
  have he (n : ℕ) := law_draw p packet n univ
  simp only [leftOver_univ] at he
  simp only [expectedDraws, total, score, he]
  rfl

theorem relabeled_expectation (p : Label k → ℝ) (σ : Equiv.Perm (Point k)) :
    expectedDraws (law p (renamed σ)) = total p (incomplete k) := by
  have he (n : ℕ) := law_draw p (renamed σ) n univ
  simp only [leftOver_univ, leftOver_rename, map_eq_empty] at he
  simp only [expectedDraws, total, score, he]
  rfl

def schilling (k : ℕ) (α : ℝ) (σ : Equiv.Perm (Point k)) : Law k :=
  law (weight ((1-3*k*α)/k) (fun _ => α)) (renamed σ)

theorem schilling_valid (hk : 0 < k) (α : ℝ) (σ : Equiv.Perm (Point k)) :
    IsTripleLaw (schilling k α σ) ↔ 0 ≤ α ∧ 3*k*α ≤ 1 := by
  let i : Fin k := ⟨0,hk⟩
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  constructor
  · intro h
    have ha := h.1 (renamed σ (i,some 0))
    have hb := h.1 (renamed σ (i,none))
    rw [schilling, law_mass _ (renamed_injective σ)] at ha hb
    change 0 ≤ α at ha
    change 0 ≤ (1-3*k*α)/k at hb
    rw [le_div_iff₀ hkp, zero_mul] at hb
    exact ⟨ha, sub_nonneg.mp hb⟩
  · rintro ⟨ha,hu⟩
    apply law_valid _ (renamed_size σ)
    apply weight_valid (div_nonneg (sub_nonneg.mpr hu) hkp.le) (fun _ => ha)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hkp.ne']
    ring

end
end Cluster

/-! Pointwise bounds on the failure event. -/
namespace Cluster
noncomputable section
open Finset
open scoped ENNReal

variable {k : ℕ}

def base (k : ℕ) : Reward (Label k) := miss anchors univ + gate (rays k) anchors univ
def saving (i : Fin k) : Reward (Label k) := gate (anchors i) (spoke i) univ

theorem base_zero {R : Finset (Label k)} (ha : ∀ i, (i,none) ∉ R)
    (hs : ∃ i j, (i,some j) ∉ R) : base k R = 0 := by
  obtain ⟨i,j,hij⟩ := hs
  have hn : ¬ rays k ⊆ R := fun h => hij ((rays_unseen R).mp h i j)
  simp [base, miss, gate, anchors, ha, hn]

theorem base_one {R : Finset (Label k)} {i : Fin k} (h : (i,none) ∈ R) : base k R = 1 := by
  have he : ∃ j ∈ (univ : Finset (Fin k)), anchors j ⊆ R :=
    ⟨i,mem_univ _,singleton_subset_iff.mpr h⟩
  have hn : ¬ ∀ j ∈ (univ : Finset (Fin k)), ¬ anchors j ⊆ R :=
    fun e => e i (mem_univ _) (singleton_subset_iff.mpr h)
  simp only [base, Pi.add_apply, miss, gate, he, hn, and_false, ite_true, ite_false, add_zero]

theorem base_eq_fail {R : Finset (Label k)} (h : ¬ Done R) : base k R = 1 := by
  by_cases he : ∃ i, (i,none) ∈ R
  · obtain ⟨i, hi⟩ := he
    exact base_one hi
  have ha : ∀ i, (i,none) ∉ R := fun i hi => he ⟨i,hi⟩
  have hs : rays k ⊆ R := (rays_unseen R).mpr (by
    intro i j
    by_contra hn
    exact h ⟨⟨i,j,hn⟩,fun l => Or.inl (ha l)⟩)
  simp [base, miss, gate, anchors, ha, hs]

theorem base_le (R : Finset (Label k)) :
    (base k - ∑ i : Fin k, saving i) R ≤ incomplete k R := by
  have hp : ∀ i : Fin k, 0 ≤ saving i R := fun i => gate_nonneg _ _ _ _
  have hsum := sum_nonneg (s := univ) (fun i _ => hp i)
  rw [Pi.sub_apply, Finset.sum_apply]
  by_cases hd : Done R
  · rw [incomplete_zero hd]
    by_cases he : ∃ i, (i,none) ∈ R
    · obtain ⟨i,hi⟩ := he
      have hi' : saving i R = 1 := by
        have hall := (hd.2 i).resolve_left (not_not.mpr hi)
        simp [saving, gate, anchors, spoke, hi, hall]
      rw [base_one hi]
      have he' : saving i R ≤ ∑ j, saving j R :=
        single_le_sum (fun j _ => hp j) (mem_univ i)
      linarith only [hi',he']
    · rw [base_zero (fun i hi => he ⟨i,hi⟩) hd.1]
      linarith
  · rw [base_eq_fail hd, incomplete_one hd]
    linarith

theorem representative_le (R : Finset (Label k)) : miss representatives univ R ≤ incomplete k R := by
  by_cases hd : Done R
  · have hn : ¬ ∃ i ∈ (univ : Finset (Fin k)), representatives i ⊆ R := by
      rintro ⟨i,_,he⟩
      rcases hd.2 i with h|h
      · exact h (he (by simp [representatives]))
      · exact h 0 (he (by simp [representatives]))
    rw [miss, ite_eq_right hn, incomplete_zero hd]
  rw [incomplete_one hd, miss]
  split <;> norm_num

theorem ray_le (R : Finset (Label k)) : avoid (rays k) R ≤ incomplete k R := by
  by_cases h : rays k ⊆ R
  · have hn : ¬ Done R := by
      rintro ⟨⟨i,j,hij⟩,_⟩
      exact hij ((rays_unseen R).mp h i j)
    rw [incomplete_one hn, avoid, ite_eq_left h]
  · rw [avoid, ite_eq_right h]
    exact incomplete_nonneg k R

/-- Sum over times when the distinguished anchor is still missing,
all other anchors have arrived, and each indicated spoke has been hit. -/
def marked (i : Fin k) (F : Finset (Label k)) (s : Finset (Fin 3)) : Reward (Label k) :=
  fun R => if ∀ j ∈ s, (i,some j) ∉ R then gate F anchors (univ.erase i) R else 0

def bonus (i : Fin k) : Reward (Label k) := marked i (anchors i) univ

theorem bonus_upper (i : Fin k) (R : Finset (Label k)) :
    incomplete k R ≤ (base k - bonus i) R := by
  rw [Pi.sub_apply]
  by_cases hb : (i,none) ∈ R ∧ (∀ h, h ≠ i → (h,none) ∉ R) ∧ ∀ j, (i,some j) ∉ R
  · obtain ⟨hi,ho,hs⟩ := hb
    have hd : Done R := by
      refine ⟨⟨i,0,hs 0⟩, ?_⟩
      intro h
      by_cases he : h = i
      · exact Or.inr (he.symm ▸ hs)
      · exact Or.inl (ho h he)
    have hbo : bonus i R = 1 := by
      simp [bonus, marked, gate, anchors, hi, hs]
      exact ho
    rw [hbo, incomplete_zero hd, base_one hi, sub_self]
  · have hbo : bonus i R = 0 := by
      unfold bonus marked
      split
      next h =>
        have hn : ¬ (anchors i ⊆ R ∧ ∀ j ∈ univ.erase i, ¬ anchors j ⊆ R) := by
          rintro ⟨hi,ho⟩
          exact hb ⟨singleton_subset_iff.mp hi, fun t ht ht' =>
            ho t (mem_erase.mpr ⟨ht,mem_univ _⟩) (singleton_subset_iff.mpr ht'),
            fun j => h j (mem_univ _)⟩
        exact ite_eq_right hn
      next => rfl
    rw [hbo, sub_zero]
    by_cases hd : Done R
    · rw [incomplete_zero hd, base, Pi.add_apply]
      refine add_nonneg ?_ (gate_nonneg _ _ _ _)
      unfold miss
      split <;> norm_num
    · rw [incomplete_one hd, base_eq_fail hd]

variable {b a : ℝ} {w : Fin k → ℝ}

theorem base_cost (hp : Valid (weight b w)) (hb : 0 < b) {q : ℝ}
    (hq : 0 < q) (he : 3 * ∑ i, w i = q) :
    Cost (weight b w) (base k) (H k / b + delay q b k) := by
  have hm : ∀ i ∈ (univ : Finset (Fin k)), ∑ l ∈ anchors i, weight b w l = b :=
    fun i _ => by simp [anchors, weight]
  have hd : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ (univ : Finset (Fin k)),
      i ≠ j → Disjoint (anchors i) (anchors j) := fun i _ j _ => disjoint_anchors i j
  have he' := (rays_mass b w).trans he
  have h := gate_cost hp hb.le univ hm hd (rays k) (he'.symm ▸ hq)
    (fun i _ => by simp [anchors, rays])
  rw [he', card_univ, Fintype.card_fin] at h
  apply Cost.add _ h
  simpa only [card_univ, Fintype.card_fin] using miss_cost hp hb univ hm hd

theorem saving_cost (hp : Valid (weight b (fun _ : Fin k => a))) (hb : 0 < b) (ha : 0 ≤ a) :
    Cost (weight b (fun _ : Fin k => a)) (∑ i : Fin k, saving i) (k * delay b a 3) := by
  have h (i : Fin k) : Cost (weight b (fun _ : Fin k => a)) (saving i) (delay b a 3) := by
    have hm : ∀ j ∈ (univ : Finset (Fin 3)), ∑ l ∈ spoke i j, weight b (fun _ => a) l = a :=
      fun j _ => by simp [spoke, weight]
    have h' := gate_cost hp ha univ hm (fun j _ l _ => disjoint_spokes i j l)
      (anchors i) (by simpa [anchors, weight] using hb) (fun j _ => by simp [anchors, spoke])
    simpa [saving, anchors, weight] using h'
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Cost.sum univ saving (fun _ : Fin k => delay b a 3) (fun i _ => h i)

theorem representative_cost (hp : Valid (weight b (fun _ : Fin k => a))) (hc : 0 < b+a) :
    Cost (weight b (fun _ : Fin k => a)) (miss representatives univ) (H k / (b+a)) := by
  have hm : ∀ i ∈ (univ : Finset (Fin k)), ∑ l ∈ representatives i, weight b (fun _ => a) l = b+a :=
    fun i _ => by simp [representatives, weight]
  simpa only [card_univ, Fintype.card_fin] using miss_cost hp hc univ hm
    (fun i _ j _ => disjoint_representatives i j)

theorem zero_spokes (hp : Valid (weight b w)) (he : 3 * ∑ i, w i = 0) :
    total (weight b w) (incomplete k) = ∞ := by
  apply top_unique
  rw [← avoid_infinite hp (rays k) ((rays_mass b w).trans he)]
  exact ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (run_mono hp ray_le n univ)

end
end Cluster
