import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Universal thresholds for committee stability

The integer thresholds are a = ceil(n p) and b = ceil(k r).
Numbering the voters and candidates in their respective orders permits
one pivot argument for single-peaked and single-crossing profiles.
-/
namespace StableThreshold
open Finset

variable {n m a b k : ℕ}

abbrev Profile (n m : ℕ) := Fin n → Fin m → ℕ

def Strict (p : Profile n m) : Prop := ∀ i, Function.Injective (p i)

def Peaked (p : Profile n m) : Prop :=
  ∀ i x y z, x ≤ y → y ≤ z → p i y ≤ max (p i x) (p i z)

def Crossing (p : Profile n m) : Prop :=
  ∀ x y i j l, i ≤ j → j ≤ l → p i x < p i y → p l x < p l y → p j x < p j y

/-- The test ranges over every committee subset of size strictly larger
than the committee size minus the required number of defenders. -/
def Stable (p : Profile n m) (a b : ℕ) (W : Finset (Fin m)) : Prop :=
  ∀ c ∉ W, ∀ S : Finset (Fin n), a ≤ S.card →
    ∀ D ⊆ W, W.card < D.card + b → ∃ i ∈ S, ∃ d ∈ D, p i d < p i c

def Universal (D : Profile n m → Prop) (k a b : ℕ) : Prop :=
  ∀ p, Strict p → D p → ∃ W : Finset (Fin m), W.card = k ∧ Stable p a b W

/-- A voter set of size at least a straddles a selected key, with
multiplicities allowed among the keys. -/
theorem pivots {X : Type*} [LinearOrder X] (f : Fin n → X) (ha : 0 < a)
    (U : Finset (Fin n)) :
    ∃ P ⊆ U, P.card * a ≤ U.card ∧ ∀ S ⊆ U, a ≤ S.card →
      ∃ v ∈ P, ∃ i ∈ S, ∃ j ∈ S, f i ≤ f v ∧ f v ≤ f j := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : a ≤ U.card
    · let L := fun t => U.filter (fun i => f i ≤ f t)
      let H := U.filter (fun t => a ≤ (L t).card)
      have hh : H.Nonempty := by
        obtain ⟨v, hv, hmax⟩ := exists_max_image U f (card_pos.mp (ha.trans_le h))
        exact ⟨v, mem_filter.mpr ⟨hv, h.trans (card_le_card
          (fun i hi => mem_filter.mpr ⟨hi, hmax i hi⟩))⟩⟩
      obtain ⟨t, ht, htmin⟩ := exists_min_image H f hh
      obtain ⟨tu, tl⟩ := mem_filter.mp ht
      let R := U \ L t
      have sub : R ⊆ U := sdiff_subset
      have count : R.card + (L t).card = U.card :=
        card_sdiff_add_card_eq_card (filter_subset _ _)
      have proper : R ⊂ U := ⟨sub, fun he => by have := card_le_card he; omega⟩
      obtain ⟨P, hp, size, hit⟩ := ih R proper
      refine ⟨insert t P, insert_subset tu (hp.trans sub), ?_, ?_⟩
      · have hu := Nat.mul_le_mul_right a (card_insert_le t P)
        rw [Nat.succ_mul] at hu
        omega
      intro S su hs
      by_cases sr : S ⊆ R
      · obtain ⟨v, hv, hj⟩ := hit S sr hs
        exact ⟨v, mem_insert_of_mem hv, hj⟩
      obtain ⟨i, hi, hir⟩ := not_subset.mp sr
      have hil : i ∈ L t := by
        by_contra hn
        exact hir (mem_sdiff.mpr ⟨su hi, hn⟩)
      obtain ⟨j, hj, jmax⟩ := exists_max_image S f (card_pos.mp (ha.trans_le hs))
      have jh : j ∈ H := mem_filter.mpr ⟨su hj, hs.trans (card_le_card
        (fun z hz => mem_filter.mpr ⟨su hz, jmax z hz⟩))⟩
      exact ⟨t, mem_insert_self _ _, i, hi, j, hj, (mem_filter.mp hil).2, htmin j jh⟩
    · exact ⟨∅, empty_subset _, by simp, fun _ su hs => (h (hs.trans (card_le_card su))).elim⟩

/-- On any remaining set, spend at most floor(n/a) seats to obtain one defender. -/
def Round (p : Profile n m) (a : ℕ) : Prop :=
  ∀ R : Finset (Fin m), R.Nonempty → ∃ T ⊆ R, T.card ≤ n / a ∧
    ∀ c ∈ R, c ∉ T → ∀ S : Finset (Fin n), a ≤ S.card →
      ∃ i ∈ S, ∃ d ∈ T, p i d < p i c

theorem one_round {p : Profile n m} (strict : Strict p)
    (domain : Peaked p ∨ Crossing p) (ha : 0 < a) : Round p a := by
  classical
  intro R hr
  choose best mem best_le using fun i => exists_min_image R (p i) hr
  let f : Fin n → ℕ := fun i => if Peaked p then (best i).val else i.val
  obtain ⟨P, _, hp, hit⟩ := pivots f ha univ
  refine ⟨P.image best, image_subset_iff.mpr (fun v _ => mem v), ?_, ?_⟩
  · rw [card_fin] at hp
    exact card_image_le.trans ((Nat.le_div_iff_mul_le ha).mpr hp)
  intro c hc out S hs
  obtain ⟨v, hv, i, hi, j, hj, il, lj⟩ := hit S (subset_univ _) hs
  have win : best v ∈ P.image best := mem_image_of_mem best hv
  have ne : best v ≠ c := by rintro rfl; exact out win
  have diff (u) : p u (best v) ≠ p u c := fun e => ne (strict u e)
  by_cases sp : Peaked p
  · have l : best i ≤ best v := by simpa only [f, ite_eq_left sp, Fin.le_def] using il
    have r : best v ≤ best j := by simpa only [f, ite_eq_left sp, Fin.le_def] using lj
    rcases le_total (best v) c with h|h
    · refine ⟨i, hi, best v, win, lt_of_le_of_ne ?_ (diff i)⟩
      exact (sp i _ _ _ l h).trans (max_le (best_le i c hc) le_rfl)
    · refine ⟨j, hj, best v, win, lt_of_le_of_ne ?_ (diff j)⟩
      exact (sp j _ _ _ h r).trans (max_le le_rfl (best_le j c hc))
  · have sc := domain.resolve_left sp
    have l : i ≤ v := by simpa only [f, ite_eq_right sp, Fin.le_def] using il
    have r : v ≤ j := by simpa only [f, ite_eq_right sp, Fin.le_def] using lj
    by_cases h : p i (best v) < p i c
    · exact ⟨i, hi, best v, win, h⟩
    refine ⟨j, hj, best v, win, ?_⟩
    by_contra bad
    exact (not_lt_of_ge (best_le v c hc)) (sc c (best v) i v j l r
      (lt_of_le_of_ne (le_of_not_gt h) (diff i).symm)
      (lt_of_le_of_ne (le_of_not_gt bad) (diff j).symm))

def Defended (p : Profile n m) (a b : ℕ) (W : Finset (Fin m)) : Prop :=
  ∀ c ∉ W, ∀ S : Finset (Fin n), a ≤ S.card →
    ∃ T ⊆ W, b ≤ T.card ∧ ∀ t ∈ T, ∃ i ∈ S, p i t < p i c

variable {p : Profile n m}

theorem repeat_rounds (h : Round p a) (b : ℕ) :
    ∃ W : Finset (Fin m), W.card ≤ b * (n / a) ∧ Defended p a b W := by
  induction b with
  | zero =>
    refine ⟨∅, by simp, fun _ _ _ _ => ⟨∅, empty_subset _, Nat.zero_le _, ?_⟩⟩
    simp
  | succ b ih =>
    obtain ⟨W, size, hd⟩ := ih
    by_cases hw : W = univ
    · refine ⟨W, ?_, fun c hc => ?_⟩
      · rw [Nat.succ_mul]
        exact size.trans (Nat.le_add_right _ _)
      · exact (hc (hw.symm ▸ mem_univ c)).elim
    have hr : (univ \ W).Nonempty := sdiff_nonempty.mpr (fun g => hw
      (Subset.antisymm (subset_univ _) g))
    obtain ⟨U, hu, bound, hit⟩ := h _ hr
    refine ⟨W ∪ U, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add size bound)
    intro c hc S hs
    have cw : c ∉ W := fun g => hc (mem_union_left _ g)
    have cu : c ∉ U := fun g => hc (mem_union_right _ g)
    obtain ⟨T, tw, tb, protect⟩ := hd c cw S hs
    obtain ⟨i, hi, d, du, win⟩ := hit c (mem_sdiff.mpr ⟨mem_univ _, cw⟩) cu S hs
    have dw := (mem_sdiff.mp (hu du)).2
    refine ⟨insert d T, insert_subset (mem_union_right _ du)
      (tw.trans subset_union_left), ?_, ?_⟩
    · rw [card_insert_of_notMem (show d ∉ T from fun g => dw (tw g))]
      omega
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨i, hi, win⟩
    · exact protect t ht

theorem fill (ha : 0 < a) (strict : Strict p) (domain : Peaked p ∨ Crossing p)
    (fits : b * (n / a) ≤ k) (km : k ≤ m) :
    ∃ W : Finset (Fin m), W.card = k ∧ Stable p a b W := by
  obtain ⟨U, bound, h⟩ := repeat_rounds (one_round strict domain ha) b
  obtain ⟨W, uw, _, size⟩ := exists_subsuperset_card_eq (subset_univ U) (bound.trans fits)
    (show k ≤ (univ : Finset (Fin m)).card by simpa using km)
  refine ⟨W, size, ?_⟩
  intro c hc S hs D dw hd
  obtain ⟨T, tu, tb, ht⟩ := h c (fun g => hc (uw g)) S hs
  have hh : (D ∩ T).Nonempty := by
    by_contra hn
    have dis : Disjoint D T := disjoint_left.mpr fun x hx tx => hn ⟨x, mem_inter.mpr ⟨hx, tx⟩⟩
    have := card_le_card (union_subset dw (tu.trans uw))
    rw [card_union_of_disjoint dis] at this
    omega
  obtain ⟨d, dd⟩ := hh
  obtain ⟨i, hi, win⟩ := ht d (mem_inter.mp dd).2
  exact ⟨i, hi, d, (mem_inter.mp dd).1, win⟩

/-- Starting at t, list the candidates at or to its right in increasing order,
then those to its left in decreasing order. -/
def score (t : ℕ) (x : Fin m) : ℕ :=
  if t ≤ x.val then x.val else 2*m - x.val

def blocks (n m a b : ℕ) : Profile n m :=
  fun i => score (i.val / a * b)

theorem blocks_strict (n m a b : ℕ) : Strict (blocks n m a b) := by
  intro i x y h
  apply Fin.ext
  simp only [blocks, score] at h
  split at h <;> split at h <;> omega

theorem blocks_peaked (n m a b : ℕ) : Peaked (blocks n m a b) := by
  intro i x y z h g
  simp only [blocks, score, Fin.le_def] at *
  split <;> split <;> split <;> omega

private theorem order_pair {x y : Fin m} (xy : x.val < y.val) (t : ℕ) :
    score t x < score t y ↔ t ≤ x.val := by
  unfold score
  split <;> split <;> omega

theorem blocks_crossing (n m a b : ℕ) : Crossing (blocks n m a b) := by
  intro x y i j l ij jl hi hl
  unfold blocks at *
  have up : i.val / a * b ≤ j.val / a * b :=
    Nat.mul_le_mul_right b (Nat.div_le_div_right ij)
  have next : j.val / a * b ≤ l.val / a * b :=
    Nat.mul_le_mul_right b (Nat.div_le_div_right jl)
  rcases lt_trichotomy x.val y.val with xy|e|yx
  · exact (order_pair xy _).mpr (next.trans ((order_pair xy _).mp hl))
  · have eq := Fin.ext e
    subst y
    exact (lt_irrefl _ hi).elim
  have ne : score (j.val / a * b) x ≠ score (j.val / a * b) y :=
    fun eq => (ne_of_gt yx) (congrArg Fin.val (blocks_strict n m a b j eq))
  have hn : ¬ score (j.val / a * b) y < score (j.val / a * b) x := by
    intro rev
    exact (not_lt_of_ge hi.le) ((order_pair yx _).mpr (up.trans ((order_pair yx _).mp rev)))
  exact lt_of_le_of_ne (le_of_not_gt hn) ne

private theorem missed {W : Finset (Fin m)} (size : W.card = k) (km : k < m) :
    ∃ c : Fin m, c.val ≤ k ∧ c ∉ W := by
  by_contra no
  let f : Fin (k+1) → Fin m := fun i => ⟨i.val, by omega⟩
  have sub : ∀ i : Fin (k+1), f i ∈ W := fun i =>
    Classical.byContradiction fun hn => no ⟨f i, show i.val ≤ k by omega, hn⟩
  have le := card_le_card_of_injOn (s := univ) (t := W) f (fun i _ => sub i)
    (fun _ _ _ _ h => Fin.ext (congrArg (fun y : Fin m => y.val) h))
  rw [card_fin, size] at le
  omega

private theorem group_size {j : ℕ} (ha : 0 < a) (hj : j < n / a) :
    a ≤ ((univ : Finset (Fin n)).filter fun i => i.val / a = j).card := by
  have room : (j+1)*a ≤ n := (Nat.le_div_iff_mul_le ha).mp hj
  rw [Nat.succ_mul] at room
  let f : Fin a → Fin n := fun i => ⟨j*a+i.val, by omega⟩
  have value (i : Fin a) : (f i).val / a = j := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul ha, Nat.succ_mul]
      dsimp [f]
      omega
    · exact (Nat.le_div_iff_mul_le ha).mpr (Nat.le_add_right _ _)
  have inj : Function.Injective f := by
    intro x y eq
    have := congrArg Fin.val eq
    dsimp [f] at this
    exact Fin.ext (Nat.add_left_cancel this)
  refine le_trans (card_fin a).symm.le ?_
  exact card_le_card_of_injOn f (fun i _ => mem_filter.mpr ⟨mem_univ _, value i⟩) inj.injOn

/-- If there are not enough seats, each of the first k+1 candidates lies
among the first b names of an entire group of a identical voters. -/
theorem obstruction (ha : 0 < a) (hb : 0 < b) (km : k < m) (bad : k < b * (n / a))
    (W : Finset (Fin m)) (size : W.card = k) : ¬ Stable (blocks n m a b) a b W := by
  intro h
  obtain ⟨c, ck, out⟩ := missed size km
  let j := c.val / b
  have hj : j < n / a := (Nat.div_lt_iff_lt_mul hb).mpr
    ((ck.trans_lt bad).trans_eq (Nat.mul_comm _ _))
  have lo : j*b ≤ c.val := Nat.div_mul_le_self _ _
  have hi : c.val < j*b+b := by
    have step : c.val / b < j+1 := Nat.lt_succ_self _
    rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul] at step
    exact step
  let F := W.filter (fun t => score (j*b) t < score (j*b) c)
  have box (t : Fin m) (ht : t ∈ F) : j*b ≤ t.val ∧ t.val < c.val := by
    have less := (mem_filter.mp ht).2
    simp only [score, ite_eq_left lo] at less
    split at less <;> omega
  have few : F.card ≤ c.val - j*b := by
    have maps : Set.MapsTo (fun t : Fin m => t.val - j*b) (F : Set (Fin m))
        (range (c.val - j*b) : Finset ℕ) := by
      intro x hx
      have := box x hx
      exact mem_range.mpr (show x.val - j*b < c.val - j*b by omega)
    have inj : (F : Set (Fin m)).InjOn (fun t : Fin m => t.val - j*b) := by
      intro x hx y hy eq
      have := box x hx
      have := box y hy
      dsimp at eq
      apply Fin.ext
      omega
    simpa only [card_range] using card_le_card_of_injOn _ maps inj
  have wide : W.card < (W \ F).card + b := by
    have := card_sdiff_add_card_eq_card (show F ⊆ W from filter_subset _ _)
    omega
  obtain ⟨i, hi', d, hd, win⟩ := h c out _ (group_size ha hj) (W \ F) sdiff_subset wide
  unfold blocks at win
  rw [(mem_filter.mp hi').2] at win
  exact (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨(mem_sdiff.mp hd).1, win⟩)

theorem threshold {D : Profile n m → Prop}
    (restricted : ∀ p, D p → Peaked p ∨ Crossing p)
    (example_in : D (blocks n m a b)) (ha : 0 < a) (hb : 0 < b) (km : k ≤ m) :
    Universal D k a b ↔ k = m ∨ b * (n / a) ≤ k := by
  constructor
  · intro h
    by_cases eq : k = m
    · exact Or.inl eq
    right
    by_contra bad
    obtain ⟨W, size, ok⟩ := h _ (blocks_strict _ _ _ _) example_in
    exact obstruction ha hb (lt_of_le_of_ne km eq) (lt_of_not_ge bad) W size ok
  · rintro (rfl|fits) p hp hd
    · exact ⟨univ, card_fin _, fun c hc => (hc (mem_univ c)).elim⟩
    · exact fill ha hp (restricted p hd) fits km

theorem peaked_threshold (ha : 0 < a) (hb : 0 < b) (km : k ≤ m) :
    Universal (@Peaked n m) k a b ↔ k = m ∨ b * (n / a) ≤ k :=
  threshold (fun _ h => Or.inl h) (blocks_peaked _ _ _ _) ha hb km

theorem crossing_threshold (ha : 0 < a) (hb : 0 < b) (km : k ≤ m) :
    Universal (@Crossing n m) k a b ↔ k = m ∨ b * (n / a) ≤ k :=
  threshold (fun _ h => Or.inr h) (blocks_crossing _ _ _ _) ha hb km

theorem joint_threshold (ha : 0 < a) (hb : 0 < b) (km : k ≤ m) :
    Universal (fun p : Profile n m => Peaked p ∧ Crossing p) k a b ↔
      k = m ∨ b * (n / a) ≤ k :=
  threshold (fun _ h => Or.inl h.1) ⟨blocks_peaked _ _ _ _, blocks_crossing _ _ _ _⟩ ha hb km

end StableThreshold

#print axioms StableThreshold.Profile
#print axioms StableThreshold.Strict
#print axioms StableThreshold.Peaked
#print axioms StableThreshold.Crossing
#print axioms StableThreshold.Stable
#print axioms StableThreshold.Universal
#print axioms StableThreshold.pivots
#print axioms StableThreshold.Round
#print axioms StableThreshold.one_round
#print axioms StableThreshold.Defended
#print axioms StableThreshold.repeat_rounds
#print axioms StableThreshold.fill
#print axioms StableThreshold.score
#print axioms StableThreshold.blocks
#print axioms StableThreshold.blocks_strict
#print axioms StableThreshold.blocks_peaked
#print axioms StableThreshold.blocks_crossing
#print axioms StableThreshold.obstruction
#print axioms StableThreshold.threshold
#print axioms StableThreshold.peaked_threshold
#print axioms StableThreshold.crossing_threshold
#print axioms StableThreshold.joint_threshold
