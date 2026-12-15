import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! An obstruction to mixing a special good with any other good.
A second agent restricts a split of the old goods to two assigned bundles. -/

noncomputable section
namespace PmmsLift
open Finset
variable {G I : Type*} [DecidableEq G]
variable {O X Y P : Finset G} {w v : G → ℝ} {q α b L t H : ℝ}

def value (v : G → ℝ) (B : Finset G) := ∑ g ∈ B, v g
def excess (w v : G → ℝ) (O : Finset G) := ∑ g ∈ O, max (v g - w g) 0

/-- Both parts need only be disjoint subsets. For nonnegative goods any
remaining goods in the pool can be allocated to either part. -/
def Fair (α : ℝ) (V : I → G → ℝ) (A : I → Finset G) : Prop :=
  ∀ i j, i ≠ j → ∀ B C : Finset G, Disjoint B C → B ⊆ A i ∪ A j → C ⊆ A i ∪ A j →
    α * min (value (V i) B) (value (V i) C) ≤ value (V i) (A i)

omit [DecidableEq G] in
theorem monotone (hv : ∀ g, 0 ≤ v g) (h : X ⊆ Y) : value v X ≤ value v Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun g _ _ => hv g

theorem outside (hX : X ⊆ O) :
    value v (O \ X) ≤ value w O - value w X + excess w v O := by
  have h : value v (O \ X) ≤ value w (O \ X) + excess w v O := by
    have h1 : value v (O \ X) ≤ value w (O \ X) + excess w v (O \ X) := by
      unfold value excess
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun g _ => by linarith [le_max_left (v g - w g) (0 : ℝ)]
    exact h1.trans (by
      apply add_le_add le_rfl
      exact Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun g _ _ => le_max_right _ _)
  have e : value w (O \ X) + value w X = value w O := Finset.sum_sdiff hX
  linarith

/-- The value lost by restricting one part is bounded by the value of
all old goods outside the two bundles. -/
theorem restrict_part (hv : ∀ g, 0 ≤ v g) (hY : Y ⊆ O \ X) (hP : P ⊆ O)
    (ht : t ≤ value v P) :
    t - value v (O \ X) + value v Y ≤ value v (P ∩ (Y ∪ X)) := by
  have hs : P \ (Y ∪ X) ⊆ (O \ X) \ Y := by
    intro g hg
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hg
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hP hp, fun h => hn (mem_union_right _ h)⟩,
      fun h => hn (mem_union_left _ h)⟩
  have e : value v (P ∩ (Y ∪ X)) + value v (P \ (Y ∪ X)) = value v P :=
    Finset.sum_inter_add_sum_sdiff P (Y ∪ X) v
  have e' : value v ((O \ X) \ Y) + value v Y = value v (O \ X) := Finset.sum_sdiff hY
  linarith [monotone hv hs]

theorem restricted_split (hv : ∀ g, 0 ≤ v g) (hY : Y ⊆ O \ X)
    (hP : P ⊆ O) (h₁ : t ≤ value v P) (h₂ : t ≤ value v (O \ P))
    (hq : 0 < q) (hu : q ≤ 1) (ha : q ≤ α)
    (hr : value v (O \ X) < q*t) :
    value v Y < α * min (value v (P ∩ (Y ∪ X))) (value v ((O \ P) ∩ (Y ∪ X))) := by
  have left := restrict_part hv hY hP h₁
  have right := restrict_part hv hY sdiff_subset h₂
  have lb := le_min left right
  have h : value v Y < q * (t - value v (O \ X) + value v Y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (monotone hv hY))]
  have h0 : 0 ≤ value v Y := Finset.sum_nonneg fun g _ => hv g
  have hpos : 0 < t - value v (O \ X) + value v Y := by
    by_contra! hh
    exact (not_lt.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hq.le hh) h0)) h
  exact h.trans_le (mul_le_mul ha lb hpos.le (hq.le.trans ha))

theorem mixed_large {u S : ℝ} (hu : q < 1) (ha : q < α)
    (hb : 0 < b) (hH : 0 < H) (hs : u ≤ S) (hS : S ≤ q*H)
    (hn : 0 ≤ u) (hL : L ≤ q*(L+b)) (hf : α*min H (u+b) ≤ u) : L < u := by
  have less : u < α*H := (hs.trans hS).trans_lt (mul_lt_mul_of_pos_right ha hH)
  have hb' : u+b ≤ H := by
    by_contra! h
    rw [min_eq_left h.le] at hf
    exact (not_lt.mpr hf) less
  rw [min_eq_right hb'] at hf
  have h : q*(u+b) < u :=
    (mul_lt_mul_of_pos_right ha (add_pos_of_nonneg_of_pos hn hb)).trans_le hf
  by_contra! bad
  nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr bad)]

variable [Fintype I] [DecidableEq I]
variable {D : Finset G} {C : Finset I} {p : G → I} {A : I → Finset G}
  {V : I → G → ℝ}

def Assigned (O D : Finset G) (p : G → I) (A : I → Finset G) : Prop :=
  ∀ i g, g ∈ A i ↔ (g ∈ O ∨ g ∈ D) ∧ p g = i

omit [DecidableEq G] in
theorem two_free (hC : D.card < C.card) (hI : D.card + 2 ≤ Fintype.card I) (p : G → I) :
    ∃ i ∈ C, i ∉ D.image p ∧ ∃ j, j ≠ i ∧ j ∉ D.image p := by
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt hC :
    (D.image p).card < C.card)
  have h : (insert i (D.image p)).card < (univ : Finset I).card := by
    rw [card_insert_of_notMem hn, card_univ]
    have hh : (D.image p).card ≤ D.card := card_image_le
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i,hi,hn,j,fun he => hj (mem_insert.mpr (Or.inl he)),
    fun hmem => hj (mem_insert_of_mem hmem)⟩

omit [Fintype I] [DecidableEq G] in
theorem old_only (ass : Assigned O D p A) {i : I} (h : i ∉ D.image p) : A i ⊆ O := by
  intro g hg
  obtain ⟨hmem,eq⟩ := (ass i g).mp hg
  exact hmem.resolve_right fun hd => h (mem_image.mpr ⟨g,hd,eq⟩)

/-- A second special-free agent prevents a special-free clone from holding
too much of the old stock. Consequently each special is isolated. -/
theorem isolated (ass : Assigned O D p A) (hC : D.card < C.card)
    (hI : D.card + 2 ≤ Fintype.card I) (hV : ∀ i g, 0 ≤ V i g)
    (hq : 0 < q) (hu : q < 1) (ha : q < α) (hb : 0 < b) (hH : b ≤ H)
    (hL : L ≤ q*(L+b))
    (low : ∀ i ∈ C, ∀ g ∈ O, b ≤ V i g)
    (special : ∀ i ∈ C, ∀ d ∈ D, H ≤ V i d)
    (big : ∀ i ∈ C, value (V i) O ≤ q*H)
    (cuts : ∀ i ∈ C, ∀ j, i ≠ j → ∃ P ⊆ O, ∃ t,
      t ≤ value (V j) P ∧ t ≤ value (V j) (O \ P) ∧
      value (V i) O - L + excess (V i) (V j) O < q*t)
    (fair : Fair α V A) (d : G) (hd : d ∈ D) (g : G) (hg : g ∈ A (p d)) : g = d := by
  by_contra hne
  obtain ⟨i,hi,ni,j,ji,nj⟩ := two_free hC hI p
  have ip : i ≠ p d := fun h => ni (mem_image.mpr ⟨d,hd,h.symm⟩)
  have di : d ∉ A i := fun h => ip ((ass i d).mp h).2.symm
  have gi : g ∉ A i := fun h => ip (((ass i g).mp h).2.symm.trans ((ass (p d) g).mp hg).2)
  have hd' : d ∈ A (p d) := (ass _ _).mpr ⟨Or.inr hd,rfl⟩
  have hgi : b ≤ V i g := by
    rcases ((ass (p d) g).mp hg).1 with h | h
    · exact low i hi g h
    · exact hH.trans (special i hi g h)
  have ds : Disjoint ({d} : Finset G) (insert g (A i)) := by
    simp [Ne.symm hne, di]
  have hfair := fair i (p d) ip {d} (insert g (A i)) ds
    (singleton_subset_iff.mpr (mem_union_right _ hd'))
    (insert_subset (mem_union_right _ hg) subset_union_left)
  have lo : min H (value (V i) (A i)+b) ≤
      min (value (V i) {d}) (value (V i) (insert g (A i))) := by
    apply min_le_min
    · simpa [value] using special i hi d hd
    · unfold value
      rw [Finset.sum_insert gi]
      linarith
  have hX := old_only ass ni
  have hY : A j ⊆ O \ A i := by
    intro z hz
    exact mem_sdiff.mpr ⟨old_only ass nj hz,
      fun h => ji (((ass j z).mp hz).2.symm.trans ((ass i z).mp h).2)⟩
  have large := mixed_large hu ha hb (hb.trans_le hH)
    (monotone (hV i) hX) (big i hi) (Finset.sum_nonneg fun z _ => hV i z)
    hL ((mul_le_mul_of_nonneg_left lo (hq.trans ha).le).trans hfair)
  obtain ⟨P,hP,t,h₁,h₂,cut⟩ := cuts i hi j (Ne.symm ji)
  have out : value (V j) (O \ A i) < q*t := by
    linarith [outside (w := V i) (v := V j) hX]
  have fail := restricted_split (hV j) hY hP h₁ h₂ hq hu.le ha.le out
  apply (not_le.mpr fail)
  apply fair j i ji _ _ _ inter_subset_right inter_subset_right
  exact Finset.disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (mem_inter.mp hy).1).2 (mem_inter.mp hx).1

omit [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem old_avoids_holder (ass : Assigned O D p A) (dis : Disjoint O D)
    (iso : ∀ d ∈ D, ∀ g ∈ A (p d), g = d) {g d : G} (hg : g ∈ O) (hd : d ∈ D) :
    p g ≠ p d := by
  intro he
  have eq := iso d hd g ((ass _ _).mpr ⟨Or.inl hg,he⟩)
  exact Finset.disjoint_left.mp dis hg (eq.symm ▸ hd)

/-- Once specials are isolated, the surplus forces their holders to be clones. -/
theorem holders (ass : Assigned O D p A) (dis : Disjoint O D)
    (iso : ∀ d ∈ D, ∀ g ∈ A (p d), g = d)
    (many : Fintype.card I < O.card + D.card) (hV : ∀ i g, 0 ≤ V i g)
    (ha : q < α) (cheap : ∀ i, i ∉ C → ∀ d ∈ D, ∀ g ∈ O, V i d < q * V i g)
    (fair : Fair α V A) :
    (D.image p).card = D.card ∧ D.image p ⊆ C := by
  have hi : (D.image p).card = D.card := by
    apply Finset.card_image_of_injOn
    intro d hd g hg he
    exact iso g hg d ((ass _ _).mpr ⟨Or.inr hd,he⟩)
  have hlt : (univ \ D.image p).card < O.card := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, hi]
    have hle : D.card ≤ Fintype.card I := hi ▸ card_le_univ (D.image p)
    omega
  have maps : Set.MapsTo p O (↑(univ \ D.image p : Finset I) : Set I) := by
    intro g hg
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, ?_⟩
    intro hn
    obtain ⟨d,hd,he⟩ := mem_image.mp hn
    exact old_avoids_holder ass dis iso hg hd he.symm
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt maps
  refine ⟨hi,?_⟩
  intro i hm
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
  by_contra hn
  have he : A (p d) = {d} :=
    Subset.antisymm (fun g hg => mem_singleton.mpr (iso d hd g hg))
      (singleton_subset_iff.mpr ((ass _ _).mpr ⟨Or.inr hd,rfl⟩))
  have hf := fair (p d) (p x) (old_avoids_holder ass dis iso hx hd).symm
    {x} {y} (by simp [ne])
    (singleton_subset_iff.mpr (mem_union_right _ ((ass _ _).mpr ⟨Or.inl hx,rfl⟩)))
    (singleton_subset_iff.mpr (mem_union_right _ ((ass _ _).mpr ⟨Or.inl hy,eq.symm⟩)))
  rw [he] at hf
  simp only [value, sum_singleton] at hf
  have small : V (p d) d < q * min (V (p d) x) (V (p d) y) := by
    rcases le_total (V (p d) x) (V (p d) y) with h | h
    · rw [min_eq_left h]
      exact cheap _ hn d hd x hx
    · rw [min_eq_right h]
      exact cheap _ hn d hd y hy
  exact (not_lt.mpr hf) (small.trans_le
    (mul_le_mul_of_nonneg_right ha.le (le_min (hV _ _) (hV _ _))))

/-- The exact numerical obligations for the six-agent instance. -/
theorem two_types (q : ℝ) (lo : 972/1000 < q) (hi : q < 973/1000) :
    let a := 4*q-3
    let b := 16*(1-q)
    let S := 5*a+5*b+15
    0 < b ∧ b < a ∧ a < 1 ∧ S ≤ q*23 ∧ 1/4 < q*b ∧
      15 ≤ q*(15+b) ∧ 10 ≤ 3*a+2*b+7 ∧ 10 ≤ 2*a+3*b+7 ∧
      10 ≤ 3*b+2*a+7 ∧ 10 ≤ 2*b+3*a+7 ∧ S-15+5*(a-b) < q*10 := by
  dsimp
  have e : 0 < (1-q)*(16*q-15) := mul_pos (by linarith) (by linarith)
  have f : 0 < (q-972/1000)*(16*(1-q)) := mul_pos (by linarith) (by linarith)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem nine_goods :
    let q : ℝ := 87151/88293
    1000000 ≤ q*2000000 ∧ 1 < q*4703 ∧
      700000 ≤ q*(700000+9195) ∧ 1000000-700000+165906 < q*497894 := by
  norm_num

/-- Projection after the isolation and holder arguments. The surviving agents
include every nonclone and exactly one clone. Their old bundles are complete,
disjoint and retain all mutual split inequalities. -/
theorem project (ass : Assigned O D p A) (dis : Disjoint O D)
    (iso : ∀ d ∈ D, ∀ g ∈ A (p d), g = d)
    (hold : (D.image p).card = D.card ∧ D.image p ⊆ C)
    (hc : C.card = D.card + 1) (fair : Fair α V A) :
    ∃ R : Finset I, (∀ i, i ∉ C → i ∈ R) ∧ (C ∩ R).card = 1 ∧
      (∀ i ∈ R, A i ⊆ O) ∧ (∀ g ∈ O, ∃! i, i ∈ R ∧ g ∈ A i) ∧
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ∀ B E : Finset G, Disjoint B E →
        B ⊆ A i ∪ A j → E ⊆ A i ∪ A j →
        α * min (value (V i) B) (value (V i) E) ≤ value (V i) (A i) := by
  let R := univ \ D.image p
  refine ⟨R, ?_, ?_, ?_, ?_, fun i _ j _ => fair i j⟩
  · intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => hi (hold.2 h)⟩
  · have he : C ∩ R = C \ D.image p := by
      ext i
      simp [R]
    rw [he,card_sdiff_of_subset hold.2,hold.1,hc]
    omega
  · intro i hi
    exact old_only ass (mem_sdiff.mp hi).2
  · intro g hg
    have hm : p g ∈ R := by
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro h
      obtain ⟨d,hd,he⟩ := mem_image.mp h
      exact old_avoids_holder ass dis iso hg hd he.symm
    exact ⟨p g,⟨hm,(ass _ _).mpr ⟨Or.inl hg,rfl⟩⟩,
      fun i hi => ((ass i g).mp hi.2).2.symm⟩

#print axioms monotone
#print axioms outside
#print axioms restrict_part
#print axioms restricted_split
#print axioms mixed_large
#print axioms two_free
#print axioms old_only
#print axioms isolated
#print axioms old_avoids_holder
#print axioms holders
#print axioms two_types
#print axioms nine_goods
#print axioms project

end PmmsLift
