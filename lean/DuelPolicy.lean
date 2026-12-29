import DuelReserves
import Mathlib.Algebra.BigOperators.Field

/-! A state-law construction of Half-Half. All coin flips are independent of the
prefix. An unused label is taken whenever possible on a legal nonempty row. -/
namespace DegreeGap.Duel
open Finset
noncomputable section

def prefer (i j : ℕ) (B : Block) : Block :=
  if i ∈ B then insert j B else insert i B

def Fair (U B : Block) (f : Bool → Block) : Prop :=
  (∀ b, Allowed U B (f b)) ∧
  (∀ i, U = {i} → ∀ b, f b = insert i B) ∧
  (∀ i j, i ≠ j → U = {i,j} →
    (f true = prefer i j B ∧ f false = prefer j i B) ∨
    (f true = prefer j i B ∧ f false = prefer i j B))

private theorem can_take {i : ℕ} {U : Block} (hi : i ∈ U) (B : Block) :
    Allowed U B (insert i B) := by
  have hs : insert i B \ B ⊆ {i} := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact mem_singleton.mpr ((mem_insert.mp hj).resolve_right hn)
  exact ⟨subset_insert _ _,hs.trans (singleton_subset_iff.mpr hi),
    (card_le_card hs).trans (by simp)⟩

private theorem prefer_ok {i j : ℕ} {U : Block} (hi : i ∈ U) (hj : j ∈ U) (B : Block) :
    Allowed U B (prefer i j B) := by
  unfold prefer
  split
  · exact can_take hj B
  · exact can_take hi B

private theorem fair_exists (U B : Block) : ∃ f, Fair U B f := by
  by_cases hc : U.card ≤ 2
  · rcases cases_row hc with rfl | ⟨a,rfl⟩ | ⟨a,b,ne,rfl⟩
    · refine ⟨fun _ => B,fun _ => by simp [Allowed],by simp,?_⟩
      intro i j _ he
      have hh : i ∈ (∅ : Block) := he.symm ▸ mem_insert_self ..
      simp at hh
    · refine ⟨fun _ => insert a B,fun _ => can_take (mem_singleton_self a) B,?_,?_⟩
      · intro i hi
        have he : a = i := mem_singleton.mp (hi ▸ mem_singleton_self a : a ∈ ({i} : Block))
        subst i; exact fun _ => rfl
      · intro i j hij he
        have hi : i ∈ ({a} : Block) := he.symm ▸ mem_insert_self ..
        have hj : j ∈ ({a} : Block) := he.symm ▸ mem_insert_of_mem (mem_singleton_self j)
        exact (hij ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
    · have ha : a ∈ ({a,b} : Block) := mem_insert_self ..
      have hb : b ∈ ({a,b} : Block) := mem_insert_of_mem (mem_singleton_self b)
      refine ⟨fun c => if c then prefer a b B else prefer b a B,?_,?_,?_⟩
      · intro c
        cases c
        · exact prefer_ok hb ha B
        · exact prefer_ok ha hb B
      · intro i he
        rw [he,mem_singleton] at ha hb
        exact (ne (ha.trans hb.symm)).elim
      · intro i j hij he
        rw [he,mem_insert,mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (ne rfl).elim
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr ⟨rfl,rfl⟩
        · exact (ne rfl).elim
  refine ⟨fun _ => B,fun _ => by simp [Allowed],?_,?_⟩
  · intro i he; exact (hc (by rw [he]; simp)).elim
  · intro i j hij he
    exact (hc (card_eq_two.mpr ⟨i,j,hij,he⟩).le).elim

def ask (V U B : Block) : Bool → Block := (fair_exists (U ∩ V) B).choose

theorem ask_fair {V U : Block} (hu : U ⊆ V) (B : Block) : Fair U B (ask V U B) := by
  have h : Fair (U ∩ V) B (ask V U B) := (fair_exists _ B).choose_spec
  rwa [inter_eq_left.mpr hu] at h

theorem ask_legal (V U B : Block) (c : Bool) : Allowed U B (ask V U B c) := by
  obtain ⟨h1,h2,h3⟩ := (fair_exists (U ∩ V) B).choose_spec.1 c
  exact ⟨h1,h2.trans inter_subset_left,h3⟩

theorem ask_inside {V B : Block} (U : Block) (hb : B ∈ V.powerset) (c : Bool) :
    ask V U B c ∈ V.powerset := by
  apply mem_powerset.mpr
  intro i hi
  by_cases he : i ∈ B
  · exact mem_powerset.mp hb he
  · have hm : i ∈ U ∩ V := ((fair_exists (U ∩ V) B).choose_spec.1 c).2.1
      (mem_sdiff.mpr ⟨hi,he⟩)
    exact (mem_inter.mp hm).2

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset
noncomputable section

def flip (V U B C : Block) : ℝ :=
  ((if C = ask V U B true then 1 else 0) + (if C = ask V U B false then 1 else 0))/2

theorem flip_nonneg (V U B C : Block) : 0 ≤ flip V U B C := by
  unfold flip
  split_ifs <;> norm_num

theorem flip_allowed {V U B C : Block} (h : 0 < flip V U B C) : Allowed U B C := by
  by_cases he : C = ask V U B true
  · rw [he]; exact ask_legal ..
  by_cases hf : C = ask V U B false
  · rw [hf]; exact ask_legal ..
  simp [flip,he,hf] at h

theorem flip_sum {V B : Block} (U : Block) (hb : B ∈ V.powerset) (f : Block → ℝ) :
    ∑ C ∈ V.powerset, flip V U B C * f C =
      (f (ask V U B true) + f (ask V U B false))/2 := by
  simp only [flip,div_mul_eq_mul_div,add_mul,ite_mul,one_mul,zero_mul,
    ← sum_div,sum_add_distrib,sum_ite_eq',ite_eq_left (ask_inside U hb true),
    ite_eq_left (ask_inside U hb false)]

theorem flip_total {V B : Block} (U : Block) (hb : B ∈ V.powerset) :
    ∑ C ∈ V.powerset, flip V U B C = 1 := by
  have he := flip_sum U hb (fun _ => 1)
  norm_num at he
  exact he

def law (V : Block) : History → Block → ℝ
  | [], B => if B = ∅ then 1 else 0
  | U :: h, C => ∑ B ∈ V.powerset, law V h B * flip V U B C

theorem law_nonneg (V : Block) (h : History) (C : Block) : 0 ≤ law V h C := by
  induction h generalizing C with
  | nil => simp [law]; split <;> norm_num
  | cons U h ih =>
    rw [law]
    exact sum_nonneg fun B _ => mul_nonneg (ih B) (flip_nonneg ..)

theorem law_total (V : Block) (h : History) : ∑ B ∈ V.powerset, law V h B = 1 := by
  induction h with
  | nil => simp [law]
  | cons U h ih =>
    simp only [law]
    rw [sum_comm]
    refine Eq.trans ?_ ih
    apply sum_congr rfl
    intro B hb
    rw [← mul_sum,flip_total U hb,mul_one]

def half (V : Block) : RandomPolicy V where
  state := law V
  move := fun h U B C => law V h B * flip V U B C
  initial := fun _ _ => rfl
  nonneg := fun h B _ => law_nonneg V h B
  total := law_total V
  joint := fun h _ B _ _ _ => mul_nonneg (law_nonneg V h B) (flip_nonneg ..)
  row := by
    intro h U B hb
    rw [← mul_sum,flip_total U hb,mul_one]
  col := fun _ _ _ _ => rfl
  valid := by
    intro h U B C _ _ hp
    apply flip_allowed (V:=V)
    exact pos_of_mul_pos_right hp (law_nonneg V h B)

theorem half_avg (V U : Block) (h : History) (f : Block → ℝ) :
    (half V).avg (U :: h) f =
      (half V).avg h (fun B => (f (ask V U B true) + f (ask V U B false))/2) := by
  change ∑ C ∈ V.powerset, law V (U :: h) C * f C = _
  simp only [law,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro B hb
  rw [← mul_sum,flip_sum U hb f]
  rfl

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset
noncomputable section

variable {V U B C S : Block} {i j : ℕ}

def clearSet (S B : Block) : ℝ := if Disjoint S B then 1 else 0

def vac (P : RandomPolicy V) (h : History) (S : Block) : ℝ := P.avg h (clearSet S)

theorem vac_load (P : RandomPolicy V) (h : History) (i : ℕ) :
    vac P h {i} = 1 - P.load h i := by
  rw [eq_sub_iff_add_eq]
  unfold vac RandomPolicy.load RandomPolicy.avg
  rw [← sum_add_distrib]
  refine Eq.trans ?_ (P.total h)
  apply sum_congr rfl
  intro B _
  by_cases hb : i ∈ B <;> simp [clearSet,hb]

theorem vac_start (P : RandomPolicy V) (S : Block) : vac P [] S = 1 := by
  unfold vac RandomPolicy.avg
  rw [sum_eq_single ∅]
  · rw [P.initial _ (mem_powerset.mpr (empty_subset V))]
    simp [clearSet]
  · intro B hb he; rw [P.initial B hb,ite_eq_right he,zero_mul]
  · simp

theorem vac_le (P : RandomPolicy V) (h : History) {S T : Block} (hs : T ⊆ S) :
    vac P h S ≤ vac P h T := by
  apply sum_le_sum
  intro B hb
  apply mul_le_mul_of_nonneg_left _ (P.nonneg h B hb)
  by_cases e : Disjoint S B
  · simp [clearSet,e,e.mono_left hs]
  · rw [clearSet,ite_eq_right e,clearSet]; split <;> norm_num

theorem transport (P : RandomPolicy V) (h : History) (U : Block) (f g : Block → ℝ)
    (step : ∀ B C, Allowed U B C → f B ≤ g C) : P.avg h f ≤ P.avg (U :: h) g := by
  calc
    _ = ∑ B ∈ V.powerset, ∑ C ∈ V.powerset, P.move h U B C * f B := by
      apply sum_congr rfl
      intro B hb
      rw [← sum_mul,P.row h U B hb]
    _ ≤ ∑ B ∈ V.powerset, ∑ C ∈ V.powerset, P.move h U B C * g C := by
      apply sum_le_sum
      intro B hb
      apply sum_le_sum
      intro C hc
      rcases (P.joint h U B C hb hc).eq_or_lt with he | hp
      · rw [← he,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (step B C (P.valid h U B C hb hc hp)) hp.le
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro C hc
      rw [← sum_mul,P.col h U C hc]

theorem clear_miss (hd : Disjoint S U) (hm : Allowed U B C) :
    clearSet S B = clearSet S C := by
  have he : Disjoint S B ↔ Disjoint S C := by
    refine ⟨fun hb => disjoint_left.mpr ?_,fun hc => hc.mono_right hm.1⟩
    intro i hi hc
    have hn := disjoint_left.mp hb hi
    exact disjoint_left.mp hd hi (hm.2.1 (mem_sdiff.mpr ⟨hc,hn⟩))
  simp only [clearSet,he]

theorem vac_miss (P : RandomPolicy V) (h : History) (hd : Disjoint S U) :
    vac P (U :: h) S = vac P h S := by
  have ha := transport P h U (fun B => -clearSet S B) (fun B => -clearSet S B)
    (fun _ _ hm => (congrArg Neg.neg (clear_miss hd hm)).le)
  simp only [RandomPolicy.avg,mul_neg,sum_neg_distrib,neg_le_neg_iff] at ha
  exact le_antisymm ha (transport P h U _ _ (fun _ _ hm => (clear_miss hd hm).le))

theorem vac_solo (h : History) (hv : i ∈ V) (hi : i ∈ S) :
    vac (half V) ({i} :: h) S = 0 := by
  rw [vac,half_avg]
  apply sum_eq_zero
  intro B _
  have hh := (ask_fair (singleton_subset_iff.mpr hv) B).2.1 i rfl
  simp [hh,clearSet,disjoint_insert_right,hi]

private theorem prefer_sum (hi : i ∈ S) (B : Block) :
    clearSet S (prefer i j B) + clearSet S (prefer j i B) =
      if j ∈ S then 0 else clearSet (insert j S) B := by
  by_cases hb : i ∈ B
  · have hd : ¬ Disjoint S B := fun he => disjoint_left.mp he hi hb
    by_cases hj : j ∈ B <;> simp [prefer,hb,hj,clearSet,disjoint_insert_right,
      disjoint_insert_left,hd]
  · by_cases hj : j ∈ B <;> by_cases hs : j ∈ S <;>
      simp [prefer,hb,hj,clearSet,disjoint_insert_right,disjoint_insert_left,hi,hs]

theorem vac_pair (h : History) (hs : ({i,j} : Block) ⊆ V) (ne : i ≠ j) (hi : i ∈ S) :
    vac (half V) ({i,j} :: h) S =
      if j ∈ S then 0 else vac (half V) h (insert j S)/2 := by
  rw [vac,half_avg]
  have he (B : Block) :
      clearSet S (ask V {i,j} B true) + clearSet S (ask V {i,j} B false) =
        if j ∈ S then 0 else clearSet (insert j S) B := by
    rcases (ask_fair hs B).2.2 i j ne rfl with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2,prefer_sum hi]
    · rw [h1,h2,add_comm,prefer_sum hi]
  by_cases hj : j ∈ S
  · simp [RandomPolicy.avg,he,hj]
  · simp only [vac,RandomPolicy.avg,he,ite_eq_right hj,mul_div_assoc',sum_div]

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

def Certified (V : Block) (h : History) (S : Block) : Prop :=
  vac (half V) h S = 0 ∨
    (vac (half V) h S = ∏ i ∈ S, bound h i) ∧
      ∃ W, Matching h W ∧ Disjoint W S ∧ vac (half V) h S = (1/2:ℝ)^W.card

variable {V U S : Block} {h : History} {i j : ℕ}

theorem Certified.miss (old : Certified V h S) (hd : Disjoint S U) :
    Certified V (U::h) S := by
  rw [Certified,vac_miss _ h hd]
  rcases old with hz | ⟨he,W,hm,hw,hp⟩
  · exact Or.inl hz
  refine Or.inr ⟨he.trans ?_,W,.skip U hm,hw,hp⟩
  exact prod_congr rfl fun _ ha => (bound_out h (disjoint_left.mp hd ha)).symm

theorem product_pair (h : History) (ne : i ≠ j) (hi : i ∈ S) (hj : j ∉ S) :
    (∏ a ∈ insert j S, bound h a)/2 = ∏ a ∈ S, bound ({i,j}::h) a := by
  have same : ∏ a ∈ S.erase i, bound ({i,j}::h) a = ∏ a ∈ S.erase i, bound h a := by
    apply prod_congr rfl
    intro a ha
    obtain ⟨hn,hs⟩ := mem_erase.mp ha
    apply bound_out
    simp only [mem_insert,mem_singleton,hn,false_or]
    rintro rfl; exact hj hs
  rw [prod_insert hj,← mul_prod_erase S (bound h) hi,
    ← mul_prod_erase S (bound ({i,j}::h)) hi,same,bound_left h ne]
  ring

theorem Certified.pair (hs : ({i,j} : Block) ⊆ V) (ne : i ≠ j) (hi : i ∈ S)
    (old : Certified V h (insert j S)) : Certified V ({i,j}::h) S := by
  rw [Certified,vac_pair h hs ne hi]
  by_cases hj : j ∈ S
  · exact Or.inl (ite_eq_left hj)
  rw [ite_eq_right hj]
  rcases old with hz | ⟨he,W,hm,hw,hp⟩
  · exact Or.inl (by rw [hz,zero_div])
  obtain ⟨hn,hd⟩ := disjoint_insert_right.mp hw
  refine Or.inr ⟨by rw [he,product_pair h ne hi hj],
    insert j W,.edge hm (mem_insert_of_mem (mem_singleton_self j)) hn,
    disjoint_insert_left.mpr ⟨hj,hd⟩,?_⟩
  rw [hp,card_insert_of_notMem hn,pow_succ]
  ring

/-- Every nonzero joint free probability is a product. Its exponent certifies
a matching disjoint from the entire tested set, even with repeated rows. -/
theorem certify (hl : Legal 2 V h) (S : Block) : Certified V h S := by
  induction h generalizing S with
  | nil => exact Or.inr ⟨by simp [vac_start,bound],∅,.nil,by simp,by simp [vac_start]⟩
  | cons U h ih =>
    have hp : Legal 2 V h := fun A ha => hl A (List.mem_cons_of_mem U ha)
    obtain ⟨hs,hc⟩ := hl U (List.mem_cons_self ..)
    by_cases hd : Disjoint S U
    · exact (ih hp S).miss hd
    rcases cases_row hc with rfl | ⟨a,rfl⟩ | ⟨a,b,ne,rfl⟩
    · simp at hd
    · exact Or.inl (vac_solo h (singleton_subset_iff.mp hs) (by simpa using hd))
    by_cases ha : a ∈ S
    · exact Certified.pair hs ne ha (ih hp _)
    have hb : b ∈ S := by simpa [disjoint_insert_right,ha] using hd
    rw [pair_comm]
    rw [pair_comm] at hs
    exact Certified.pair hs ne.symm hb (ih hp _)

theorem vacancy_bound (hl : Legal 2 V h) (i : ℕ) : vac (half V) h {i} ≤ bound h i := by
  rcases certify hl {i} with hz | ⟨he,_⟩
  · rw [hz]; exact (good_bound hl i).1.1
  · exact (by simpa using he.le)

theorem vacancy_eq (hl : Legal 2 V h) {S : Block} (hi : i ∈ S)
    (hp : 0 < vac (half V) h S) : vac (half V) h {i} = bound h i := by
  rcases certify hl {i} with hz | ⟨he,_⟩
  · exact ((hp.trans_le (vac_le _ _ (singleton_subset_iff.mpr hi))).ne' hz).elim
  · simpa using he

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

variable {V W : Block} {h : History} {k : ℕ}

theorem attains (hl : Both k 2 V h) (hm : Matching h W) :
    target k * W.card ≤ mass (half V).load h V := by
  apply (potential_bound hl hm).trans
  apply sum_le_sum
  intro i _
  have hp := vacancy_bound hl.1 i
  rw [vac_load] at hp
  unfold virtualLoad
  linarith only [hp]

theorem target_mem (k : ℕ) : target k ∈ Rand k 2 := by
  intro V n
  exact ⟨half V,fun _ _ _ hl hm => attains hl hm⟩

end
end DegreeGap.Duel
