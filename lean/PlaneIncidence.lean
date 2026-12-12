import PlaneBase
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Incidence identities and slice averages for Steiner block families. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

section Counts
omit [Fintype α]

theorem col_through (D : Family α) (h : ℕ) (E : Finset α) :
    col D h E = ∑ T ∈ E.powersetCard h, through D T := by
  have eqn (L : Finset α) :
      (L ∩ E).card.choose h = ∑ T ∈ E.powersetCard h, if T ⊆ L then 1 else 0 := by
    rw [sum_boole, Nat.cast_id, ← card_powersetCard]
    congr 1
    ext T
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  unfold col
  simp_rw [eqn]
  rw [sum_comm]
  simp [through]

private theorem singleton_hits (D : Family α) (x : α) : hits D {x} = through D {x} := by
  simp [hits, through, disjoint_singleton_right]

private theorem point_lines (D : Family α) (x : α) :
    D.filter (fun L => x ∈ L) = D.filter ({x} ⊆ ·) := by simp

end Counts

variable (D : Family α) (s : ℕ) (hd : Steiner D s)
include hd

theorem col_two (E : Finset α) : col D 2 E = E.card.choose 2 := by
  rw [col_through]
  calc
    _ = ∑ _T ∈ E.powersetCard 2, (1 : ℕ) :=
      sum_congr rfl fun T hT => hd.pair T (mem_powersetCard.mp hT).2
    _ = _ := by simp

theorem through_le (T : Finset α) (hT : 2 ≤ T.card) : through D T ≤ 1 := by
  obtain ⟨P, hPT, hP⟩ := exists_subset_card_eq hT
  rw [← hd.pair P hP]
  apply card_le_card
  intro L hl
  obtain ⟨hD, hT⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨hD, hPT.trans hT⟩

theorem col_le (h : ℕ) (hh : 2 ≤ h) (E : Finset α) : col D h E ≤ E.card.choose h := by
  rw [col_through]
  calc
    _ ≤ ∑ _T ∈ E.powersetCard h, (1 : ℕ) :=
      sum_le_sum fun T hT => through_le D s hd T (by rw [(mem_powersetCard.mp hT).2]; exact hh)
    _ = _ := by simp

theorem design_nonempty : D.Nonempty := by
  have hn : 2 ≤ (univ : Finset α).card := by
    rw [card_univ]
    have := hd.small
    have := hd.proper
    omega
  obtain ⟨P, _, hP⟩ := exists_subset_card_eq hn
  have hp := hd.pair P hP
  unfold through at hp
  obtain ⟨L, hL⟩ := card_pos.mp (show 0 < (D.filter (P ⊆ ·)).card by omega)
  exact ⟨L, (mem_filter.mp hL).1⟩

/-- The intersections with the lines through x partition every set avoiding x. -/
private theorem pencil (x : α) (E : Finset α) (hx : x ∉ E) :
    ∑ L ∈ D.filter (fun L => x ∈ L), (L ∩ E).card = E.card := by
  have he (L : Finset α) : (L ∩ E).card = ∑ y ∈ E, if y ∈ L then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp [and_comm]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ _y ∈ E, (1 : ℕ) := by
      refine sum_congr rfl fun y hy => ?_
      have hn : x ≠ y := fun h => hx (h.symm ▸ hy)
      rw [sum_boole, Nat.cast_id, ← hd.pair {x,y} (card_pair hn), through]
      congr 1
      ext L
      simp [insert_subset_iff, and_assoc]
    _ = _ := by simp

theorem pencil_count (x : α) :
    through D {x} * (s-1) = Fintype.card α - 1 := by
  have he := pencil D s hd x (univ.erase x) (notMem_erase _ _)
  rw [card_erase_of_mem (mem_univ _), card_univ] at he
  calc
    _ = ∑ _L ∈ D.filter (fun L => x ∈ L), (s-1) := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, point_lines, through]
    _ = _ := by
      rw [← he]
      refine sum_congr rfl fun L hL => ?_
      obtain ⟨hD, hx⟩ := mem_filter.mp hL
      rw [inter_erase, inter_univ, card_erase_of_mem hx, hd.uniform L hD]

theorem rep_through (x : α) : (through D {x} : ℝ) = rep α s := by
  have hs := hd.small
  have hn := hd.proper
  have he := congrArg (fun a : ℕ => (a : ℝ)) (pencil_count D s hd x)
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 1 ≤ Fintype.card α),
    Nat.cast_one] at he
  have hs' : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  exact (eq_div_iff (sub_pos.mpr hs').ne').mpr he

theorem rep_ge : (s : ℝ) ≤ rep α s := by
  obtain ⟨B, hB⟩ := design_nonempty D s hd
  have hlt : B.card < (univ : Finset α).card := by
    rw [hd.uniform B hB, card_univ]
    exact hd.proper
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hlt
  have h : s ≤ through D {x} := by
    calc
      s = ∑ L ∈ D.filter (fun L => x ∈ L), (L ∩ B).card :=
        (hd.uniform B hB).symm.trans (pencil D s hd x B hx).symm
      _ ≤ ∑ _L ∈ D.filter (fun L => x ∈ L), (1 : ℕ) := by
        refine sum_le_sum fun L hL => ?_
        obtain ⟨hl, hxl⟩ := mem_filter.mp hL
        by_contra! h
        let T := L ∩ B
        have ht := through_le D s hd T h
        have he : L = B := card_le_one.mp ht L (mem_filter.mpr ⟨hl, inter_subset_left⟩)
          B (mem_filter.mpr ⟨hB, inter_subset_right⟩)
        exact hx (he ▸ hxl)
      _ = _ := by rw [point_lines]; simp [through]
  rw [← rep_through D s hd x]
  exact_mod_cast h

theorem rep_pos : 0 < rep α s := by
  have h := hd.small
  exact lt_of_lt_of_le (by exact_mod_cast (show 0 < s by omega)) (rep_ge D s hd)

theorem prob_pos : 0 < prob α s := by
  have hs := hd.small
  have hn := hd.proper
  unfold prob sizeR
  exact div_pos (by exact_mod_cast (show 0 < s by omega))
    (by exact_mod_cast (show 0 < Fintype.card α by omega))

theorem rep_mul : rep α s * ((s : ℝ)-1) = sizeR α - 1 := by
  have h := hd.small
  have hs : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  exact div_mul_cancel₀ _ (sub_pos.mpr hs).ne'

theorem size_bounds : 2 * rep α s < sizeR α ∧ sizeR α ≤ (rep α s)^2 := by
  have hs : (3 : ℝ) ≤ s := by exact_mod_cast hd.small
  have hr := rep_ge D s hd
  have he := rep_mul D s hd
  have hp := rep_pos D s hd
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_left hs hp.le]
  · linarith only [he, mul_le_mul_of_nonneg_left hr hp.le, hs, hr]

theorem tau_bounds :
    1 / (2 * rep α s) ≤ tau α s ∧ tau α s ≤ 1 / rep α s := by
  have hs : (3 : ℝ) ≤ s := by exact_mod_cast hd.small
  have hr := rep_ge D s hd
  have he := rep_mul D s hd
  have hp := rep_pos D s hd
  have hn : 0 < sizeR α - 2 := by linarith only [(size_bounds D s hd).1, hr, hs]
  unfold tau
  constructor
  · rw [div_le_div_iff₀ (by positivity) hn]
    linarith only [he, mul_le_mul_of_nonneg_left hs hp.le]
  · rw [div_le_div_iff₀ hn hp]
    linarith only [he, hr, hs]

omit hd in
private theorem point_count (A : Family α)
    (hA : ∀ L ∈ A, L.card = s) (r : ℝ) (hc : ∀ x : α, (through A {x} : ℝ) = r) :
    (A.card : ℝ) * s = sizeR α * r := by
  have he (x : α) : (through A {x} : ℝ) =
      ∑ L ∈ A, if x ∈ L then (1 : ℝ) else 0 := by
    rw [sum_boole, point_lines, through]
  calc
    _ = ∑ L ∈ A, (L.card : ℝ) := by
      rw [sum_congr rfl (g := fun _ => (s : ℝ)) (fun L hL => by rw [hA L hL]),
        sum_const, nsmul_eq_mul]
    _ = ∑ x : α, (through A {x} : ℝ) := by
      simp_rw [he]
      rw [sum_comm]
      refine sum_congr rfl fun L _ => ?_
      rw [sum_boole, filter_mem_eq_of_subset (subset_univ L)]
    _ = _ := by simp [hc, sizeR]

theorem card_block : (D.card : ℝ) * s = sizeR α * rep α s :=
  point_count s D hd.uniform (rep α s) (rep_through D s hd)

private theorem size_pos : 0 < sizeR α := by
  have h := hd.proper
  unfold sizeR
  exact_mod_cast (show 0 < Fintype.card α by omega)

theorem card_prob : (D.card : ℝ) * prob α s = rep α s := by
  rw [prob, ← mul_div_assoc, card_block D s hd, mul_comm, mul_div_cancel_right₀ _
    (size_pos D s hd).ne']

theorem fair_design : fair D (prob α s) := by
  have hn := design_nonempty D s hd
  refine ⟨hn, prob_pos D s hd, fun x => ?_⟩
  rw [hit, singleton_hits, rep_through D s hd x]
  have hpos : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  rw [div_eq_iff hpos.ne', mul_comm, card_prob D s hd]

theorem fair_full : fair (full α s) (prob α s) := by
  have hn : (full α s).Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; exact hd.proper.le)
  let r : ℝ := ((Fintype.card α - 1).choose (s-1) : ℝ)
  have hc (x : α) : (through (full α s) {x} : ℝ) = r := by
    have hs := hd.small
    rw [through, full, card_filter_powersetCard_subset _ _ _ (subset_univ _)
      (by rw [card_singleton]; omega), card_univ, card_singleton]
  have hpos : 0 < ((full α s).card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have he := point_count s (full α s) (fun _ h => (mem_powersetCard.mp h).2) r hc
  refine ⟨hn, prob_pos D s hd, fun x => ?_⟩
  rw [hit, singleton_hits, hc, prob, div_eq_div_iff hpos.ne' (size_pos D s hd).ne',
    mul_comm r, mul_comm (s : ℝ), he]

omit hd in
private theorem full_hits (k : ℕ) (T : Finset α) :
    hits (full α k) T =
      (Fintype.card α).choose k - (Fintype.card α - T.card).choose k := by
  have hdis : ((full α k).filter fun A => Disjoint A T) = (univ \ T).powersetCard k := by
    ext A
    simp only [full, mem_filter, mem_powersetCard, subset_univ, true_and]
    have he : A ⊆ univ \ T ↔ Disjoint A T := by
      simp only [subset_iff, mem_sdiff, mem_univ, true_and, disjoint_left]
    rw [he, and_comm]
  have h := card_filter_add_card_filter_not (s := full α k) (fun A => Disjoint A T)
  rw [hdis, card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ,
    show (full α k).card = (Fintype.card α).choose k by simp [full]] at h
  unfold hits
  omega

omit hd in
private theorem slice_hit (A : Family α) (hne : A.Nonempty)
    (hu : ∀ L ∈ A, L.card = s) (k : ℕ) :
    avg k (hit A) =
      (((Fintype.card α).choose k - (Fintype.card α - s).choose k : ℕ) : ℝ) /
        (Fintype.card α).choose k := by
  have he : (∑ E ∈ full α k, (hits A E : ℝ)) =
      (A.card : ℝ) * (((Fintype.card α).choose k - (Fintype.card α - s).choose k : ℕ) : ℝ) := by
    calc
      _ = ∑ E ∈ full α k, ∑ L ∈ A, if ¬ Disjoint E L then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun E _ => ?_
        simp_rw [disjoint_comm (a := E)]
        rw [sum_boole, hits]
      _ = ∑ L ∈ A, (hits (full α k) L : ℝ) := by
        rw [sum_comm]
        exact sum_congr rfl fun L _ => sum_boole _ _
      _ = _ := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun L hl => ?_
        rw [full_hits, hu L hl]
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  unfold avg hit
  rw [← sum_div, he, mul_comm (A.card : ℝ), mul_div_cancel_right₀ _ ha.ne']

theorem avg_hit (E : Finset α) :
    avg E.card (hit D) = hit (full α s) E := by
  have hs := slice_hit s (full α s) (fair_full D s hd).1
    (fun _ h => (mem_powersetCard.mp h).2) E.card
  rw [slice_hit s D (design_nonempty D s hd) hd.uniform, ← hs]
  have hc : 0 < ((Fintype.card α).choose E.card : ℝ) := by
    exact_mod_cast Nat.choose_pos (card_le_univ E)
  unfold avg
  rw [div_eq_iff hc.ne', mul_comm, ← nsmul_eq_mul,
    ← show (full α E.card).card = (Fintype.card α).choose E.card by simp [full],
    ← sum_const]
  refine sum_congr rfl fun T hT => ?_
  rw [hit, hit, full_hits, full_hits, (mem_powersetCard.mp hT).2]

theorem normalized_rates (E : Finset α) :
    hit D E / prob α s = (E.card : ℝ) - saving D s E / rep α s ∧
    hit (full α s) E / prob α s =
      (E.card : ℝ) - symmSlice (saving D s) E / rep α s := by
  have hr := (rep_pos D s hd).ne'
  have ha (T : Finset α) :
      hit D T / prob α s = (T.card : ℝ) - saving D s T / rep α s := by
    rw [hit, div_div, card_prob D s hd, saving]
    field_simp
    ring
  refine ⟨ha E, ?_⟩
  have hc : 0 < ((Fintype.card α).choose E.card : ℝ) := by
    exact_mod_cast Nat.choose_pos (card_le_univ E)
  rw [← avg_hit D s hd E, symmSlice, avg, avg, div_right_comm, sum_div]
  have he (T : Finset α) (ht : T ∈ full α E.card) :
      hit D T / prob α s = (E.card : ℝ) - saving D s T / rep α s := by
    rw [ha, (mem_powersetCard.mp ht).2]
  rw [sum_congr rfl he, sum_sub_distrib, sum_const, nsmul_eq_mul,
    show (full α E.card).card = (Fintype.card α).choose E.card by simp [full],
    ← sum_div, sub_div, mul_comm _ (E.card : ℝ), mul_div_cancel_right₀ _ hc.ne', div_right_comm]

theorem col_univ (h : ℕ) :
    col D h univ = D.card * s.choose h := by
  calc
    _ = ∑ _L ∈ D, s.choose h :=
      sum_congr rfl fun L hL => by rw [inter_univ, hd.uniform L hL]
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

theorem density_two : density D s 2 = 1 := by
  have he := col_univ D s hd 2
  rw [col_two D s hd, card_univ] at he
  have hs := hd.small
  have hn := hd.proper
  have hc : 0 < ((Fintype.card α).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ Fintype.card α by omega)
  rw [density, ← Nat.cast_mul, ← he, div_self hc.ne']

omit hd [DecidableEq α] in
private theorem density_step (A : Family α) (h : ℕ)
    (hh : h ≤ s) (hn : h < Fintype.card α) :
    density A s (h+1) * (sizeR α - h) = density A s h * ((s : ℝ)-h) := by
  have h0 : 0 < ((Fintype.card α).choose h : ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  have h1 : 0 < ((Fintype.card α).choose (h+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show h+1 ≤ Fintype.card α from hn)
  have hstep (n : ℕ) (hhn : h ≤ n) :
      (n.choose (h+1) : ℝ) * ((h : ℝ)+1) = n.choose h * ((n : ℝ)-h) := by
    have he := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n h)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hhn] at he
    exact he
  have he := hstep (Fintype.card α) hn.le
  have hf := hstep s hh
  unfold density sizeR
  field_simp
  linarith only [congrArg (fun x : ℝ => (A.card : ℝ) * (s.choose (h+1) : ℝ) * x) he,
    congrArg (fun x : ℝ => (A.card : ℝ) * ((Fintype.card α).choose (h+1) : ℝ) * x) hf]

theorem density_three : density D s 3 = tau α s := by
  have hs := hd.small
  have hn := hd.proper
  have hsize : (2 : ℝ) < sizeR α := by
    unfold sizeR
    exact_mod_cast (show 2 < Fintype.card α by omega)
  have he := density_step s D 2 (by omega) (by omega)
  rw [density_two D s hd, Nat.cast_ofNat, one_mul] at he
  exact (eq_div_iff (sub_pos.mpr hsize).ne').mpr he

theorem density_le (h : ℕ) (hh : 2 ≤ h) (hn : h ≤ Fintype.card α) :
    density D s h ≤ 1 / (rep α s)^(h-2) := by
  have hpos := rep_pos D s hd
  induction h, hh using Nat.le_induction with
  | base => simp [density_two D s hd]
  | succ h hh ih =>
    have hr := rep_ge D s hd
    have hs : (3 : ℝ) ≤ s := by exact_mod_cast hd.small
    by_cases hhs : h ≤ s
    · have he := density_step s D h hhs hn
      have hn' : (h : ℝ) < sizeR α := by
        unfold sizeR
        exact_mod_cast (show h < Fintype.card α from hn)
      have hs' : (h : ℝ) ≤ s := by exact_mod_cast hhs
      have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
      have hb : ((s : ℝ)-h) * rep α s ≤ sizeR α - h := by
        linarith only [rep_mul D s hd,
          mul_nonneg (show 0 ≤ (h : ℝ)-1 by linarith only [hh'])
            (show 0 ≤ rep α s - 1 by linarith only [hs, hr])]
      have hm : density D s h * ((s : ℝ)-h) ≤
          (1 / (rep α s)^(h-2)) * ((s : ℝ)-h) :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.mpr hs')
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr hn')).mp
      rw [he, show h+1-2 = h-2+1 by omega, pow_succ]
      refine hm.trans ?_
      field_simp
      linarith only [hb]
    · rw [density, Nat.choose_eq_zero_of_lt (show s < h+1 by omega),
        Nat.cast_zero, mul_zero, zero_div]
      positivity

private theorem sum_col (k h : ℕ) (hh : h ≤ k) :
    (∑ E ∈ full α k, col D h E) =
      D.card * s.choose h * (Fintype.card α - h).choose (k-h) := by
  have he (E : Finset α) : col D h E =
      ∑ T ∈ full α h, if T ⊆ E then through D T else 0 := by
    rw [col_through, ← sum_filter]
    have heq : ((full α h).filter (· ⊆ E)) = E.powersetCard h := by
      ext T
      simp [full, and_comm]
    rw [heq]
  simp_rw [he]
  rw [sum_comm, ← col_univ D s hd h, col_through, sum_mul]
  refine sum_congr rfl fun T hT => ?_
  have hhT := (mem_powersetCard.mp hT).2
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, full, card_filter_powersetCard_subset _ _ _
    (subset_univ _) (by rw [hhT]; exact hh), hhT, card_univ, mul_comm]

theorem avg_col (k h : ℕ) (hk : k ≤ Fintype.card α) (hh : 2 ≤ h)
    (hn : h ≤ Fintype.card α) :
    avg k (fun E => (col D h E : ℝ)) = (k.choose h : ℝ) * density D s h ∧
    0 ≤ density D s h ∧ density D s h ≤ 1 / (rep α s)^(h-2) := by
  refine ⟨?_, by unfold density; positivity, density_le D s hd h hh hn⟩
  by_cases hle : h ≤ k
  · have hnk : 0 < ((Fintype.card α).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hnh : 0 < ((Fintype.card α).choose h : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hc := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_mul (n := Fintype.card α) hle)
    rw [Nat.cast_mul, Nat.cast_mul] at hc
    rw [avg, ← Nat.cast_sum, sum_col D s hd k h hle, Nat.cast_mul, Nat.cast_mul, density]
    field_simp
    linarith only [congrArg (fun x : ℝ => (D.card : ℝ) * (s.choose h : ℝ) * x) hc]
  · have hlt : k < h := by omega
    have hz (E : Finset α) (hE : E ∈ full α k) : (col D h E : ℝ) = 0 := by
      have hu := col_le D s hd h hh E
      rw [(mem_powersetCard.mp hE).2, Nat.choose_eq_zero_of_lt hlt] at hu
      rw [le_antisymm hu (Nat.zero_le _), Nat.cast_zero]
    rw [avg, sum_eq_zero hz, zero_div, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]

end
end SteinerTime

#print axioms SteinerTime.col_through
#print axioms SteinerTime.col_two
#print axioms SteinerTime.through_le
#print axioms SteinerTime.col_le
#print axioms SteinerTime.design_nonempty
#print axioms SteinerTime.pencil_count
#print axioms SteinerTime.rep_through
#print axioms SteinerTime.rep_ge
#print axioms SteinerTime.rep_pos
#print axioms SteinerTime.prob_pos
#print axioms SteinerTime.rep_mul
#print axioms SteinerTime.size_bounds
#print axioms SteinerTime.tau_bounds
#print axioms SteinerTime.card_block
#print axioms SteinerTime.card_prob
#print axioms SteinerTime.fair_design
#print axioms SteinerTime.fair_full
#print axioms SteinerTime.avg_hit
#print axioms SteinerTime.normalized_rates
#print axioms SteinerTime.col_univ
#print axioms SteinerTime.density_two
#print axioms SteinerTime.density_three
#print axioms SteinerTime.density_le
#print axioms SteinerTime.avg_col
