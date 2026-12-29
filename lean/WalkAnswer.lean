import WalkMean
import WalkExamples
import WalkParameters
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

/-! Extremal values of the largest directed mean hitting time. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y : α}
variable {n m k t r ℓ : ℕ}

/-- The largest mean over ordered vertex pairs is exactly a. -/
def Peak (G : Graph α) (a : ℝ) : Prop :=
  G.Within G.mean a ∧ ∃ x ∈ G.V, ∃ y ∈ G.V, G.mean x y = a

lemma peak_exists (hn : G.V.Nonempty) : ∃ a, G.Peak a := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨⟨x,y⟩,h,hmax⟩ := (G.V ×ˢ G.V).exists_max_image
    (fun p => G.mean p.1 p.2) ⟨(z,z),mem_product.mpr ⟨hz,hz⟩⟩
  obtain ⟨hx,hy⟩ := mem_product.mp h
  exact ⟨G.mean x y,fun a ha b hb => hmax (a,b) (mem_product.mpr ⟨ha,hb⟩),x,hx,y,hy,rfl⟩

lemma Peak.unique {a b : ℝ} (ha : G.Peak a) (hb : G.Peak b) : a = b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := ha.2
  obtain ⟨u,hu,v,hv,huv⟩ := hb.2
  exact le_antisymm (hxy.ge.trans (hb.1 x hx y hy)) (huv.ge.trans (ha.1 u hu v hv))

theorem sharp_maximum (hc : G.Connected) (hs : G.HasSize t r ℓ)
    (hx : x ∈ G.V) (hy : y ∈ G.V) :
    G.mean x y ≤ score t r ℓ ∧ (G.mean x y = score t r ℓ ↔ G.Shape x y r ℓ) :=
  maximum_hitting_time hs hy hx (hc y hy) (mean_hits hc y hy)

theorem maximum_equality (hc : G.Connected) (hs : G.HasSize t r ℓ) :
    G.Peak (score t r ℓ) ↔ ∃ x ∈ G.V, ∃ y ∈ G.V, G.Shape x y r ℓ := by
  constructor
  · rintro ⟨_,x,hx,y,hy,hxy⟩
    exact ⟨x,hx,y,hy,(sharp_maximum hc hs hx hy).2.mp hxy⟩
  · rintro ⟨x,hx,y,hy,hxy⟩
    exact ⟨fun _ hu _ hv => (sharp_maximum hc hs hu hv).1,x,hx,y,hy,
      (sharp_maximum hc hs hx hy).2.mpr hxy⟩

/-- Attainment on explicitly constructed graphs, and sharpness over all graphs
with natural number labels. The upper bound itself holds in every universe. -/
theorem maximum_value (t r ℓ : ℕ) (hr : 1 ≤ r) (hrt : r < t) :
    IsGreatest {a : ℝ | ∃ G : Graph ℕ, G.Connected ∧ G.HasSize t r ℓ ∧ G.Peak a}
      (score t r ℓ) := by
  constructor
  · obtain ⟨F,x,y,hc,hs,hx,hy,hxy⟩ := exists_shape t r ℓ hr hrt
    exact ⟨F,hc,hs,(maximum_equality hc hs).mpr ⟨x,hx,y,hy,hxy⟩⟩
  · rintro a ⟨F,hc,hs,_,x,hx,y,hy,hxy⟩
    exact hxy.ge.trans (sharp_maximum hc hs hx hy).1

/-- The possible largest ordered-pair times at a fixed order and edge count. -/
def Values (n m : ℕ) : Set ℝ :=
  {a : ℝ | ∃ G : Graph ℕ, G.Connected ∧ G.V.card = n ∧ G.mass G.V = 2*m ∧ G.Peak a}

theorem maximum_at_size (hn : 2 ≤ n) (hk : n+k = m+1) (hm : 2*m+n < n*n) :
    ∃ t r ℓ, Block k t r ∧ n=t+1+ℓ ∧ IsGreatest (Values n m) (score t r ℓ) := by
  obtain ⟨t,r,ℓ,hb,ho,he⟩ := noncomplete_params hn hk hm
  have hv := maximum_value t r ℓ hb.1 hb.2.1
  refine ⟨t,r,ℓ,hb,ho,?_,?_⟩
  · obtain ⟨F,hc,hs,hp⟩ := hv.1
    have hf := hs.order
    have hm' := hs.count
    exact ⟨F,hc,by omega,by omega,hp⟩
  · rintro a ⟨F,hc,hf,hm',hp⟩
    exact hv.2 ⟨F,hc,⟨hb.1,hb.2.1,by omega,by omega⟩,hp⟩

theorem sharp_minimum (hc : G.Connected) (hs : G.Sparse m k) :
    (∃ x ∈ G.V, ∃ y ∈ G.V, 2*(m:ℝ)+1 ≤ G.mean x y) ∧
    (G.Peak (2*(m:ℝ)+1) ↔ ∃ c, G.MatchedStar c) := by
  obtain ⟨hw,he⟩ := minimum_hitting_time hs hc (mean_hits hc)
  refine ⟨hw,fun h => he.mp h.1, fun h => ?_⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hw
  exact ⟨he.mpr h,x,hx,y,hy,le_antisymm (he.mpr h x hx y hy) hxy⟩

/-- In the minimizing graph the worst ordered pairs are exactly
a matching endpoint followed by an unmatched leaf. -/
theorem minimum_pairs {c : α} (hc : G.Connected) (hs : G.Sparse m k)
    (hp : G.MatchedStar c) (hx : x ∈ G.V) (hy : y ∈ G.V) :
    G.mean x y = 2*(m:ℝ)+1 ↔ G.D x = 2 ∧ G.D y = 1 := by
  have hdc : 2 < G.D c := by
    have hh : G.V.erase c ⊆ G.N c := by
      intro z hz
      obtain ⟨hne,hzv⟩ := mem_erase.mp hz
      apply G.flip
      rcases hp.2 z hzv hne with hl|⟨a,_,_,hz',_⟩
      · simp [hl]
      · simp [hz']
    have h := card_le_card hh
    have hn := hs.enough
    have he := card_erase_add_one hp.1
    unfold D
    omega
  let h : α → ℝ := fun w => G.mean w y
  have e : G.Solution y h := mean_hits hc y hy
  have hcy := hp.center_bound hs hy e
  have eq : h c = 2*(m:ℝ)-1 ↔ G.D y = 1 := by
    by_cases hyc : y = c
    · subst y
      constructor
      · intro hh
        linarith [hs.m_pos,e.1]
      · intro hh
        omega
    rcases hp.2 y hy hyc with hl|⟨z,hzc,hzy,hyz,hz⟩
    · rw [G.leaf_cost e hl,hs.count,Nat.cast_mul,Nat.cast_ofNat]
      simp [D,hl]
    have hd := degree_pair hzc.symm hyz
    have ht := G.target_sum hy e
    rw [hd,hyz,sum_pair hzc.symm,hs.count,Nat.cast_mul,Nat.cast_ofNat] at ht
    have hstep := drift_pair e hzy (Ne.symm hyc) hz
    constructor
    · intro hh
      linarith [hs.m_pos,e.1]
    · intro hh
      omega
  change h x = _ ↔ _
  by_cases hxc : x = c
  · rw [hxc]
    exact iff_of_false (by intro hh; linarith) (by omega)
  by_cases hxy : x = y
  · rw [hxy,e.1]
    exact iff_of_false (by intro hh; linarith [hs.m_pos]) (by omega)
  rcases hp.2 x hx hxc with hl|⟨z,hzc,hzx,hxz,hz⟩
  · have hd : G.D x = 1 := by simp [D,hl]
    exact iff_of_false (by intro hh; linarith [drift_single e hxy hl]) (by omega)
  have hf := drift_pair e hxy hzc.symm hxz
  by_cases hzy : z = y
  · subst z
    have hd := degree_pair (Ne.symm hxc) hz
    exact iff_of_false (by intro hh; linarith [hs.m_pos,e.1]) (by omega)
  rw [degree_pair hzc.symm hxz,and_iff_right rfl,← eq]
  have hg := drift_pair e hzy (Ne.symm hxc) hz
  constructor <;> intro hh <;> linarith

theorem minimum_value (n m k : ℕ) (hk : 1 ≤ k) (hr : n + k = m + 1)
    (hl : 8*k ≤ n+7) (he : 5*k+6 ≤ n) :
    IsLeast (Values n m) (2*(m:ℝ)+1) := by
  constructor
  · obtain ⟨F,c,hc,hn,hs,hstar⟩ := BuildMin.exists_matchedStar n m k hk hr hl he
    exact ⟨F,hc,hn,hs.count,(sharp_minimum hc hs).2.mpr ⟨c,hstar⟩⟩
  · rintro a ⟨F,hc,hn,hm,hp⟩
    have hs : F.Sparse m k := ⟨hk,hm,by omega,by omega,by omega⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := (sharp_minimum hc hs).1
    exact hxy.trans (hp.1 x hx y hy)

theorem complete_mean (hc : G.Connected) (hm : G.mass G.V + G.V.card = G.V.card*G.V.card)
    (hx : x ∈ G.V) (hy : y ∈ G.V) :
    G.mean x y = if x = y then 0 else (G.V.card:ℝ)-1 := by
  split
  · rename_i hxy
    subst x
    exact (mean_hits hc y hy).1
  · rename_i hxy
    exact complete_time (h := fun z => G.mean z y) hm hy hx hxy (mean_hits hc y hy)

theorem complete_peak (hc : G.Connected) (hn : 1 ≤ G.V.card)
    (hm : G.mass G.V + G.V.card = G.V.card*G.V.card) :
    G.Peak ((G.V.card:ℝ)-1) := by
  obtain ⟨z,hz⟩ := card_pos.mp hn
  have hn' : (1:ℝ) ≤ G.V.card := by exact_mod_cast hn
  constructor
  · intro x hx y hy
    rw [complete_mean hc hm hx hy]
    split <;> linarith
  · by_cases h : G.V.card = 1
    · exact ⟨z,hz,z,hz,by rw [complete_mean hc hm hz hz]; simp [h]⟩
    have he := card_erase_add_one hz
    obtain ⟨w,hw⟩ := card_pos.mp (by omega : 0 < (G.V.erase z).card)
    obtain ⟨hne,hw'⟩ := mem_erase.mp hw
    exact ⟨w,hw',z,hz,by rw [complete_mean hc hm hw' hz,ite_eq_right hne]⟩

theorem complete_values (hn : 1 ≤ n) (hm : 2*m+n = n*n) :
    Values n m = {(n:ℝ)-1} := by
  ext a
  constructor
  · rintro ⟨F,hc,hf,he,hp⟩
    have hg : F.mass F.V + F.V.card = F.V.card*F.V.card := by rwa [he,hf]
    have hu := hp.unique (complete_peak hc (by omega) hg)
    rwa [Set.mem_singleton_iff,← hf]
  · intro ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    have hf : (BuildMax.clique n).V.card = n := card_range _
    have hg := BuildMax.clique_mass n
    refine ⟨_,BuildMax.clique_connected n,hf,by omega,?_⟩
    have hp := complete_peak (BuildMax.clique_connected n) (by omega) (by rwa [hf])
    rwa [hf] at hp

/-- The expression in Zhu–Yang 5.5(2), with n = t+1+ℓ. -/
def displayed (t d ℓ : ℕ) : ℝ :=
  1+((t:ℝ)^2-1)/((d:ℝ)-1)+(ℓ:ℝ)*((t:ℝ)+1+ℓ+2*d+(t:ℝ)^2-2*t-3)

/-- Use core degree r in the size equation and r+1 in the displayed expression. -/
theorem shifted_degree (t r ℓ : ℕ) : displayed t (r+1) ℓ = score t r ℓ := by
  unfold displayed score
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  ring

theorem triangular_case (t ℓ : ℕ) :
    score t 1 ℓ = ((ℓ:ℝ)+1)^2 + t*((t:ℝ)-1)*(ℓ+1)+t-1 := by
  simp only [score,Nat.cast_one,div_one]
  ring

/-- At cycle rank four, using core degree two in both places fails
at arbitrarily large orders, even on the prescribed graph. -/
theorem literal_counterexample (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    ∃ G : Graph ℕ, ∃ x y, G.Connected ∧ G.HasSize 4 2 ℓ ∧ G.V.card + 4 = (ℓ+8)+1 ∧
      G.mass G.V = 2*(ℓ+8) ∧ x ∈ G.V ∧ y ∈ G.V ∧ G.Shape x y 2 ℓ ∧
      G.mean x y = 17/2 + (ℓ:ℝ)*(ℓ+16) ∧ displayed 4 2 ℓ < G.mean x y := by
  obtain ⟨G,x,y,hc,hs,hx,hy,hshape⟩ := exists_shape 4 2 ℓ (by decide) (by decide)
  have ho := hs.order
  have hm := hs.count
  refine ⟨G,x,y,hc,hs,by omega,by omega,hx,hy,hshape,?_⟩
  rw [(sharp_maximum hc hs hx hy).2.mpr hshape]
  have hl : (4:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  norm_num [score,displayed]
  constructor <;> linarith

end WalkExtrema.Graph
