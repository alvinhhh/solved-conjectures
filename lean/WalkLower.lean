import WalkSystem
import WalkLocal

/-! A short degree-two chain contradicts the proposed threshold unless
there is already a leaf somewhere in the graph. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {y : α}
variable {m k : ℕ} {H : α → α → ℝ}

private lemma excess_arithmetic {M K a b u v : ℝ}
    (hk : 0 ≤ K) (hm : 6*K+5 ≤ M)
    (hs : u+v = 10) (ha : 2*a = 2*M-1+u) (hb : 2*b = 2*M-1+v)
    (hc : a*(1+v) + b*(1+u) ≤ (2*K+2)*((1+u)*(1+v))) : False := by
  have ham : (1+u)*(1+v) ≤ 36 := by
    nlinarith [sq_nonneg (u-v), congrArg (fun z : ℝ => z*z) hs]
  have ha' : a*(1+v)+b*(1+u) = (M-1)*12 + (1+u)*(1+v) := by
    have h₁ := congrArg (fun z : ℝ => z*(1+v)) ha
    have h₂ := congrArg (fun z : ℝ => z*(1+u)) hb
    have h₃ := congrArg (fun z : ℝ => (M-1)*z) hs
    linarith
  have hlim := mul_le_mul_of_nonneg_left ham (show 0 ≤ 2*K+1 by linarith)
  linarith

private lemma two_neighbors {a b u v : α} {f : α → ℝ}
    (hs : G.Sparse m k) (hd : ∀ w ∈ G.V, 2 ≤ G.D w)
    (hn : ∀ w ∈ G.V, 0 ≤ f w)
    (hu : a ∈ G.N u) (hv : b ∈ G.N v) (hab : a ≠ b)
    (eu : (∑ z ∈ G.N u, f z) = (G.D u:ℝ)*(1+f u))
    (ev : (∑ z ∈ G.N v, f z) = (G.D v:ℝ)*(1+f v)) :
    f a*(1+f v)+f b*(1+f u) ≤ (2*(k:ℝ)+2)*((1+f u)*(1+f v)) := by
  have hum := G.mem_of_adj hu
  have hvm := G.mem_of_adj hv
  have fu := hn u hum
  have fv := hn v hvm
  have hbound := hs.excess hd (show ({u,v} : Finset α) ⊆ G.V from
    insert_subset hum (singleton_subset_iff.mpr hvm))
  have hanu : ∀ z ∈ G.N u, 0 ≤ f z := fun z hz => hn z (G.sub u hz)
  have hanv : ∀ z ∈ G.N v, 0 ≤ f z := fun z hz => hn z (G.sub v hz)
  by_cases huv : u = v
  · subst v
    simp only [pair_eq_singleton, sum_singleton, card_singleton] at hbound
    have hdu : (G.D u:ℝ) ≤ 2*(k:ℝ)+2 := by
      exact_mod_cast (by omega : G.D u ≤ 2*k+2)
    have ha : f a+f b ≤ ∑ z ∈ G.N u, f z := add_le_sum hanu hu hv hab
    rw [eu] at ha
    have hl := ha.trans (mul_le_mul_of_nonneg_right hdu (by linarith : 0 ≤ 1+f u))
    linarith [mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ 1+f u)]
  · rw [sum_pair huv, card_eq_two.mpr ⟨u,v,huv,rfl⟩] at hbound
    have hd' : (G.D u:ℝ)+G.D v ≤ 2*(k:ℝ)+2 := by
      exact_mod_cast (by omega : G.D u + G.D v ≤ 2*k+2)
    have ha := single_le_sum hanu hu
    have hb := single_le_sum hanv hv
    rw [eu] at ha
    rw [ev] at hb
    have h₁ := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 1+f v)
    have h₂ := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 1+f u)
    have h₃ := mul_le_mul_of_nonneg_right hd'
      (mul_nonneg (by linarith : 0 ≤ 1+f u) (by linarith : 0 ≤ 1+f v))
    linarith

lemma Sparse.forces_leaf (hs : G.Sparse m k) (hc : G.Connected) (e : G.Hits H)
    (hw : G.Within H (2*(m:ℝ)+1)) : ∃ y ∈ G.V, G.D y = 1 := by
  by_contra hno
  have hd : ∀ v ∈ G.V, 2 ≤ G.D v := by
    intro v hv
    have hp := hs.deg_pos hc hv
    have hne : G.D v ≠ 1 := fun h => hno ⟨v,hv,h⟩
    omega
  obtain ⟨y,hy,hdy,hn⟩ := hs.triple hd
  obtain ⟨a,b,hab,hay⟩ := card_eq_two.mp hdy
  have hav : a ∈ G.N y := by simp [hay]
  have hbv : b ∈ G.N y := by simp [hay]
  obtain ⟨u,huy,hu⟩ := other_neighbor (G.flip hav) (hn a hav)
  obtain ⟨v,hvy,hv⟩ := other_neighbor (G.flip hbv) (hn b hbv)
  have hnu := G.flip (show u ∈ G.N a by simp [hu])
  have hnv := G.flip (show v ∈ G.N b by simp [hv])
  let h : α → ℝ := fun w => H w y
  let f : α → ℝ := fun w => 2*(m:ℝ)+1-h w
  have he : G.Solution y h := e y hy
  have hf : ∀ w ∈ G.V, 0 ≤ f w := fun w hw' => sub_nonneg.mpr (hw w hw' y hy)
  have hsum (w : α) (hw' : w ∈ G.V) (hwy : w ≠ y) :
      (∑ z ∈ G.N w, f z) = (G.D w:ℝ)*(1+f w) := by
    have h1 := he.2 w hw' hwy
    rw [G.drift_expand] at h1
    unfold f
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    change (G.D w : ℝ) * _ - _ = _
    linarith
  have ht := G.target_sum hy he
  rw [hay,sum_pair hab,hdy,hs.count,Nat.cast_mul,Nat.cast_ofNat] at ht
  have ha := drift_pair he (G.adj_ne hav).symm huy.symm hu
  have hb := drift_pair he (G.adj_ne hbv).symm hvy.symm hv
  have hlim : 6*(k:ℝ)+5 ≤ m := by
    have h1 := hs.enough
    have h2 := hs.rank
    exact_mod_cast (by omega : 6*k+5 ≤ m)
  have hbound := two_neighbors hs hd hf hnu hnv hab
    (hsum u (G.mem_of_adj hnu) huy) (hsum v (G.mem_of_adj hnv) hvy)
  refine excess_arithmetic (Nat.cast_nonneg _) hlim
    ?_ ?_ ?_ hbound
  all_goals unfold f; linarith [he.1]

end WalkExtrema.Graph

/-! A leaf at the proposed threshold forces all noncentral edges to be a matching. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y c : α}
variable {m k : ℕ} {h : α → ℝ}

/-- Noncentral endpoints of edges avoiding the center. -/
def active (G : Graph α) (c : α) : Finset α :=
  (G.V.erase c).filter fun x => ((G.N x).erase c).Nonempty

lemma active_other (hx : x ∈ G.active c) {w : α} (hw : w ∈ (G.N x).erase c) :
    w ∈ G.active c := by
  obtain ⟨hwc,hw'⟩ := mem_erase.mp hw
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨hwc, G.sub x hw'⟩, x,
    mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).1, G.flip hw'⟩⟩

lemma active_not_leaf (hx : x ∈ G.active c) (hl : G.N y = {c}) : x ≠ y := by
  rintro rfl
  obtain ⟨w,hw⟩ := (mem_filter.mp hx).2
  simp [hl] at hw

lemma Sparse.active_nonempty (hs : G.Sparse m k) (hc : c ∈ G.V) :
    (G.active c).Nonempty := by
  by_contra hn
  have hem : G.mass (G.V.erase c) = 0 := by
    apply sum_eq_zero
    intro v hv
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨w,hw⟩
    exact hn ⟨v,mem_filter.mpr ⟨hv,w,mem_erase.mpr
      ⟨(mem_erase.mp (mem_inter.mp hw).2).1,(mem_inter.mp hw).1⟩⟩⟩
  have hm := hs.count
  rw [G.mass_split hc,hem] at hm
  have hdeg : G.D c ≤ (G.V.erase c).card := card_le_card
    (fun _ h => mem_erase.mpr ⟨(G.adj_ne h).symm,G.sub c h⟩)
  have he := card_erase_add_one hc
  have hr := hs.rank
  have hk := hs.pos
  omega

lemma active_minimum (hl : G.N y = {c}) (e : G.Solution y h)
    (hx : x ∈ G.active c) (hmin : ∀ w ∈ G.active c, h x ≤ h w) :
    c ∈ G.N x ∧ 2 ≤ G.D x ∧ (G.D x:ℝ) ≤ h x - h c := by
  have hxV := (mem_erase.mp (mem_filter.mp hx).1).2
  have hd := e.2 x hxV (active_not_leaf hx hl)
  have hm : ∀ w ∈ (G.N x).erase c, h x - h w - 1 ≤ -1 :=
    fun w hw => by linarith [hmin w (active_other hx hw)]
  have hsum := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,mul_neg_one] at hsum
  have hp : 0 < ((G.N x).erase c).card := card_pos.mpr (mem_filter.mp hx).2
  have hp' : (0:ℝ) < ((G.N x).erase c).card := by exact_mod_cast hp
  unfold drift at hd
  have hc : c ∈ G.N x := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at hsum hp'
    linarith
  rw [← add_sum_erase _ _ hc] at hd
  have hcard : ((G.N x).erase c).card + 1 = G.D x := card_erase_add_one hc
  have hcard' : (((G.N x).erase c).card:ℝ) + 1 = G.D x := by exact_mod_cast hcard
  exact ⟨hc,by omega,by linarith⟩

lemma Sparse.active_hits (hs : G.Sparse m k) (hl : G.N y = {c}) (e : G.Solution y h) :
    (G.active c).Nonempty ∧ ∀ v ∈ G.active c, 2*(m:ℝ)+1 ≤ h v := by
  have hc := G.sub y (show c ∈ G.N y by simp [hl])
  have hn := hs.active_nonempty hc
  obtain ⟨x,hx,hm⟩ := (G.active c).exists_min_image h hn
  obtain ⟨_,hd,hhh⟩ := active_minimum hl e hx hm
  have hdeg : (2:ℝ) ≤ G.D x := by exact_mod_cast hd
  have hc' := G.leaf_cost e hl
  rw [hs.count,Nat.cast_mul,Nat.cast_ofNat] at hc'
  exact ⟨hn,fun v hv => by linarith [hm v hv]⟩

lemma Sparse.leaf_forces_matching (hs : G.Sparse m k) (hc : G.Connected)
    (hl : G.N y = {c}) (e : G.Solution y h) (hw : ∀ x ∈ G.V, h x ≤ 2*(m:ℝ)+1) :
    G.MatchedStar c := by
  have hcV := G.sub y (show c ∈ G.N y by simp [hl])
  have hu := (hs.active_hits hl e).2
  have he := G.leaf_cost e hl
  rw [hs.count,Nat.cast_mul,Nat.cast_ofNat] at he
  have key (x : α) (hx : x ∈ G.active c) : c ∈ G.N x ∧ G.D x = 2 := by
    have hxV := (mem_erase.mp (mem_filter.mp hx).1).2
    have hb := hw x hxV
    obtain ⟨had,hge,hbound⟩ := active_minimum hl e hx
      (fun v hv => hb.trans (hu v hv))
    have hle : (G.D x:ℝ) ≤ 2 := by linarith
    exact ⟨had,le_antisymm (by exact_mod_cast hle) hge⟩
  refine ⟨hcV,?_⟩
  intro x hx hxc
  by_cases hx' : x ∈ G.active c
  · obtain ⟨had,hdeg⟩ := key x hx'
    obtain ⟨z,hzc,hxz⟩ := other_neighbor had hdeg
    have hm : z ∈ G.N x := by simp [hxz]
    have hz := active_other hx' (mem_erase.mpr ⟨hzc,hm⟩)
    obtain ⟨hcz,hz2⟩ := key z hz
    have heq : G.N z = {c,x} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le (insert_subset hcz (singleton_subset_iff.mpr (G.flip hm)))
      rw [card_eq_two.mpr ⟨c,x,hxc.symm,rfl⟩]
      exact hz2.le
    exact Or.inr ⟨z,hzc,(G.adj_ne hm).symm,hxz,heq⟩
  · have hpos := hs.deg_pos hc hx
    have hsub : G.N x ⊆ {c} := by
      intro z hz
      rw [mem_singleton]
      by_contra hne
      exact hx' (mem_filter.mpr ⟨mem_erase.mpr ⟨hxc,hx⟩, z,mem_erase.mpr ⟨hne,hz⟩⟩)
    exact Or.inl (eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact hpos))

end WalkExtrema.Graph

/-! The least possible worst ordered-pair time, including all equality cases. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y c : α}
variable {m k : ℕ} {h : α → ℝ} {H : α → α → ℝ}

omit [DecidableEq α] in
lemma drift_single (e : G.Solution y h) (hxy : x ≠ y) (he : G.N x = {c}) :
    h x = 1 + h c := by
  have hx := G.mem_of_adj (show c ∈ G.N x by simp [he])
  have hu := e.2 x hx hxy
  rw [drift, he, sum_singleton] at hu
  linarith

lemma Sparse.m_pos (hs : G.Sparse m k) : (1:ℝ) ≤ m := by
  have hk := hs.pos
  have hr := hs.rank
  have he := hs.enough
  exact_mod_cast (by omega : 1 ≤ m)

lemma MatchedStar.center_bound (hp : G.MatchedStar c) (hs : G.Sparse m k)
    (hy : y ∈ G.V) (e : G.Solution y h) :
    h c ≤ 2*(m:ℝ)-1 := by
  by_cases hyc : y = c
  · rw [← hyc,e.1]
    linarith [hs.m_pos]
  rcases hp.2 y hy hyc with hl|⟨z,hzc,hzy,hyz,hz⟩
  · rw [G.leaf_cost e hl,hs.count,Nat.cast_mul,Nat.cast_ofNat]
  have ht := G.target_sum hy e
  rw [degree_pair hzc.symm hyz,hyz,sum_pair hzc.symm,hs.count,Nat.cast_mul,Nat.cast_ofNat] at ht
  have hstep := drift_pair e hzy (Ne.symm hyc) hz
  linarith [hs.m_pos,e.1]

lemma MatchedStar.within (hp : G.MatchedStar c) (hs : G.Sparse m k) (e : G.Hits H) :
    G.Within H (2*(m:ℝ)+1) := by
  intro x hx y hy
  let h : α → ℝ := fun v => H v y
  have he : G.Solution y h := e y hy
  have hcy := hp.center_bound hs hy he
  change h x ≤ _
  by_cases hxc : x = c
  · rw [hxc]
    linarith
  by_cases hxy : x = y
  · rw [hxy,he.1]
    linarith [hs.m_pos]
  rcases hp.2 x hx hxc with hl|⟨z,hzc,hzx,hxz,hz⟩
  · linarith [drift_single he hxy hl]
  have hf := drift_pair he hxy hzc.symm hxz
  by_cases hzy : z = y
  · rw [hzy,he.1] at hf
    linarith [hs.m_pos]
  linarith [drift_pair he hzy (Ne.symm hxc) hz]

lemma Sparse.witness_bound (hs : G.Sparse m k) (hc : G.Connected) (e : G.Hits H)
    (hw : G.Within H (2*(m:ℝ)+1)) :
    (∃ c, G.MatchedStar c) ∧ ∃ x ∈ G.V, ∃ y ∈ G.V, H x y = 2*(m:ℝ)+1 := by
  obtain ⟨y,hy,hdy⟩ := hs.forces_leaf hc e hw
  obtain ⟨c,hl⟩ := card_eq_one.mp hdy
  have he : G.Solution y (fun x => H x y) := e y hy
  refine ⟨⟨c,hs.leaf_forces_matching hc hl he (fun x hx => hw x hx y hy)⟩, ?_⟩
  obtain ⟨⟨x,hx⟩,hu⟩ := hs.active_hits hl he
  have hxV := (mem_erase.mp (mem_filter.mp hx).1).2
  exact ⟨x,hxV,y,hy,le_antisymm (hw x hxV y hy) (hu x hx)⟩

/-- For every connected graph in the prescribed range, some ordered pair
takes at least 2m+1 steps in expectation. All pairs satisfy the reverse bound
exactly for a star with a matching added among the leaves. -/
theorem minimum_hitting_time (hs : G.Sparse m k) (hc : G.Connected) (e : G.Hits H) :
    (∃ x ∈ G.V, ∃ y ∈ G.V, 2*(m:ℝ)+1 ≤ H x y) ∧
    (G.Within H (2*(m:ℝ)+1) ↔ ∃ c, G.MatchedStar c) := by
  refine ⟨?_,fun hw => (hs.witness_bound hc e hw).1, ?_⟩
  · by_contra hn
    have hw : G.Within H (2*(m:ℝ)+1) := by
      intro x hx y hy
      exact le_of_not_ge fun hxy => hn ⟨x,hx,y,hy,hxy⟩
    obtain ⟨x,hx,y,hy,he⟩ := (hs.witness_bound hc e hw).2
    exact hn ⟨x,hx,y,hy,he.ge⟩
  · rintro ⟨c,hp⟩
    exact hp.within hs e

end WalkExtrema.Graph
