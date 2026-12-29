import WalkLimits
import Mathlib.Tactic.LinearCombination

/-! A high-degree target whose neighbors form a clique is never extremal
when the core has a nonempty tail. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {y x : α}
variable {t r ℓ : ℕ} {h : α → ℝ}

/-- Cumulative estimate through distance j. -/
def allowance (M : ℝ) (j : ℕ) : ℝ :=
  (j:ℝ) * (M - j) - (M+1)/3

lemma HasSize.mass_lower (hs : G.HasSize t r ℓ) :
    (2:ℝ) + 2*r + 2*ℓ ≤ (G.mass G.V : ℝ) := by
  have ht : (2:ℝ) ≤ t := by
    have hl : 2 ≤ t := by have := hs.pos; have := hs.lt; omega
    exact_mod_cast hl
  rw [hs.total]
  nlinarith

lemma HasSize.score_pos (hs : G.HasSize t r ℓ) : 0 < score t r ℓ := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast hs.pos
  have ht : (r:ℝ)+1 ≤ t := by exact_mod_cast (show r+1 ≤ t from hs.lt)
  have ha : 0 ≤ (t:ℝ)-1 := by linarith
  have hb : 0 ≤ (t:ℝ)^2-1 := by nlinarith
  unfold score
  positivity

lemma HasSize.score_step (hs : G.HasSize t r (ℓ+1)) :
    score t r (ℓ+1) = score t r ℓ + (G.mass G.V : ℝ) - 1 := by
  rw [hs.total]
  simp only [score, Nat.cast_add, Nat.cast_one]
  ring

lemma bound_ball (e : G.Below y h) (hy : y ∈ G.V) (hr : G.Reaches y)
    (hs : G.HasSize t r ℓ) (hd : 2 ≤ G.D y) (hc : G.ClosedClique y)
    {j : ℕ} (hj : 1 ≤ j) (hl : j ≤ ℓ) :
    ∀ x ∈ G.ball y j, h x ≤ allowance (G.mass G.V) j := by
  have hmass := hs.mass_lower
  induction j, hj using Nat.le_induction with
  | base =>
    rw [G.ball_one hy]
    intro x hx
    simp only [allowance, Nat.cast_one, one_mul]
    rcases mem_insert.mp hx with rfl|hxy
    · rw [e.1]
      linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) ℓ]
    · linarith [G.clique_bound e hy hxy hd hc]
  | succ j _ ih =>
    have hi := ih (by omega)
    have hinc : allowance (G.mass G.V) (j+1) =
        allowance (G.mass G.V) j + 1 + (G.mass G.V : ℝ) - 2 * ((j:ℝ)+1) := by
      simp only [allowance, Nat.cast_add, Nat.cast_one]
      ring
    intro x hx
    rw [hinc]
    obtain ⟨hxV, hx'⟩ := G.ball_succ.mp hx
    by_cases hxj : x ∈ G.ball y j
    · have hle : (j:ℝ)+1 ≤ ℓ := by exact_mod_cast hl
      linarith [hi x hxj, Nat.cast_nonneg (α := ℝ) r]
    · have hne : G.ball y j ≠ G.V := fun he => hxj (he.symm ▸ hxV)
      have hcross := G.cross_bound e (G.in_ball hy j) hi (mem_sdiff.mpr ⟨hxV,hxj⟩)
        (hx'.resolve_left hxj)
      have hloss : (G.mass (G.V \ G.ball y j) : ℝ) + 2*((j:ℝ)+1) ≤ G.mass G.V := by
        exact_mod_cast G.ball_loss hy hr hne
      linarith

lemma bound_terminal (e : G.Below y h) (hy : y ∈ G.V) (hr : G.Reaches y)
    (hs : G.HasSize t r ℓ) (hl : 1 ≤ ℓ) (hd : 2 ≤ G.D y) (hc : G.ClosedClique y)
    (hx : x ∈ G.V) :
    h x ≤ allowance (G.mass G.V) ℓ + ((t:ℝ)-1) + ((t:ℝ)/2+1)*((t:ℝ)/2) := by
  have hb := bound_ball e hy hr hs hd hc hl le_rfl
  have ht : (1:ℝ) ≤ t := by exact_mod_cast hs.pos.trans hs.lt.le
  by_cases hfull : G.ball y ℓ = G.V
  · rw [hfull] at hb
    nlinarith [hb x hx]
  let U := G.V \ G.ball y ℓ
  let F := G.V \ G.ball y (ℓ+1)
  have wy : y ∉ U := fun h' => (mem_sdiff.mp h').2 (G.in_ball hy ℓ)
  have hf : F ⊆ U := by
    intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨hv,fun hh => hn (G.ball_step hy ℓ hh)⟩
  have hn : ∀ v ∈ F, G.N v ⊆ U := by
    intro v hv w hw
    exact mem_sdiff.mpr ⟨G.sub v hw,fun hw' =>
      (mem_sdiff.mp hv).2 (G.move hw' (G.flip hw))⟩
  have step : ∀ (j : ℕ) (v : α), v ∈ G.ball y (j+1) → v ∉ G.ball y j →
      (G.N v \ (G.V \ G.ball y j)).Nonempty := by
    intro j v hv hne
    obtain ⟨w, hw, hw'⟩ := (G.ball_succ.mp hv).2.resolve_left hne
    exact ⟨w, mem_sdiff.mpr ⟨hw, fun h' => (mem_sdiff.mp h').2 hw'⟩⟩
  have hk : ∀ v ∈ F, (G.N v \ F).Nonempty ∧
      (F.card : ℝ) ≤ ((G.N v \ F).card : ℝ) * ((F.card:ℝ)-1) + 1 := by
    intro v hv
    obtain ⟨hv',hv''⟩ := mem_sdiff.mp hv
    have hs' : (G.N v \ F).Nonempty := step (ℓ+1) v (by rw [G.last_layer hy hr hs]; exact hv') hv''
    have hp : (1:ℝ) ≤ F.card := by exact_mod_cast (show 1 ≤ F.card from card_pos.mpr ⟨v,hv⟩)
    have hp' : (1:ℝ) ≤ (G.N v \ F).card := by
      exact_mod_cast (show 1 ≤ (G.N v \ F).card from card_pos.mpr hs')
    exact ⟨hs', by nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hp)]⟩
  have hnear : (U \ F).Nonempty := by
    obtain ⟨v,hv,hv'⟩ := G.next_nonempty hy hr hfull
    exact ⟨v,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨G.ball_sub hy (ℓ+1) hv,hv'⟩,
      fun h' => (mem_sdiff.mp h').2 hv⟩⟩
  have hstep : ∀ v ∈ U \ F, (G.N v \ U).Nonempty := by
    intro v hv
    obtain ⟨hu,hf'⟩ := mem_sdiff.mp hv
    obtain ⟨hv',hv''⟩ := mem_sdiff.mp hu
    exact step ℓ v (by by_contra h'; exact hf' (mem_sdiff.mpr ⟨hv',h'⟩)) hv''
  have hout : ∀ v ∈ G.V, v ∉ U → h v ≤ allowance (G.mass G.V) ℓ := by
    intro v hv hv'
    exact hb v (by by_contra h'; exact hv' (mem_sdiff.mpr ⟨hv,h'⟩))
  have hlast := (G.terminal_estimate e sdiff_subset wy hf hn hk hnear hstep hout
    (Nat.cast_nonneg (α := ℝ) F.card)).2 x hx
  obtain ⟨hU,hF⟩ := G.last_width hy hr hs hl hd hfull
  have su : (U.card:ℝ) + 1 ≤ t := by exact_mod_cast (show U.card+1 ≤ t from hU)
  have sf : 2*(F.card:ℝ) ≤ t := by exact_mod_cast hF
  have hsq := mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) F.card)
    (show (F.card:ℝ) ≤ (t:ℝ)/2 by linarith)
  linarith

lemma strict_clique (e : G.Below y h) (hy : y ∈ G.V) (hr : G.Reaches y)
    (hs : G.HasSize t r ℓ) (hl : 1 ≤ ℓ) (hd : 2 ≤ G.D y) (hc : G.ClosedClique y)
    (hx : x ∈ G.V) : h x < score t r ℓ := by
  have hfin := bound_terminal e hy hr hs hl hd hc hx
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hs.pos
  have ht : (r:ℝ)+1 ≤ t := by exact_mod_cast (show r+1 ≤ t from hs.lt)
  have hl' : (1:ℝ) ≤ ℓ := by exact_mod_cast hl
  have hbase : (t:ℝ)+1 ≤ ((t:ℝ)^2-1)/r := by
    apply (le_div_iff₀ (by linarith : (0:ℝ) < r)).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ (t:ℝ)+1) (by linarith : 0 ≤ (t:ℝ)-1-r)]
  rw [allowance, hs.total] at hfin
  unfold score
  nlinarith [sq_nonneg ((t:ℝ)-5)]

end WalkExtrema.Graph

/-! The maximum and its equality condition. The proof works for arbitrary
subsolutions, without first assuming that the graph maximizes a functional. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y z : α}
variable {t r ℓ : ℕ} {h : α → ℝ}

/-- An ordered pair in a clique with an additional partial vertex and a path.
Recursively remove the target leaf. At the last stage the source is one
of the nonneighbors of the partial vertex. -/
def Shape (G : Graph α) (x y : α) (r : ℕ) : ℕ → Prop
  | 0 => x ∈ G.V ∧ y ∈ G.V ∧ x ≠ y ∧ G.D y = r ∧ x ∉ G.N y ∧
      (∀ u ∈ G.V.erase y, (G.V.erase y).erase u ⊆ G.N u)
  | j+1 => x ≠ y ∧ ∃ z, G.N y = {z} ∧ Shape (G.drop y) x z r j

lemma HasSize.remove (hs : G.HasSize t r (ℓ+1)) (hleaf : G.N y = {z}) :
    (G.drop y).HasSize t r ℓ := by
  have hy := G.mem_of_adj (show z ∈ G.N y by simp [hleaf])
  refine ⟨hs.pos, hs.lt, ?_, ?_⟩
  · rw [G.drop_vertices]
    have ho := hs.order
    have he := card_erase_add_one hy
    omega
  · rw [G.drop_mass]
    have hc := hs.count
    rw [G.mass_split hy, show G.D y = 1 by simp [D, hleaf]] at hc
    omega

lemma HasSize.deg_pos (hs : G.HasSize t r ℓ) (hy : y ∈ G.V) (hr : G.Reaches y) :
    1 ≤ G.D y := by
  have hn : (G.V.erase y).Nonempty := by
    apply card_pos.mp
    have he := card_erase_add_one hy
    have ho := hs.order
    have hlt := hs.lt
    omega
  obtain ⟨u,_,w,hw,hw'⟩ := hr _ (erase_subset _ _) hn (notMem_erase _ _)
  have hwy : w = y := by
    by_contra ne
    exact hw' (mem_erase.mpr ⟨ne, G.sub u hw⟩)
  subst w
  exact card_pos.mpr ⟨u,G.flip hw⟩

omit [DecidableEq α] in
private lemma orient (hc : ¬G.ClosedClique y) (h : α → ℝ) :
    ∃ a b, G.Swing y a b ∧ h b ≤ h a := by
  by_contra hn
  apply hc
  intro a ha b hb hab
  by_contra he
  rcases le_total (h b) (h a) with hba|hab'
  · exact hn ⟨a,b,⟨ha,hb,hab,he⟩,hba⟩
  · exact hn ⟨b,a,⟨hb,ha,hab.symm,fun had => he (G.flip had)⟩,hab'⟩

/-- The second induction decreases the target degree, keeping every other
parameter fixed. Equality forces the target identity also for subsolutions. -/
private lemma positive_tail
    (small : ∀ (G' : Graph α) (x' y' : α) (f : α → ℝ),
      G'.HasSize t r ℓ → y' ∈ G'.V → x' ∈ G'.V → G'.Reaches y' → G'.Below y' f →
      f x' ≤ score t r ℓ ∧ (f x' = score t r ℓ → G'.Shape x' y' r ℓ))
    (hs : G.HasSize t r (ℓ+1)) (hy : y ∈ G.V) (hx : x ∈ G.V)
    (hr : G.Reaches y) (e : G.Below y h) (hn : ∀ u, 0 ≤ h u)
    (d : ℕ) (hd : G.D y ≤ d) :
    h x ≤ score t r (ℓ+1) ∧ (h x = score t r (ℓ+1) →
      G.Shape x y r (ℓ+1) ∧ (∑ w ∈ G.N y, h w) + (G.D y : ℝ) = (G.mass G.V : ℝ)) := by
  induction d generalizing G with
  | zero =>
    have := hs.deg_pos hy hr
    omega
  | succ d ih =>
    by_cases hxy : x = y
    · rw [hxy,e.1]
      exact ⟨hs.score_pos.le, fun he => (hs.score_pos.ne' he.symm).elim⟩
    by_cases hk : G.D y = 1
    · obtain ⟨z,hz⟩ := card_eq_one.mp hk
      have hsub := small (G.drop y) x z (fun w => h w - h z) (hs.remove hz)
        (G.drop_leaf_vertex hz) (mem_erase.mpr ⟨hxy,hx⟩)
        (G.drop_leaf_reaches hz hr) (G.drop_leaf_below hz e)
      have ht := G.target_le hy e
      rw [hz, sum_singleton, hk, Nat.cast_one] at ht
      have heq := hs.score_step
      change h x - h z ≤ _ ∧ (h x - h z = _ → _) at hsub
      refine ⟨by linarith [hsub.1], fun he => ?_⟩
      refine ⟨⟨hxy, z, hz, hsub.2 (by linarith)⟩, ?_⟩
      rw [hz, sum_singleton, hk, Nat.cast_one]
      linarith [hsub.1]
    have htwo : 2 ≤ G.D y := by have := hs.deg_pos hy hr; omega
    by_cases hc : G.ClosedClique y
    · have hu := strict_clique e hy hr hs (Nat.succ_pos _) htwo hc hx
      exact ⟨hu.le, fun he => (hu.ne he).elim⟩
    obtain ⟨a,b,s,hle⟩ := orient hc h
    have hs' : s.graph.HasSize t r (ℓ+1) := by
      refine ⟨hs.pos, hs.lt, hs.order, ?_⟩
      rw [s.mass_eq]
      exact hs.count
    have hdeg : s.graph.D y ≤ d := by have := s.y_degree; omega
    obtain ⟨e',hne⟩ := s.improves e hle (hn b)
    have hu := ih hs' hy hx (s.reaches hr) e' hdeg
    exact ⟨hu.1, fun he => (hne.ne (hu.2 he).2).elim⟩

/-- Universal upper bound and the full necessity direction for ordered pairs. -/
theorem upper (hs : G.HasSize t r ℓ) (hy : y ∈ G.V) (hx : x ∈ G.V)
    (hr : G.Reaches y) (e : G.Below y h) :
    h x ≤ score t r ℓ ∧ (h x = score t r ℓ → G.Shape x y r ℓ) := by
  induction ℓ generalizing G x y h with
  | zero =>
    obtain ⟨hu,he⟩ := core_bound hy hx hs e
    refine ⟨hu, fun heq => ?_⟩
    have hne : x ≠ y := by
      intro hxy
      rw [hxy,e.1] at heq
      exact hs.score_pos.ne heq
    obtain ⟨hd,hn⟩ := he heq
    exact ⟨hx,hy,hne,hd,hn,fun _ h' => hs.all_adj hy hd h'⟩
  | succ j ih =>
    have hb := positive_tail (fun _ _ _ _ hs' hy' hx' hr' e' => ih hs' hy' hx' hr' e')
      hs hy hx hr (clip_below e) (fun u => le_max_right _ _) (G.D y) le_rfl
    exact ⟨(le_max_left (h x) 0).trans hb.1, fun he =>
      (hb.2 (le_antisymm hb.1 (he.symm.le.trans (le_max_left (h x) 0)))).1⟩

end WalkExtrema.Graph

/-! Equality in the upper bound, including sufficiency. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y : α}
variable {t r ℓ : ℕ} {h : α → ℝ}

lemma clique_drift {U : Finset α} (hx : x ∈ U)
    (had : G.N x = U.erase x) (hd : G.drift h x = 0) :
    (U.card:ℝ)*h x = ((U.card:ℝ)-1) + ∑ v ∈ U, h v := by
  rw [G.drift_expand, D, had] at hd
  have hc : ((U.erase x).card:ℝ) + 1 = U.card := by exact_mod_cast card_erase_add_one hx
  rw [← add_sum_erase _ _ hx, ← hc]
  linarith

lemma core_attained (hs : G.HasSize t r 0) (e : G.Solution y h)
    (hp : G.Shape x y r 0) : h x = score t r 0 := by
  obtain ⟨hx,hy,hxy,hd,hn,hcl⟩ := hp
  have hot : G.V.card = t+1 := by simpa using hs.order
  have hu : (G.V.erase y).card = t := by
    have h1 := card_erase_add_one hy
    omega
  have ha (u : α) (had : u ∈ G.N y) :
      ((t:ℝ)+1)*h u = (t:ℝ) + ∑ v ∈ G.V, h v := by
    have huv := G.sub y had
    have huy := (G.adj_ne had).symm
    have hn' : G.N u = G.V.erase u := by
      ext v
      constructor
      · exact fun hv => mem_erase.mpr ⟨(G.adj_ne hv).symm,G.sub u hv⟩
      intro hv
      by_cases hvy : v = y
      · exact hvy.symm ▸ G.flip had
      obtain ⟨hvu,hvv⟩ := mem_erase.mp hv
      exact hcl u (mem_erase.mpr ⟨huy,huv⟩)
        (mem_erase.mpr ⟨hvu,mem_erase.mpr ⟨hvy,hvv⟩⟩)
    have he := clique_drift huv hn' (e.2 u huv huy)
    rw [hot,Nat.cast_add,Nat.cast_one] at he
    linarith
  have hss : ((t:ℝ)+1)*(∑ u ∈ G.N y, h u) = (r:ℝ)*((t:ℝ) + ∑ v ∈ G.V, h v) := by
    rw [mul_sum, sum_congr rfl ha, sum_const, nsmul_eq_mul]
    rw [show (G.N y).card = r from hd]
  have hnx : G.N x = (G.V.erase y).erase x := by
    apply Subset.antisymm _ (hcl x (mem_erase.mpr ⟨hxy,hx⟩))
    intro v hv
    refine mem_erase.mpr ⟨(G.adj_ne hv).symm, mem_erase.mpr ⟨?_,G.sub x hv⟩⟩
    rintro rfl
    exact hn (G.flip hv)
  have hxe := clique_drift (mem_erase.mpr ⟨hxy,hx⟩) hnx (e.2 x hx hxy)
  rw [hu] at hxe
  have hsv : (∑ v ∈ G.V, h v) = ∑ v ∈ G.V.erase y, h v := by
    rw [← add_sum_erase _ _ hy,e.1,zero_add]
  have hne := G.target_sum hy e
  rw [hd, hs.total, Nat.cast_zero] at hne
  rw [hsv] at hss
  have htp : (0:ℝ) < t := by exact_mod_cast (Nat.zero_lt_of_lt hs.lt)
  have hrp : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hs.pos)
  simp only [score, Nat.cast_zero, zero_mul, zero_add]
  field_simp
  apply mul_left_cancel₀ htp.ne'
  linear_combination (t+1 : ℝ)*hne - hss + (r:ℝ)*hxe

lemma attained (hs : G.HasSize t r ℓ) (e : G.Solution y h)
    (hp : G.Shape x y r ℓ) : h x = score t r ℓ := by
  induction ℓ generalizing G y h with
  | zero => exact core_attained hs e hp
  | succ j ih =>
    obtain ⟨_,z,hz,hw⟩ := hp
    have hi := ih (hs.remove hz) (G.drop_leaf_sol hz e) hw
    change h x - h z = _ at hi
    linarith [G.leaf_cost e hz, hs.score_step]

/-- Sharp bound at the given order and size, with both directions of equality. -/
theorem maximum_hitting_time (hs : G.HasSize t r ℓ) (hy : y ∈ G.V) (hx : x ∈ G.V)
    (hr : G.Reaches y) (e : G.Solution y h) :
    h x ≤ score t r ℓ ∧ (h x = score t r ℓ ↔ G.Shape x y r ℓ) :=
  ⟨(upper hs hy hx hr e.below).1, (upper hs hy hx hr e.below).2, attained hs e⟩

end WalkExtrema.Graph
