import WalkNetwork

/-! Boundary estimates for first-step subsolutions, with no probabilistic hypotheses. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] (G : Graph α)

omit [DecidableEq α] in
lemma lower_drift {f g : α → ℝ} {x : α} (hx : g x = f x)
    (hm : ∀ w ∈ G.N x, f w ≤ g w) :
    G.drift g x ≤ G.drift f x := by
  apply sum_le_sum
  intro w hw
  rw [hx]
  linarith [hm w hw]

/-- One step across a boundary costs at most one plus the induced edge mass outside.
This is a bound on any subsolution and avoids invoking a stopping theorem. -/
lemma cross_bound {y x : α} {h : α → ℝ} {S : Finset α} {B : ℝ}
    (e : G.Below y h) (hy : y ∈ S) (hh : ∀ v ∈ S, h v ≤ B)
    (hx : x ∈ G.V \ S) (ha : ∃ z ∈ G.N x, z ∈ S) :
    h x ≤ B + 1 + (G.mass (G.V \ S) : ℝ) := by
  let U := G.V \ S
  let g : α → ℝ := fun v => if v ∈ S then 0 else max (h v - B) 1
  have zero {v} (hv : v ∈ S) : g v = 0 := ite_eq_left hv
  have high {v} (hv : v ∈ U) : 1 ≤ g v := by
    simp only [g, ite_eq_right (mem_sdiff.mp hv).2]
    exact le_max_right _ _
  have nn (v) : 0 ≤ g v := by
    unfold g
    split
    · exact le_rfl
    · exact le_trans zero_le_one (le_max_right _ _)
  have comp (v) : h v - B ≤ g v := by
    unfold g
    split
    · exact sub_nonpos.mpr (hh v ‹_›)
    · exact le_max_left _ _
  have dr (v) (hv : v ∈ U) : G.drift g v ≤ 0 := by
    obtain ⟨hv', hv''⟩ := mem_sdiff.mp hv
    by_cases he : 1 ≤ h v - B
    · have eq : g v = h v - B := by simp [g, hv'', max_eq_left he]
      have hb := G.lower_drift (f := fun i => h i - B) (g := g) (x := v)
        eq (fun w _ => comp w)
      rw [G.drift_shift] at hb
      exact le_trans hb (e.2 v hv' (by rintro rfl; exact hv'' hy))
    · have eq : g v = 1 := by simp [g, hv'', max_eq_right (le_of_not_ge he)]
      apply sum_nonpos
      intro w _
      linarith [nn w]
  have bound : (∑ v ∈ U, ∑ w ∈ G.N v \ U, (g v - g w - 1)) ≤ (G.mass U : ℝ) := by
    have hh' : (∑ v ∈ U, G.drift g v) ≤ 0 := sum_nonpos dr
    rw [G.drift_cut] at hh'
    exact sub_nonpos.mp hh'
  have outside {v w} (hw : w ∈ G.N v \ U) : w ∈ S := by
    by_contra hn
    exact (mem_sdiff.mp hw).2 (mem_sdiff.mpr ⟨G.sub v (mem_sdiff.mp hw).1, hn⟩)
  have hpos (v) (hv : v ∈ U) (w) (hw : w ∈ G.N v \ U) :
      0 ≤ g v - g w - 1 := by
    rw [zero (outside hw)]
    linarith [high hv]
  obtain ⟨z,hz,hz'⟩ := ha
  have hzu : z ∈ G.N x \ U := mem_sdiff.mpr
    ⟨hz, fun hn => (mem_sdiff.mp hn).2 hz'⟩
  have h1 := single_le_sum (hpos x hx) hzu
  have h2 := single_le_sum (f := fun v => ∑ w ∈ G.N v \ U, (g v - g w - 1))
    (fun v hv => sum_nonneg (hpos v hv)) (show x ∈ U from hx)
  have h3 := le_trans (le_trans h1 h2) bound
  rw [zero hz'] at h3
  change h x ≤ B + 1 + (G.mass U : ℝ)
  linarith [comp x]

/-- All neighbors of a vertex are pairwise adjacent. -/
def ClosedClique (y : α) : Prop :=
  ∀ a ∈ G.N y, ∀ b ∈ G.N y, a ≠ b → b ∈ G.N a

/-- If one neighbor has value A, the other neighbors may be raised to A/2
without violating the subsolution inequalities. -/
lemma clique_bound {y s : α} {h : α → ℝ}
    (e : G.Below y h) (hy : y ∈ G.V) (hs : s ∈ G.N y)
    (hd : 2 ≤ G.D y) (hc : G.ClosedClique y) :
    3 * h s ≤ 2 * (G.mass G.V : ℝ) - 4 := by
  by_cases hp : 0 ≤ h s
  swap
  · have hm : G.D y ≤ G.mass G.V := by
      rw [G.mass_all]
      exact single_le_sum (f := G.D) (fun x _ => Nat.zero_le (G.D x)) hy
    have htwo : (2:ℝ) ≤ G.mass G.V := by exact_mod_cast hd.trans hm
    linarith
  let g : α → ℝ := fun v => if v = y then 0 else max (h v) (h s / 2)
  have gz : g y = 0 := ite_eq_left rfl
  have ge (w) : h w ≤ g w := by
    by_cases hw : w = y
    · rw [hw, gz, e.1]
    · simp [g, hw]
  have floor' (w) (hw : w ≠ y) : h s / 2 ≤ g w := by
    simp [g, hw]
  have sub : G.Below y g := by
    refine ⟨gz, ?_⟩
    intro v hv hne
    by_cases he : h s / 2 ≤ h v
    · exact le_trans (G.lower_drift (g := g) (f := h) (x := v)
        (by simp [g, hne, max_eq_left he]) (fun w _ => ge w)) (e.2 v hv hne)
    have eq : g v = h s / 2 := by simp [g, hne, max_eq_right (le_of_not_ge he)]
    have rest (w) (hw : w ≠ y) : g v - g w - 1 ≤ 0 := by
      linarith [floor' w hw]
    by_cases hyy : y ∈ G.N v
    · by_cases hvs : v = s
      · subst v
        apply sum_nonpos
        intro w _
        by_cases hw : w = y
        · rw [hw, gz]
          linarith
        · exact rest w hw
      have hs' := hc v (G.flip hyy) s hs hvs
      have hse : s ∈ (G.N v).erase y :=
        mem_erase.mpr ⟨(G.adj_ne hs).symm, hs'⟩
      unfold drift
      rw [← add_sum_erase _ _ hyy, ← add_sum_erase _ _ hse]
      have rem : (∑ z ∈ ((G.N v).erase y).erase s, (g v - g z - 1)) ≤ 0 :=
        sum_nonpos fun z hz => rest z (mem_erase.mp (mem_erase.mp hz).2).1
      linarith [ge s]
    · apply sum_nonpos
      intro w hw
      exact rest w (by rintro rfl; exact hyy hw)
  have sum := G.target_le hy sub
  have low : h s + h s / 2 ≤ ∑ z ∈ G.N y, g z := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((G.N y).erase s).card by
      rw [card_erase_of_mem hs]
      unfold D at hd
      omega)
    have fn (v) (hv : v ∈ (G.N y).erase s) : 0 ≤ g v :=
      le_trans (by linarith : (0:ℝ) ≤ h s / 2)
        (floor' v (G.adj_ne (mem_erase.mp hv).2).symm)
    rw [← add_sum_erase _ _ hs]
    exact add_le_add (ge s)
      (le_trans (floor' z (G.adj_ne (mem_erase.mp hz).2).symm) (single_le_sum fn hz))
  have castd : (2:ℝ) ≤ G.D y := by exact_mod_cast hd
  linarith

end WalkExtrema.Graph


/-! Bounds for the last two distance layers of a first-step subsolution. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] (G : Graph α)
variable {h : α → ℝ} {y : α}

lemma inner_card {S : Finset α} {x : α} (hx : x ∈ S) :
    (G.N x ∩ S).card + 1 ≤ S.card := by
  have hh : insert x (G.N x ∩ S) ⊆ S := insert_subset hx inter_subset_right
  simpa [G.loop x] using card_le_card hh

lemma drift_parts (h : α → ℝ) (x : α) (S : Finset α) :
    G.drift h x =
      (∑ z ∈ G.N x ∩ S, (h x - h z - 1)) +
      (∑ z ∈ G.N x \ S, (h x - h z - 1)) := by
  unfold drift
  rw [← sum_union (disjoint_left.mpr (by
    intro a ha hb
    exact (mem_sdiff.mp hb).2 (mem_inter.mp ha).2))]
  congr 1
  ext z
  simp
  tauto

/-- Bound the last layer by the maximum on the one preceding it, using a lower
bound on the number of edges back from every vertex. -/
lemma far_estimate {U F : Finset α} {C δ : ℝ}
    (e : G.Below y h) (hu : U ⊆ G.V) (hy : y ∉ U) (hf : F ⊆ U)
    (hn : ∀ x ∈ F, G.N x ⊆ U)
    (hk : ∀ x ∈ F, (G.N x \ F).Nonempty ∧
      (F.card : ℝ) ≤ ((G.N x \ F).card : ℝ) * (δ-1) + 1)
    (hc : ∀ z ∈ U \ F, h z ≤ C) :
    ∀ z ∈ F, h z ≤ C + δ := by
  intro z hz
  obtain ⟨x,hx,hm⟩ := F.exists_max_image h ⟨z,hz⟩
  apply le_trans (hm z hz)
  by_contra! bad
  have a := e.2 x (hu (hf hx)) (by rintro rfl; exact hy (hf hx))
  rw [G.drift_parts h x F] at a
  have b : -((G.N x ∩ F).card : ℝ) ≤ ∑ w ∈ G.N x ∩ F, (h x - h w - 1) := by
    calc
      _ = ∑ _w ∈ G.N x ∩ F, (-1 : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro w hw
        linarith [hm w (mem_inter.mp hw).2]
  have c : ((G.N x \ F).card : ℝ) * (h x - C - 1) ≤
      ∑ w ∈ G.N x \ F, (h x - h w - 1) := by
    calc
      _ = ∑ _w ∈ G.N x \ F, (h x - C - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro w hw
        have hw' : w ∈ U \ F := mem_sdiff.mpr
          ⟨hn x hx (mem_sdiff.mp hw).1, (mem_sdiff.mp hw).2⟩
        linarith [hc w hw']
  obtain ⟨hp,hk'⟩ := hk x hx
  have hd : 0 < ((G.N x \ F).card : ℝ) := by exact_mod_cast card_pos.mpr hp
  have hi : ((G.N x ∩ F).card : ℝ) + 1 ≤ (F.card : ℝ) := by
    exact_mod_cast G.inner_card hx
  linarith [mul_lt_mul_of_pos_left (show δ-1 < h x-C-1 by linarith) hd]

lemma near_estimate {U F : Finset α} {B C δ : ℝ} {x : α}
    (e : G.Below y h) (hu : U ⊆ G.V) (hy : y ∉ U)
    (hb : ∀ w ∈ G.V, w ∉ U → h w ≤ B)
    (hc : ∀ w ∈ U \ F, h w ≤ C) (hf : ∀ w ∈ F, h w ≤ C + δ)
    (hd : 0 ≤ δ) (hx : x ∈ U \ F) (he : h x = C) (ha : (G.N x \ U).Nonempty) :
    C ≤ B + (U.card : ℝ) + (F.card : ℝ)*δ := by
  obtain ⟨hx',_⟩ := mem_sdiff.mp hx
  have hs : (1 : ℝ) ≤ U.card := by exact_mod_cast card_pos.mpr ⟨x,hx'⟩
  by_cases hm : C ≤ B+1
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) hd]
  have a := e.2 x (hu hx') (by rintro rfl; exact hy hx')
  rw [G.drift_parts h x U] at a
  have b : -((G.N x ∩ U).card : ℝ) - (F.card : ℝ)*δ ≤
      ∑ w ∈ G.N x ∩ U, (h x - h w - 1) := by
    let S := G.N x ∩ U
    have card : ((S.filter (· ∈ F)).card : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast card_le_card (show S.filter (· ∈ F) ⊆ F from
        fun _ hw => (mem_filter.mp hw).2)
    calc
      _ ≤ -(S.card : ℝ) - ((S.filter (· ∈ F)).card : ℝ) * δ := by
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right card hd) _
      _ = ∑ w ∈ S, ((-1 : ℝ) - if w ∈ F then δ else 0) := by
        rw [sum_sub_distrib, ← sum_filter]
        simp
      _ ≤ _ := by
        apply sum_le_sum
        intro w hw
        split
        · linarith [hf w ‹_›]
        · have hw' : w ∈ U \ F := mem_sdiff.mpr ⟨(mem_inter.mp hw).2, ‹_›⟩
          linarith [hc w hw']
  obtain ⟨w,hw⟩ := ha
  have cond (v) (hv : v ∈ G.N x \ U) : h v ≤ B :=
    hb v (G.sub _ (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2
  have hne (v) (hv : v ∈ G.N x \ U) : 0 ≤ h x - h v - 1 := by linarith [cond v hv]
  have c := single_le_sum hne hw
  have hi : ((G.N x ∩ U).card : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast G.inner_card hx'
  linarith [cond w hw]

/-- U is the complement of a ball, F is the farthest layer, and U minus F consists
of vertices adjacent to the ball. -/
lemma terminal_estimate {U F : Finset α} {B δ : ℝ}
    (e : G.Below y h) (hu : U ⊆ G.V) (hy : y ∉ U) (hf : F ⊆ U)
    (hn : ∀ x ∈ F, G.N x ⊆ U)
    (hk : ∀ x ∈ F, (G.N x \ F).Nonempty ∧
      (F.card : ℝ) ≤ ((G.N x \ F).card : ℝ) * (δ-1) + 1)
    (hnear : (U \ F).Nonempty)
    (hstep : ∀ x ∈ U \ F, (G.N x \ U).Nonempty)
    (hb : ∀ w ∈ G.V, w ∉ U → h w ≤ B) (hd : 0 ≤ δ) :
    (∀ x ∈ U \ F, h x ≤ B + (U.card : ℝ) + (F.card : ℝ)*δ) ∧
    (∀ x ∈ G.V, h x ≤ B + (U.card : ℝ) + ((F.card : ℝ)+1)*δ) := by
  obtain ⟨x,hx,hm⟩ := (U \ F).exists_max_image h hnear
  have far := G.far_estimate e hu hy hf hn hk hm
  have near := G.near_estimate e hu hy hb hm far hd hx rfl (hstep x hx)
  refine ⟨fun z hz => (hm z hz).trans near, ?_⟩
  intro z hz
  by_cases hzu : z ∈ U
  · by_cases hzf : z ∈ F
    · linarith [far z hzf]
    · linarith [hm z (mem_sdiff.mpr ⟨hzu,hzf⟩)]
  · have hh := hb z hz hzu
    linarith [Nat.cast_nonneg (α := ℝ) U.card, mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) hd]

end WalkExtrema.Graph


/-! Removing a pendant target from a first-step system. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] (G : Graph α)

def drop (y : α) : Graph α where
  V := G.V.erase y
  N x := if x = y then ∅ else (G.N x).erase y
  sub := by
    intro x z hz
    split at hz
    · simp at hz
    · exact mem_erase.mpr ⟨(mem_erase.mp hz).1, G.sub x (mem_erase.mp hz).2⟩
  flip := by
    intro x z hz
    split at hz
    · simp at hz
    next hxy =>
      obtain ⟨hzy,hzx⟩ := mem_erase.mp hz
      rw [ite_eq_right hzy]
      exact mem_erase.mpr ⟨hxy,G.flip hzx⟩
  loop := by
    intro x
    split
    · exact notMem_empty _
    · exact fun hz => G.loop x (mem_erase.mp hz).2

@[simp] lemma drop_vertices (y : α) : (G.drop y).V = G.V.erase y := rfl

lemma drop_neighbors {y x : α} (h : x ≠ y) : (G.drop y).N x = (G.N x).erase y :=
  ite_eq_right h

lemma drop_mass (y : α) : (G.drop y).mass (G.drop y).V = G.mass (G.V.erase y) := by
  rw [G.drop_vertices]
  apply sum_congr rfl
  intro x hx
  rw [G.drop_neighbors (mem_erase.mp hx).1]
  congr 1
  ext z
  simp

lemma mass_split {y : α} (hy : y ∈ G.V) :
    G.mass G.V = G.mass (G.V.erase y) + 2*G.D y := by
  have hd : Disjoint {y} (G.V.erase y) := disjoint_singleton_left.mpr (notMem_erase _ _)
  have hu := G.mass_union hd
  have he : ({y} : Finset α) ∪ G.V.erase y = G.V := by simp [hy]
  have en : G.N y ∩ G.V.erase y = G.N y :=
    inter_eq_left.mpr fun w hw => mem_erase.mpr ⟨(G.adj_ne hw).symm, G.sub y hw⟩
  have hmass : G.mass {y} = 0 := by simp [mass, edges, G.loop y]
  rw [he, hmass, zero_add] at hu
  simpa [edges, D, en] using hu

variable {y z : α}

lemma drop_leaf_other (h : G.N y = {z}) {v : α} (hv : v ≠ y) (hv' : v ≠ z) :
    (G.drop y).N v = G.N v := by
  rw [G.drop_neighbors hv]
  apply erase_eq_of_notMem
  intro hw
  have ht := G.flip hw
  rw [h, mem_singleton] at ht
  exact hv' ht

lemma drop_leaf_reaches (h : G.N y = {z}) (hr : G.Reaches y) : (G.drop y).Reaches z := by
  intro S hS hn hz
  have hs : S ⊆ G.V := Subset.trans hS (erase_subset _ _)
  have hny : y ∉ S := fun hy => (mem_erase.mp (hS hy)).1 rfl
  obtain ⟨v,hv,w,hw,hnw⟩ := hr S hs hn hny
  have hvy : v ≠ y := by rintro rfl; exact hny hv
  have hvz : v ≠ z := by rintro rfl; exact hz hv
  exact ⟨v,hv,w,by rw [G.drop_leaf_other h hvy hvz]; exact hw,hnw⟩

lemma drop_leaf_vertex (h : G.N y = {z}) : z ∈ (G.drop y).V := by
  have hz : z ∈ G.N y := by simp [h]
  exact mem_erase.mpr ⟨(G.adj_ne hz).symm, G.sub y hz⟩

lemma drop_leaf_drift (h : G.N y = {z}) (f : α → ℝ)
    {v : α} (hv : v ∈ (G.drop y).V) (hv' : v ≠ z) :
    (G.drop y).drift (fun w => f w - f z) v = G.drift f v := by
  rw [(G.drop y).drift_shift]
  unfold drift
  rw [G.drop_leaf_other h (mem_erase.mp hv).1 hv']

lemma drop_leaf_below (h : G.N y = {z}) {f : α → ℝ} (e : G.Below y f) :
    (G.drop y).Below z (fun w => f w - f z) := by
  refine ⟨sub_self _, ?_⟩
  intro v hv hv'
  rw [G.drop_leaf_drift h f hv hv']
  exact e.2 v (mem_erase.mp hv).2 (mem_erase.mp hv).1

lemma drop_leaf_sol (h : G.N y = {z}) {f : α → ℝ} (e : G.Solution y f) :
    (G.drop y).Solution z (fun w => f w - f z) := by
  refine ⟨sub_self _, ?_⟩
  intro v hv hv'
  rw [G.drop_leaf_drift h f hv hv']
  exact e.2 v (mem_erase.mp hv).2 (mem_erase.mp hv).1

lemma leaf_cost {f : α → ℝ} (e : G.Solution y f) (h : G.N y = {z}) :
    f z = (G.mass G.V : ℝ) - 1 := by
  have hy := G.mem_of_adj (show z ∈ G.N y by simp [h])
  have ht := G.target_sum hy e
  simp [D,h] at ht
  linarith

end WalkExtrema.Graph
