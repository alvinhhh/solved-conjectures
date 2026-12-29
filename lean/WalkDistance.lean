import WalkNetwork

/-! Balls around a target, encoded without a shortest-path library. -/
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] (G : Graph α)

def ball (G : Graph α) (y : α) : ℕ → Finset α
  | 0 => {y}
  | j+1 => G.V.filter fun x => x ∈ ball G y j ∨ ∃ v ∈ G.N x, v ∈ ball G y j

@[simp] lemma ball_zero (y : α) : G.ball y 0 = {y} := rfl

lemma ball_succ {j : ℕ} {v y : α} :
    v ∈ G.ball y (j+1) ↔
    v ∈ G.V ∧ (v ∈ G.ball y j ∨ ∃ w ∈ G.N v, w ∈ G.ball y j) := by
  rw [ball, mem_filter]

variable {y : α}

lemma ball_sub (hy : y ∈ G.V) (j : ℕ) : G.ball y j ⊆ G.V := by
  cases j with
  | zero => simpa using hy
  | succ j => exact fun _ hv => (G.ball_succ.mp hv).1

lemma ball_step (hy : y ∈ G.V) (j : ℕ) : G.ball y j ⊆ G.ball y (j+1) :=
  fun _ hv => G.ball_succ.mpr ⟨G.ball_sub hy j hv, Or.inl hv⟩

lemma ball_mono (hy : y ∈ G.V) {i j : ℕ} (h : i ≤ j) : G.ball y i ⊆ G.ball y j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (G.ball_step hy _)

lemma in_ball (hy : y ∈ G.V) (j : ℕ) : y ∈ G.ball y j :=
  G.ball_mono hy (Nat.zero_le j) (by simp)

lemma move {i : ℕ} {x z : α} (hx : x ∈ G.ball y i) (hz : z ∈ G.N x) :
    z ∈ G.ball y (i+1) :=
  G.ball_succ.mpr ⟨G.sub x hz, Or.inr ⟨x,G.flip hz,hx⟩⟩

lemma next_nonempty (hy : y ∈ G.V) (hr : G.Reaches y) {j : ℕ} (hj : G.ball y j ≠ G.V) :
    ∃ z ∈ G.ball y (j+1), z ∉ G.ball y j := by
  have hu : (G.V \ G.ball y j).Nonempty := by
    by_contra hn
    apply hj
    apply Subset.antisymm (G.ball_sub hy j)
    exact fun x hx => by
      by_contra h
      exact hn ⟨x, mem_sdiff.mpr ⟨hx,h⟩⟩
  obtain ⟨x,hx,w,hw,hw'⟩ := hr _ sdiff_subset hu
    (fun h => (mem_sdiff.mp h).2 (G.in_ball hy j))
  have hwj : w ∈ G.ball y j := by
    by_contra hl
    exact hw' (mem_sdiff.mpr ⟨G.sub x hw,hl⟩)
  exact ⟨x, G.move hwj (G.flip hw), (mem_sdiff.mp hx).2⟩

lemma ball_ne_of_le (hy : y ∈ G.V) {i j : ℕ} (h : i ≤ j) (hj : G.ball y j ≠ G.V) :
    G.ball y i ≠ G.V := by
  intro hi
  have hs := G.ball_mono hy h
  rw [hi] at hs
  exact hj (Subset.antisymm (G.ball_sub hy j) hs)

lemma mass_single (x : α) : G.mass {x} = 0 := by
  simp [mass, edges, G.loop x]

lemma mass_insert {S : Finset α} {x : α} (hx : x ∉ S) :
    G.mass (insert x S) = G.mass S + 2 * (G.N x ∩ S).card := by
  have h := G.mass_union (show Disjoint {x} S from disjoint_singleton_left.mpr hx)
  rw [G.mass_single, zero_add] at h
  simpa [edges] using h

lemma card_adj_insert (S : Finset α) (x z : α) :
    (G.N x ∩ insert z S).card ≤ (G.N x ∩ S).card + 1 := by
  have h : G.N x ∩ insert z S ⊆ insert z (G.N x ∩ S) := by
    intro w hw
    obtain ⟨ha,hb⟩ := mem_inter.mp hw
    rcases mem_insert.mp hb with rfl | hr
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨ha,hr⟩)
  exact (card_le_card h).trans (card_insert_le _ _)

/-- Pick one representative from each distance level up to j. The last condition
bounds possible neighbors of a vertex that has not yet entered the ball. -/
lemma representatives (hy : y ∈ G.V) (hr : G.Reaches y) (j : ℕ)
    (hj : ∀ i < j, G.ball y i ≠ G.V) :
    ∃ P ⊆ G.ball y j, P.card = j+1 ∧ G.mass P ≤ 2*j ∧
      (∀ w, (G.N w ∩ P).card ≤ 3) ∧
      (∀ w i, i ≤ j+1 → w ∉ G.ball y i → (G.N w ∩ P).card + i ≤ j+1) := by
  induction j with
  | zero =>
    refine ⟨{y}, Subset.rfl, by simp, by simp [G.mass_single], ?_, ?_⟩
    · intro w
      have h := card_le_card (show G.N w ∩ {y} ⊆ ({y} : Finset α) from inter_subset_right)
      simp only [card_singleton] at h
      omega
    · intro w i hi hw
      have h := card_le_card (show G.N w ∩ {y} ⊆ ({y} : Finset α) from inter_subset_right)
      simp only [card_singleton] at h
      by_cases h0 : i = 0
      · omega
      have h1 : i = 1 := by omega
      subst i
      have hn : y ∉ G.N w := fun h' => hw (G.move (G.in_ball hy 0) (G.flip h'))
      simp [hn]
  | succ j ih =>
    obtain ⟨P,hP,hcard,hm,h3,hout⟩ := ih (fun i hi => hj i (by omega))
    obtain ⟨z,hz,hz'⟩ := G.next_nonempty hy hr (hj j (by omega))
    have hn : z ∉ P := fun h => hz' (hP h)
    refine ⟨insert z P, insert_subset hz (Subset.trans hP (G.ball_step hy j)),
      by rw [card_insert_of_notMem hn, hcard], ?_, ?_, ?_⟩
    · rw [G.mass_insert hn]
      have h := hout z j (by omega) hz'
      omega
    · intro w
      by_cases ha : z ∈ G.N w
      · have hi := G.card_adj_insert P w z
        by_cases h0 : j = 0
        · have hb := card_le_card (show G.N w ∩ P ⊆ P from inter_subset_right)
          omega
        have hw : w ∉ G.ball y (j-1) := by
          intro hx
          have ht := G.move hx ha
          rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at ht
          exact hz' ht
        have ht := hout w (j-1) (by omega) hw
        omega
      · have heq : G.N w ∩ insert z P = G.N w ∩ P := by
          ext v
          by_cases hv : v = z
          · simp [hv, ha]
          · simp [hv]
        rw [heq]
        exact h3 w
    · intro w i hi hw
      by_cases hi' : i ≤ j+1
      · have ht := hout w i hi' hw
        have hu := G.card_adj_insert P w z
        omega
      have hi'' : i = j+1+1 := by omega
      subst i
      have heq : G.N w ∩ insert z P = ∅ := by
        apply eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hvw,hvp⟩ := mem_inter.mp hv
        have hv' : v ∈ G.ball y (j+1) :=
          (insert_subset hz (Subset.trans hP (G.ball_step hy j))) hvp
        exact hw (G.move hv' (G.flip hvw))
      simp [heq]

lemma mass_mono {S T : Finset α} (h : S ⊆ T) : G.mass S ≤ G.mass T := by
  have heq : S ∪ (T \ S) = T := union_sdiff_of_subset h
  have hu := G.mass_union (show Disjoint S (T \ S) from disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  rw [heq] at hu
  omega

lemma ball_loss (hy : y ∈ G.V) (hr : G.Reaches y) {j : ℕ}
    (hj : G.ball y j ≠ G.V) :
    G.mass (G.V \ G.ball y j) + 2*(j+1) ≤ G.mass G.V := by
  induction j with
  | zero =>
    obtain ⟨z,hz,hz'⟩ := G.next_nonempty hy hr hj
    obtain ⟨w,hw,hb⟩ := (G.ball_succ.mp hz).2.resolve_left hz'
    have hwy : w = y := by simpa using hb
    subst w
    have hd : 1 ≤ (G.N y ∩ (G.V \ G.ball y 0)).card :=
      card_pos.mpr ⟨z, mem_inter.mpr ⟨G.flip hw, mem_sdiff.mpr ⟨G.mem_of_adj hw,hz'⟩⟩⟩
    have hn : y ∉ G.V \ G.ball y 0 := fun ha => (mem_sdiff.mp ha).2 (G.in_ball hy 0)
    have hm := G.mass_insert hn
    have hh := G.mass_mono (insert_subset hy (show G.V \ G.ball y 0 ⊆ G.V from sdiff_subset))
    omega
  | succ j ih =>
    have old := ih (G.ball_ne_of_le hy (by omega : j ≤ j+1) hj)
    obtain ⟨z,hz,hz'⟩ := G.next_nonempty hy hr hj
    obtain ⟨w,hw,hb⟩ := (G.ball_succ.mp hz).2.resolve_left hz'
    have hwb : w ∉ G.ball y j := fun ha => hz' (G.move ha (G.flip hw))
    have hd : 1 ≤ (G.N w ∩ (G.V \ G.ball y (j+1))).card :=
      card_pos.mpr ⟨z, mem_inter.mpr ⟨G.flip hw, mem_sdiff.mpr ⟨G.mem_of_adj hw,hz'⟩⟩⟩
    have hn : w ∉ G.V \ G.ball y (j+1) := fun ha => (mem_sdiff.mp ha).2 hb
    have hm := G.mass_insert hn
    have hs : insert w (G.V \ G.ball y (j+1)) ⊆ G.V \ G.ball y j := by
      apply insert_subset (mem_sdiff.mpr ⟨G.sub z hw,hwb⟩)
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun ha => (mem_sdiff.mp hv).2 (G.ball_step hy j ha)⟩
    have hh := G.mass_mono hs
    omega

end WalkExtrema.Graph


/-! Edge budgets for distance layers in graphs of prescribed order and size. -/
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] (G : Graph α)

/-- The order is t+1+ℓ and the number of undirected edges is choose(t,2)+r+ℓ.
The triangular intervals 1 ≤ r < t encode all noncomplete simple connected graphs. -/
structure HasSize (t r ℓ : ℕ) : Prop where
  pos : 1 ≤ r
  lt : r < t
  order : G.V.card = t+1+ℓ
  count : G.mass G.V + t = t*t + 2*r + 2*ℓ

lemma edges_le {S T : Finset α} {k : ℕ}
    (h : ∀ v ∈ S, (G.N v ∩ T).card ≤ k) :
    G.edges S T ≤ S.card * k := by
  calc
    _ ≤ ∑ _v ∈ S, k := sum_le_sum h
    _ = _ := by simp

lemma ball_one {y : α} (hy : y ∈ G.V) : G.ball y 1 = insert y (G.N y) := by
  ext x
  rw [G.ball_succ, mem_insert, G.ball_zero]
  simp only [mem_singleton, exists_eq_right]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl h
    · exact Or.inr (G.flip h)
  · rintro (rfl | h)
    · exact ⟨hy, Or.inl rfl⟩
    · exact ⟨G.sub _ h, Or.inr (G.flip h)⟩

lemma ball_growth {y : α} (hy : y ∈ G.V) (hr : G.Reaches y) (hd : 2 ≤ G.D y)
    {j : ℕ} (hj : G.ball y (j+1) ≠ G.V) : j+3 ≤ (G.ball y (j+1)).card := by
  induction j with
  | zero =>
    rw [G.ball_one hy, card_insert_of_notMem (G.loop y)]
    unfold D at hd
    omega
  | succ j ih =>
    have hp := G.ball_ne_of_le hy (by omega : j+1 ≤ j+1+1) hj
    obtain ⟨v,hv,hv'⟩ := G.next_nonempty hy hr hp
    have hlt := card_le_card (insert_subset hv (G.ball_step hy (j+1)))
    rw [card_insert_of_notMem hv'] at hlt
    have := ih hp
    omega

variable {y : α} {t r ℓ : ℕ}

/-- No vertex lies beyond layer ℓ+2. -/
lemma last_layer (hy : y ∈ G.V) (hr : G.Reaches y) (hs : G.HasSize t r ℓ) :
    G.ball y (ℓ+2) = G.V := by
  by_contra hn
  obtain ⟨P,hP,hc,hm,h3,_⟩ := G.representatives hy hr (ℓ+3)
    (fun _ hi => G.ball_ne_of_le hy (by omega) hn)
  have hPV := Subset.trans hP (G.ball_sub hy _)
  have hd : Disjoint P (G.V \ P) := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have mul := G.mass_union hd
  rw [union_sdiff_of_subset hPV, G.edges_comm] at mul
  have cs := card_sdiff_add_card_eq_card hPV
  have cap := G.mass_cap (G.V \ P)
  have ed := G.edges_le (T := P) (S := G.V \ P) (k := 3) (fun w _ => h3 w)
  have eq : t = (G.V \ P).card + 3 := by have := hs.order; omega
  have he := hs.count
  rw [eq] at he
  nlinarith [hs.pos]

set_option maxHeartbeats 400000 in
lemma last_width (hy : y ∈ G.V) (hr : G.Reaches y) (hs : G.HasSize t r ℓ)
    (hl : 1 ≤ ℓ) (hd : 2 ≤ G.D y) (hn : G.ball y ℓ ≠ G.V) :
    (G.V \ G.ball y ℓ).card < t ∧ 2*(G.V \ G.ball y (ℓ+1)).card ≤ t := by
  obtain ⟨P,hP,hc,hm,h3,hout⟩ := G.representatives hy hr ℓ
    (fun _ hi => G.ball_ne_of_le hy (by omega) hn)
  let Q := G.ball y ℓ
  let U := G.V \ Q
  let E := Q \ P
  let A := G.ball y (ℓ+1) \ Q
  let F := G.V \ G.ball y (ℓ+1)
  have qsub : Q ⊆ G.V := G.ball_sub hy _
  have qnext : Q ⊆ G.ball y (ℓ+1) := G.ball_step hy _
  have qbig : ℓ+2 ≤ Q.card := by
    unfold Q
    cases ℓ with
    | zero => omega
    | succ j => exact G.ball_growth hy hr hd hn
  have hc1 : E.card + P.card = Q.card := card_sdiff_add_card_eq_card hP
  have hc2 : U.card + Q.card = G.V.card := card_sdiff_add_card_eq_card qsub
  have hc3 : A.card + Q.card = (G.ball y (ℓ+1)).card := card_sdiff_add_card_eq_card qnext
  have hc4 : F.card + (G.ball y (ℓ+1)).card = G.V.card :=
    card_sdiff_add_card_eq_card (G.ball_sub hy _)
  have ho := hs.order
  have epos : 1 ≤ E.card := by omega
  have ueq : U.card = A.card + F.card := by omega
  have teq : t = E.card + U.card := by omega
  obtain ⟨u,hu,hun⟩ := G.next_nonempty hy hr hn
  have apos : 1 ≤ A.card := card_pos.mpr ⟨u,mem_sdiff.mpr ⟨hu,hun⟩⟩
  have cross : G.edges U P ≤ A.card := by
    have ha : ∀ w ∈ A, (G.N w ∩ P).card ≤ 1 := by
      intro w hw
      have := hout w ℓ (by omega) (mem_sdiff.mp hw).2
      omega
    have hf : ∀ w ∈ F, (G.N w ∩ P).card ≤ 0 := by
      intro w hw
      have := hout w (ℓ+1) le_rfl (mem_sdiff.mp hw).2
      omega
    have hu' : U = A ∪ F := by
      ext z
      simp only [U,A,F,mem_sdiff,mem_union]
      have hz : z ∈ Q → z ∈ G.ball y (ℓ+1) := fun h => qnext h
      have hv : z ∈ G.ball y (ℓ+1) → z ∈ G.V := fun h => G.ball_sub hy _ h
      tauto
    have dj : Disjoint A F := disjoint_left.mpr fun _ hw hz =>
      (mem_sdiff.mp hz).2 (mem_sdiff.mp hw).1
    rw [hu', G.edges_add dj]
    simpa using Nat.add_le_add (G.edges_le ha) (G.edges_le hf)
  have early : G.edges E (P ∪ U) ≤ E.card * (A.card+2) := by
    apply G.edges_le
    intro w hw
    have huw : G.N w ∩ U ⊆ A := by
      intro z hz
      obtain ⟨hz',hz''⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨G.move (mem_sdiff.mp hw).1 hz', (mem_sdiff.mp hz'').2⟩
    rw [inter_union_distrib_left]
    have hunion := card_union_le (G.N w ∩ P) (G.N w ∩ U)
    by_cases hz : (G.N w ∩ U).Nonempty
    · obtain ⟨z,hz⟩ := hz
      have hw' : w ∉ G.ball y (ℓ-1) := by
        intro hw'
        have hh := G.move hw' (mem_inter.mp hz).1
        rw [Nat.sub_add_cancel hl] at hh
        exact (mem_sdiff.mp (mem_inter.mp hz).2).2 hh
      have hob := hout w (ℓ-1) (by omega) hw'
      have hca := card_le_card huw
      omega
    · rw [not_nonempty_iff_eq_empty.mp hz, union_empty]
      have := h3 w
      omega
  have d1 : Disjoint P U := disjoint_left.mpr fun _ hp hu' => (mem_sdiff.mp hu').2 (hP hp)
  have d2 : Disjoint E (P ∪ U) := by
    apply disjoint_left.mpr
    intro w hw h'
    rcases mem_union.mp h' with h'|h'
    · exact (mem_sdiff.mp hw).2 h'
    · exact (mem_sdiff.mp h').2 (mem_sdiff.mp hw).1
  have vv : E ∪ (P ∪ U) = G.V := by
    rw [← union_assoc, union_comm E P, show P ∪ E = Q from union_sdiff_of_subset hP]
    exact union_sdiff_of_subset qsub
  have mt := G.mass_union d2
  rw [vv, G.mass_union d1, G.edges_comm P U] at mt
  have hmE := G.mass_cap E
  have hmU := G.mass_cap U
  have he := hs.count
  rw [teq] at he
  constructor
  · change U.card < t
    omega
  · change 2 * F.card ≤ t
    by_cases h0 : F.card = 0
    · omega
    have hb : F.card + E.card ≤ E.card * F.card + 1 := by
      have hi : 1 ≤ F.card := by omega
      nlinarith only [hi,epos]
    have budget : (E.card+1) * F.card + r ≤ t + E.card := by
      rw [teq]
      rw [ueq] at hmU he ⊢
      linarith only [hm, mt, hmE, hmU, early, cross, he]
    linarith only [hb,budget,hs.pos]

end WalkExtrema.Graph
