import WalkAnswer

/-! Directed hitting times on a star with a matching among the outer vertices. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset

variable {α : Type*} [DecidableEq α] {G : Graph α} {x y c : α}
variable {m : ℕ} {H : α → α → ℝ}

lemma MatchedStar.center_degree (hp : G.MatchedStar c) :
    G.D c + 1 = G.V.card := by
  have hc : G.N c = G.V.erase c := by
    ext z
    constructor
    · exact fun hz => mem_erase.mpr ⟨(G.adj_ne hz).symm, G.sub c hz⟩
    · intro hz
      obtain ⟨hne, hv⟩ := mem_erase.mp hz
      apply G.flip
      rcases hp.2 z hv hne with hl | ⟨a, _, _, ha, _⟩
      · simp [hl]
      · simp [ha]
  rw [D, hc]
  exact card_erase_add_one hp.1

lemma MatchedStar.center_self (hp : G.MatchedStar c) (e : G.Hits H) :
    H c c = 0 :=
  (e c hp.1).1

lemma Hits.center_to_leaf (e : G.Hits H) (hm : G.mass G.V = 2*m)
    (hy : y ∈ G.V) (hl : G.N y = {c}) :
    H c y = 2*(m:ℝ)-1 := by
  have ht := G.leaf_cost (e y hy) hl
  rw [hm, Nat.cast_mul, Nat.cast_ofNat] at ht
  exact ht

/-- The two neighbors of a matched target are the center and its partner. -/
lemma Hits.matched_target (e : G.Hits H) (hm : G.mass G.V = 2*m)
    (hy : y ∈ G.V) (hyx : G.N y = {c,x}) (hxy : G.N x = {c,y}) :
    H c y = 4*(m:ℝ)/3-2 ∧ H x y = 2*(m:ℝ)/3 := by
  have hxc := G.adj_ne (show c ∈ G.N x by simp [hxy])
  have hyc := G.adj_ne (show c ∈ G.N y by simp [hyx])
  have hne := G.adj_ne (show y ∈ G.N x by simp [hxy])
  have he := e y hy
  have ht := G.target_sum hy he
  rw [degree_pair hxc.symm hyx, hyx, sum_pair hxc.symm, hm,
    Nat.cast_mul, Nat.cast_ofNat] at ht
  have hs := drift_pair he hne hyc.symm hxy
  constructor <;> linarith [he.1]

/-- Outside the diagonal and a matched edge, a noncentral start must visit
the center before reaching the target, possibly at the target itself. -/
lemma MatchedStar.via_center (hp : G.MatchedStar c) (e : G.Hits H)
    (hx : x ∈ G.V) (hy : y ∈ G.V) (hxc : x ≠ c) (hxy : x ≠ y)
    (hoff : y = c ∨ y ∉ G.N x) :
    H x y = H c y + G.D x ∧ G.D x ≤ 2 := by
  have he := e y hy
  rcases hp.2 x hx hxc with hl | ⟨z, hzc, _, hxz, hz⟩
  · have hd : G.D x = 1 := by simp [D, hl]
    rw [hd, Nat.cast_one]
    exact ⟨by linarith [drift_single he hxy hl], by decide⟩
  have hzy : z ≠ y := by
    rintro rfl
    exact hoff.elim hzc (fun h => h (by simp [hxz]))
  rw [degree_pair hzc.symm hxz, Nat.cast_ofNat]
  refine ⟨?_, le_rfl⟩
  linarith [drift_pair he hxy hzc.symm hxz, drift_pair he hzy hxc.symm hz]

lemma MatchedStar.center_values (hp : G.MatchedStar c) (hm : G.mass G.V = 2*m)
    (hdc : 2 < G.D c) (e : G.Hits H) (hy : y ∈ G.V) :
    H c y ≤ 2*(m:ℝ)-1 ∧ (H c y = 2*(m:ℝ)-1 ↔ G.D y = 1) := by
  have hmass : G.D c ≤ 2*m := by
    rw [← hm, G.mass_all]
    exact single_le_sum (f := G.D) (fun z _ => Nat.zero_le (G.D z)) hp.1
  have hm' : (3:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (by omega : 3 ≤ 2*m)
  by_cases hyc : y = c
  · subst y
    rw [hp.center_self e]
    exact ⟨by linarith, iff_of_false (by intro h; linarith) (by omega)⟩
  rcases hp.2 y hy hyc with hl | ⟨z, hzc, _, hyz, hz⟩
  · rw [e.center_to_leaf hm hy hl]
    simp [D, hl]
  rw [(e.matched_target hm hy hyz hz).1, degree_pair hzc.symm hyz]
  exact ⟨by linarith, iff_of_false (by intro h; linarith) (by decide)⟩

lemma MatchedStar.pair_values (hp : G.MatchedStar c) (hm : G.mass G.V = 2*m)
    (hn : 4 ≤ G.V.card) (e : G.Hits H) (hx : x ∈ G.V) (hy : y ∈ G.V) :
    H x y ≤ 2*(m:ℝ)+1 ∧ (H x y = 2*(m:ℝ)+1 ↔ G.D x = 2 ∧ G.D y = 1) := by
  have hdc : 2 < G.D c := by
    have hd := hp.center_degree
    omega
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  by_cases hxy : x = y
  · subst x
    have hzero : H y y = 0 := (e y hy).1
    rw [hzero]
    exact ⟨by linarith, iff_of_false (by intro h; linarith) (by omega)⟩
  obtain ⟨hbound, heq⟩ := hp.center_values hm hdc e hy
  by_cases hxc : x = c
  · subst x
    exact ⟨by linarith, iff_of_false (by intro h; linarith) (by omega)⟩
  by_cases hoff : y = c ∨ y ∉ G.N x
  · obtain ⟨hval, hd⟩ := hp.via_center e hx hy hxc hxy hoff
    have hd' : (G.D x : ℝ) ≤ 2 := by exact_mod_cast hd
    refine ⟨by linarith, ?_, ?_⟩
    · intro h
      have hx2 : (G.D x : ℝ) = 2 := by linarith
      exact ⟨by exact_mod_cast hx2, heq.mp (by linarith)⟩
    · rintro ⟨hx2, hy1⟩
      rw [hval, hx2, Nat.cast_ofNat, heq.mpr hy1]
      ring
  have hyc : y ≠ c := fun h => hoff (.inl h)
  have hadj : y ∈ G.N x := by
    by_contra h
    exact hoff (.inr h)
  rcases hp.2 x hx hxc with hl | ⟨z, _, _, hxz, hz⟩
  · rw [hl, mem_singleton] at hadj
    exact (hyc hadj).elim
  rw [hxz, mem_insert, mem_singleton] at hadj
  have hyz : y = z := hadj.resolve_left hyc
  subst z
  rw [(e.matched_target hm hy hz hxz).2, degree_pair (Ne.symm hxc) hz]
  exact ⟨by linarith, iff_of_false (by intro h; linarith) (by omega)⟩

end WalkExtrema.Graph


/-! Realize matched stars down to the minimum feasible order by deleting leaves. -/
namespace WalkExtrema.Graph
open Finset

variable {G : Graph ℕ} {c : ℕ}

private lemma trim_center_adj (hs : G.MatchedStar c) {x : ℕ} (hx : x ∈ G.V)
    (hxc : x ≠ c) : c ∈ G.N x := by
  rcases hs.2 x hx hxc with h | ⟨z, _, _, h, _⟩
  · rw [h]
    exact mem_singleton_self _
  · rw [h]
    exact mem_insert_self _ _

private lemma trim_star_connected (hs : G.MatchedStar c) : G.Connected := by
  intro y hy S hS hne hyS
  by_cases hc : c ∈ S
  · have hyc : y ≠ c := fun e => hyS (e.symm ▸ hc)
    exact ⟨c, hc, y, G.flip (trim_center_adj hs hy hyc), hyS⟩
  · obtain ⟨x, hx⟩ := hne
    have hxc : x ≠ c := fun e => hc (e ▸ hx)
    exact ⟨x, hx, c, trim_center_adj hs (hS hx) hxc, hc⟩

private lemma trim_find_leaf (hs : G.MatchedStar c)
    (hsmall : G.mass G.V < 3 * (G.V.card - 1)) :
    ∃ y ∈ G.V, y ≠ c ∧ G.N y = {c} := by
  by_contra hnone
  have hc : (G.V.erase c).card ≤ G.D c := by
    change (G.V.erase c).card ≤ (G.N c).card
    apply card_le_card
    intro x hx
    obtain ⟨hxc, hxV⟩ := mem_erase.mp hx
    exact G.flip (trim_center_adj hs hxV hxc)
  have hsum : (∑ x ∈ G.V.erase c, G.D x) = ∑ _x ∈ G.V.erase c, (2 : ℕ) := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨hxc, hxV⟩ := mem_erase.mp hx
    rcases hs.2 x hxV hxc with h | ⟨z, hzc, _, h, _⟩
    · exact (hnone ⟨x, hxV, hxc, h⟩).elim
    · exact degree_pair hzc.symm h
  rw [G.mass_all, ← add_sum_erase _ _ hs.1, hsum, sum_const, smul_eq_mul] at hsmall
  rw [card_erase_of_mem hs.1] at hc hsmall
  omega

private lemma trim_drop_star (hs : G.MatchedStar c) {y : ℕ} (hy : G.N y = {c}) :
    (G.drop y).MatchedStar c := by
  refine ⟨G.drop_leaf_vertex hy, ?_⟩
  intro x hx hxc
  rw [G.drop_vertices] at hx
  obtain ⟨hxy, hxV⟩ := mem_erase.mp hx
  rw [G.drop_leaf_other hy hxy hxc]
  rcases hs.2 x hxV hxc with h | ⟨z, hzc, hzx, hxz, hzx'⟩
  · exact Or.inl h
  · have hzy : z ≠ y := by
      intro e
      have hxz' : x ∈ G.N z := by simp [hzx']
      rw [e, hy, mem_singleton] at hxz'
      exact hxc hxz'
    exact Or.inr ⟨z, hzc, hzx, hxz, (G.drop_leaf_other hy hzy hzc).trans hzx'⟩

private lemma trim_star_excess (n m k : ℕ) (hr : n + k = m + 1) (he : 2*k + 1 ≤ n)
    (t : ℕ) (hv : G.V.card = n + t) (hm : G.mass G.V = 2 * (m + t))
    (hs : G.MatchedStar c) :
    ∃ H : Graph ℕ, H.V.card = n ∧ H.mass H.V = 2*m ∧ H.MatchedStar c := by
  induction t generalizing G with
  | zero => exact ⟨G, hv, hm, hs⟩
  | succ t ih =>
    obtain ⟨y, hy, _, hleaf⟩ := trim_find_leaf hs (by omega)
    refine ih (G := G.drop y) ?_ ?_ (trim_drop_star hs hleaf)
    · rw [G.drop_vertices, card_erase_of_mem hy]
      omega
    · have hd : G.D y = 1 := by rw [D, hleaf, card_singleton]
      rw [G.mass_split hy, hd] at hm
      rw [G.drop_mass]
      omega

/-- A star with a matching exists whenever its noncentral vertices fit the matching. -/
theorem exists_trimmed_star (n m k : ℕ) (hk : 1 ≤ k) (hr : n+k=m+1) (he : 2*k+1 ≤ n) :
    ∃ (G : Graph ℕ) (c : ℕ), G.Connected ∧ G.V.card = n ∧ G.mass G.V = 2*m ∧ G.MatchedStar c := by
  obtain ⟨G, c, _, hv, hsp, hs⟩ :=
    BuildMin.exists_matchedStar (n + (13*k + 7)) (m + (13*k + 7)) k hk
      (by omega) (by omega) (by omega)
  obtain ⟨H, hv', hm', hs'⟩ := trim_star_excess n m k hr he (13*k + 7) hv hsp.count hs
  exact ⟨H, c, trim_star_connected hs', hv', hm', hs'⟩

end WalkExtrema.Graph
