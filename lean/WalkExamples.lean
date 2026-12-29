import WalkMaximum
import WalkLower

/-! Construction of a clique with a partial vertex and a pendant path. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset

namespace BuildMax

def clique (t : ℕ) : Graph ℕ where
  V := range t
  N x := if x ∈ range t then (range t).erase x else ∅
  sub := by
    intro x z hz
    split at hz
    · exact (mem_erase.mp hz).2
    · exact (notMem_empty _ hz).elim
  flip := by
    intro x z hz
    split at hz
    next hx =>
      obtain ⟨hne, hz'⟩ := mem_erase.mp hz
      rw [ite_eq_left hz']
      exact mem_erase.mpr ⟨hne.symm, hx⟩
    · exact (notMem_empty _ hz).elim
  loop := by
    intro x
    split
    · exact notMem_erase _ _
    · exact notMem_empty _

lemma clique_neighbors {x t : ℕ} (hx : x ∈ range t) :
    (clique t).N x = (range t).erase x := ite_eq_left hx

lemma clique_connected (t : ℕ) : (clique t).Connected := by
  intro y hy T hsub hT hyT
  obtain ⟨x, hx⟩ := hT
  refine ⟨x, hx, y, ?_, hyT⟩
  have hxv : x ∈ range t := hsub hx
  rw [clique_neighbors hxv]
  exact mem_erase.mpr ⟨fun h => hyT (h.symm ▸ hx), hy⟩

lemma clique_mass (t : ℕ) :
    (clique t).mass (clique t).V + t = t * t := by
  change (∑ x ∈ range t, ((clique t).N x ∩ range t).card) + t = t * t
  calc
    _ = ∑ x ∈ range t, (((clique t).N x ∩ range t).card + 1) := by
      rw [sum_add_distrib]
      simp
    _ = ∑ _x ∈ range t, t := by
      apply sum_congr rfl
      intro x hx
      have hsub : (clique t).N x ⊆ range t := (clique t).sub x
      rw [inter_eq_left.mpr hsub, clique_neighbors hx, card_erase_add_one hx, card_range]
    _ = _ := by simp

variable (G : Graph ℕ) (a : ℕ) (S : Finset ℕ)

/-- Add a fresh vertex with prescribed neighbors in the old graph. -/
def extend (ha : a ∉ G.V) (hs : S ⊆ G.V) : Graph ℕ where
  V := insert a G.V
  N x := (insert a G.V).filter fun z =>
    z ∈ G.N x ∨ (x = a ∧ z ∈ S) ∨ (z = a ∧ x ∈ S)
  sub := fun _ => filter_subset _ _
  flip := by
    intro x z hz
    apply mem_filter.mpr
    rcases (mem_filter.mp hz).2 with h | h | h
    · exact ⟨mem_insert.mpr (Or.inr (G.sub z (G.flip h))), Or.inl (G.flip h)⟩
    · exact ⟨mem_insert.mpr (Or.inl h.1), Or.inr (Or.inr h)⟩
    · exact ⟨mem_insert.mpr (Or.inr (hs h.2)), Or.inr (Or.inl h)⟩
  loop := by
    intro x hx
    rcases (mem_filter.mp hx).2 with h | h | h
    · exact G.loop x h
    · exact ha (h.1 ▸ hs h.2)
    · exact ha (h.1 ▸ hs h.2)

variable (ha : a ∉ G.V) (hs : S ⊆ G.V)

lemma old_edge {x z : ℕ} (hz : z ∈ G.N x) :
    z ∈ (extend G a S ha hs).N x :=
  mem_filter.mpr ⟨mem_insert.mpr (Or.inr (G.sub x hz)), Or.inl hz⟩

lemma new_neighbors : (extend G a S ha hs).N a = S := by
  ext z
  constructor
  · intro hz
    rcases (mem_filter.mp hz).2 with h | h | h
    · exact (ha (G.sub z (G.flip h))).elim
    · exact h.2
    · exact (ha (hs h.2)).elim
  · intro hz
    exact mem_filter.mpr ⟨mem_insert.mpr (Or.inr (hs hz)), Or.inr (Or.inl ⟨rfl, hz⟩)⟩

lemma graph_eq {H K : Graph ℕ} (hv : H.V = K.V) (hn : H.N = K.N) : H = K := by
  rcases H with ⟨v, n, sub₁, flip₁, loop₁⟩
  rcases K with ⟨w, m, sub₂, flip₂, loop₂⟩
  change v = w at hv
  change n = m at hn
  cases hv
  cases hn
  rfl

lemma drop_extend : (extend G a S ha hs).drop a = G := by
  apply graph_eq
  · exact erase_insert ha
  · funext x
    by_cases hx : x = a
    · subst x
      ext z
      have hz : z ∉ G.N a := fun h => ha (G.sub z (G.flip h))
      simp [drop, hz]
    rw [drop_neighbors _ hx]
    ext z
    constructor
    · intro hz
      obtain ⟨hne, hz'⟩ := mem_erase.mp hz
      rcases (mem_filter.mp hz').2 with h | h | h
      · exact h
      · exact (hx h.1).elim
      · exact (hne h.1).elim
    · intro hz
      exact mem_erase.mpr ⟨fun e => ha (e ▸ G.sub x hz), old_edge G a S ha hs hz⟩

lemma extend_mass :
    (extend G a S ha hs).mass (extend G a S ha hs).V = G.mass G.V + 2 * S.card := by
  have hmem : a ∈ (extend G a S ha hs).V := mem_insert_self _ _
  rw [mass_split _ hmem, ← drop_mass, drop_extend, D, new_neighbors]

lemma extend_connected (hc : G.Connected) (hne : S.Nonempty) :
    (extend G a S ha hs).Connected := by
  intro y hy T hT hneT hyT
  by_contra hcut
  have closed : ∀ x ∈ T, ∀ z ∈ (extend G a S ha hs).N x, z ∈ T := by
    intro x hx z hz
    by_contra hout
    exact hcut ⟨x, hx, z, hz, hout⟩
  obtain ⟨s, hsS⟩ := hne
  have hsa : s ∈ (extend G a S ha hs).N a := by
    rw [new_neighbors]
    exact hsS
  have hmeet : (T ∩ G.V).Nonempty := by
    obtain ⟨x, hx⟩ := hneT
    rcases mem_insert.mp (hT hx) with h | h
    · subst x
      exact ⟨s, mem_inter.mpr ⟨closed a hx s hsa, hs hsS⟩⟩
    · exact ⟨x, mem_inter.mpr ⟨hx, h⟩⟩
  have hall : G.V ⊆ T := by
    intro b hb
    by_contra hbT
    have hout : b ∉ T ∩ G.V := fun h => hbT (mem_inter.mp h).1
    obtain ⟨x, hx, z, hz, hzout⟩ :=
      hc b hb (T ∩ G.V) (fun _ h => (mem_inter.mp h).2) hmeet hout
    exact hzout (mem_inter.mpr
      ⟨closed x (mem_inter.mp hx).1 z (old_edge G a S ha hs hz), G.sub x hz⟩)
  apply hyT
  rcases mem_insert.mp hy with h | h
  · subst y
    exact closed s (hall (hs hsS)) a ((extend G a S ha hs).flip hsa)
  · exact hall h

/-- The source is the first clique vertex missed by the partial vertex.
The target is always the last vertex in the range. -/
lemma build (t r ℓ : ℕ) (hr : 1 ≤ r) (hrt : r < t) :
    ∃ H : Graph ℕ, H.V = range (t + 1 + ℓ) ∧ H.Connected ∧
      H.HasSize t r ℓ ∧ H.Shape r (t + ℓ) r ℓ := by
  induction ℓ with
  | zero =>
    have hf : t ∉ (clique t).V := by simp [clique]
    have hsub : range r ⊆ (clique t).V := by
      intro u hu
      exact mem_range.mpr (lt_trans (mem_range.mp hu) hrt)
    let H := extend (clique t) t (range r) hf hsub
    have hv : H.V = range (t + 1) := (range_add_one (n := t)).symm
    have hn : H.N t = range r := new_neighbors _ _ _ hf hsub
    have hd : H.D t = r := by rw [D, hn, card_range]
    have he : H.V.erase t = range t := erase_insert hf
    refine ⟨H, hv, extend_connected _ _ _ hf hsub (clique_connected t)
      ⟨0, mem_range.mpr hr⟩, ⟨hr, hrt, ?_, ?_⟩, ?_⟩
    · rw [hv, card_range]
    · have hm : H.mass H.V = (clique t).mass (clique t).V + 2 * r := by
        simpa only [card_range] using extend_mass (clique t) t (range r) hf hsub
      rw [hm]
      have hc := clique_mass t
      omega
    · change H.Shape r t r 0
      rw [Shape]
      refine ⟨?_, ?_, ne_of_lt hrt, hd, ?_, ?_⟩
      · rw [hv]
        exact mem_range.mpr (Nat.lt_succ_of_lt hrt)
      · rw [hv]
        exact mem_range.mpr (Nat.lt_succ_self t)
      · simp [hn]
      · rw [he]
        intro u hu v hvu
        apply old_edge (clique t) t (range r) hf hsub
        rw [clique_neighbors hu]
        exact hvu
  | succ j ih =>
    obtain ⟨K, hv, hc, hsize, hshape⟩ := ih
    let b := t + 1 + j
    have hf : b ∉ K.V := by rw [hv]; simp [b]
    have hsub : {t + j} ⊆ K.V := by
      apply singleton_subset_iff.mpr
      rw [hv, mem_range]
      omega
    let H := extend K b {t + j} hf hsub
    have hv' : H.V = range (t + 1 + (j + 1)) := by
      change insert b K.V = range (b + 1)
      rw [range_add_one, hv]
    refine ⟨H, hv', extend_connected _ _ _ hf hsub hc (singleton_nonempty _),
      ⟨hr, hrt, ?_, ?_⟩, ?_⟩
    · rw [hv', card_range]
    · have hm : H.mass H.V = K.mass K.V + 2 := by
        simpa only [card_singleton, Nat.mul_one] using extend_mass K b {t + j} hf hsub
      rw [hm]
      have hk := hsize.count
      omega
    · have hb : t + (j + 1) = b := by unfold b; omega
      rw [hb, Shape]
      refine ⟨?_, t + j, new_neighbors K b {t + j} hf hsub, ?_⟩
      · unfold b
        omega
      · have hdrop : H.drop b = K := drop_extend K b {t + j} hf hsub
        rw [hdrop]
        exact hshape

end BuildMax

theorem exists_shape (t r ℓ : ℕ) (hr : 1 ≤ r) (hrt : r < t) :
    ∃ G : Graph ℕ, ∃ x y, G.Connected ∧ G.HasSize t r ℓ ∧
      x ∈ G.V ∧ y ∈ G.V ∧ G.Shape x y r ℓ := by
  obtain ⟨G, hv, hc, hs, hshape⟩ := BuildMax.build t r ℓ hr hrt
  refine ⟨G, r, t + ℓ, hc, hs, ?_, ?_, hshape⟩
  · rw [hv, mem_range]
    omega
  · rw [hv, mem_range]
    omega

end WalkExtrema.Graph

/-! A star with k disjoint extra edges between its leaves. -/
namespace WalkExtrema.Graph.BuildMin
open Finset

private def partner (k x : ℕ) : ℕ := if x < k then x + k else x - k

private lemma partner_spec {k x : ℕ} (hk : 1 ≤ k) (hx : x < 2*k) :
    partner k x < 2*k ∧ partner k x ≠ x ∧ partner k (partner k x) = x := by
  by_cases h : x < k
  · have h' : ¬ x + k < k := by omega
    simp only [partner, ite_eq_left h, ite_eq_right h']
    omega
  · have h' : x - k < k := by omega
    simp only [partner, ite_eq_right h, ite_eq_left h']
    omega

private def neighbors (c k x : ℕ) : Finset ℕ :=
  if x < 2*k then {c, partner k x}
  else if x < c then {c}
  else if x = c then range c
  else ∅

private lemma mem_neighbors {c k x z : ℕ} (h : 2*k ≤ c) :
    z ∈ neighbors c k x ↔
      (x = c ∧ z < c) ∨ (x < c ∧ z = c) ∨ (x < 2*k ∧ z = partner k x) := by
  unfold neighbors
  split_ifs <;> simp <;> omega

private def starGraph (c k : ℕ) (hk : 1 ≤ k) (h : 2*k ≤ c) : Graph ℕ where
  V := range (c + 1)
  N := neighbors c k
  sub := by
    intro x z hz
    apply mem_range.mpr
    rcases (mem_neighbors h).mp hz with ⟨_, hz'⟩ | ⟨_, rfl⟩ | ⟨hx, rfl⟩
    · omega
    · omega
    · have hp := (partner_spec hk hx).1
      omega
  flip := by
    intro x z hz
    apply (mem_neighbors h).mpr
    rcases (mem_neighbors h).mp hz with ⟨rfl, hz'⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · exact Or.inr (Or.inl ⟨hz', rfl⟩)
    · exact Or.inl ⟨rfl, hx⟩
    · obtain ⟨hp, _, he⟩ := partner_spec hk hx
      exact Or.inr (Or.inr ⟨hp, he.symm⟩)
  loop := by
    intro x hx
    rcases (mem_neighbors h).mp hx with ⟨he, hl⟩ | ⟨hl, he⟩ | ⟨hl, he⟩
    · omega
    · omega
    · exact (partner_spec hk hl).2.1 he.symm

private lemma connected {c k : ℕ} (hk : 1 ≤ k) (h : 2*k ≤ c) :
    (starGraph c k hk h).Connected := by
  intro y hy S hS hne hyS
  by_cases hc : c ∈ S
  · have hyc : y ≠ c := fun e => hyS (e.symm ▸ hc)
    have hyl : y < c + 1 := mem_range.mp hy
    exact ⟨c, hc, y, (mem_neighbors h).mpr (Or.inl ⟨rfl, by omega⟩), hyS⟩
  · obtain ⟨x, hx⟩ := hne
    have hxc : x ≠ c := fun e => hc (e ▸ hx)
    have hxl : x < c + 1 := mem_range.mp (hS hx)
    exact ⟨x, hx, c, (mem_neighbors h).mpr (Or.inr (Or.inl ⟨by omega, rfl⟩)), hc⟩

private lemma matched {c k : ℕ} (hk : 1 ≤ k) (h : 2*k ≤ c) :
    (starGraph c k hk h).MatchedStar c := by
  refine ⟨mem_range.mpr (Nat.lt_succ_self c), ?_⟩
  intro x hx hxc
  have hxl : x < c + 1 := mem_range.mp hx
  have hl : x < c := by omega
  by_cases hp : x < 2*k
  · obtain ⟨hz, hzx, he⟩ := partner_spec hk hp
    right
    refine ⟨partner k x, by omega, hzx, ?_, ?_⟩
    · change neighbors c k x = _
      rw [neighbors, ite_eq_left hp]
    · change neighbors c k (partner k x) = _
      rw [neighbors, ite_eq_left hz, he]
  · left
    change neighbors c k x = _
    rw [neighbors, ite_eq_right hp, ite_eq_left hl]

private lemma total_mass {c k : ℕ} (hk : 1 ≤ k) (h : 2*k ≤ c) :
    (starGraph c k hk h).mass (starGraph c k hk h).V = 2 * (c + k) := by
  let G := starGraph c k hk h
  have center : G.D c = c := by
    change (neighbors c k c).card = c
    simp [neighbors, Nat.not_lt.mpr h]
  have leaves : (∑ x ∈ range c, G.D x) =
      ∑ x ∈ range c, (1 + if x < 2*k then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro x hx
    have hl := mem_range.mp hx
    change (neighbors c k x).card = _
    by_cases hp : x < 2*k
    · have hz := (partner_spec hk hp).1
      have hn : c ∉ ({partner k x} : Finset ℕ) := by
        rw [mem_singleton]
        omega
      rw [neighbors, ite_eq_left hp, card_insert_of_notMem hn, card_singleton, ite_eq_left hp]
    · simp [neighbors, hp, hl]
  have paired : (range c).filter (fun x => x < 2*k) = range (2*k) := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [mass_all]
  change (∑ x ∈ range (c + 1), G.D x) = _
  rw [sum_range_succ, center, leaves, sum_add_distrib, ← sum_filter, paired]
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  omega

/-- Realize the prescribed vertex and edge counts by adding a matching to a star. -/
theorem exists_matchedStar (n m k : ℕ) (hk : 1 ≤ k) (hr : n + k = m + 1)
    (hl : 8*k ≤ n + 7) (he : 5*k + 6 ≤ n) :
    ∃ (G : Graph ℕ) (c : ℕ), G.Connected ∧ G.V.card = n ∧ G.Sparse m k ∧ G.MatchedStar c := by
  cases n with
  | zero => omega
  | succ c =>
    have h : 2*k ≤ c := by omega
    have hv : (starGraph c k hk h).V.card = c + 1 := card_range _
    refine ⟨starGraph c k hk h, c, connected hk h, hv, ?_, matched hk h⟩
    refine ⟨hk, ?_, ?_, ?_, ?_⟩
    · rw [total_mass hk h]
      omega
    · rw [hv]
      exact hr
    · rw [hv]
      exact hl
    · rw [hv]
      exact he

end WalkExtrema.Graph.BuildMin
