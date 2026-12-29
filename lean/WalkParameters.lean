import WalkMaximum

/-! Feasible sizes, triangular intervals and the complete graph. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y : α}
variable {n m k t r ℓ : ℕ}

lemma mass_even (G : Graph α) (S : Finset α) : ∃ m : ℕ, G.mass S = 2*m := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [mass,edges]⟩
  | @insert x S hx ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨m+(G.N x ∩ S).card,by rw [G.mass_insert hx,hm];omega⟩

lemma connected_size (hy : y ∈ G.V) (hr : G.Reaches y) :
    2*G.V.card ≤ G.mass G.V + 2 := by
  have grow (a : ℕ) (S : Finset α) (hS : S ⊆ G.V) (hyS : y ∈ S)
      (hbound : 2*S.card ≤ G.mass S+2) (fuel : G.V.card ≤ S.card+a) :
      2*G.V.card ≤ G.mass G.V + 2 := by
    induction a generalizing S with
    | zero =>
      have eq := eq_of_subset_of_card_le hS (by omega)
      rwa [eq] at hbound
    | succ a ih =>
      by_cases hs : S = G.V
      · rwa [hs] at hbound
      have hn : (G.V \ S).Nonempty := by
        by_contra hn
        exact hs (Subset.antisymm hS
          (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)))
      obtain ⟨v,hv,w,hw,hw'⟩ := hr _ sdiff_subset hn (by simp [hyS])
      have hwS : w ∈ S := by
        by_contra h
        exact hw' (mem_sdiff.mpr ⟨G.sub v hw,h⟩)
      have hcard : 1 ≤ (G.N v ∩ S).card := card_pos.mpr ⟨w,mem_inter.mpr ⟨hw,hwS⟩⟩
      obtain ⟨hvV,hv'⟩ := mem_sdiff.mp hv
      apply ih (insert v S) (insert_subset hvV hS) (mem_insert_of_mem hyS)
      · rw [G.mass_insert hv',card_insert_of_notMem hv']
        omega
      · rw [card_insert_of_notMem hv']
        omega
  exact grow G.V.card {y} (singleton_subset_iff.mpr hy) (by simp)
    (by simp [G.mass_single]) (by omega)

/-- Rank k belongs to a unique block of length t−1, with offset r−1. -/
def Block (k t r : ℕ) : Prop := 1 ≤ r ∧ r < t ∧ 2*k + 3*t = t*t + 2*r

lemma block_exists (k : ℕ) : ∃ t r, Block k t r := by
  induction k with
  | zero => exact ⟨2,1,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨t,r,hr,hrt,he⟩ := ih
    by_cases h : r+1 < t
    · exact ⟨t,r+1,by omega,h,by omega⟩
    · exact ⟨t+1,1,le_rfl,by omega,by nlinarith⟩

lemma block_unique {u s : ℕ} (hb : Block k t r) (hc : Block k u s) : t = u ∧ r = s := by
  have aux (v w a b : ℕ) (hv : Block k v a) (hw : Block k w b) : w ≤ v := by
    obtain ⟨hv₁,hv₂,hv₃⟩ := hv
    obtain ⟨hw₁,hw₂,hw₃⟩ := hw
    by_contra h
    have hx : v+1 ≤ w := by omega
    have hm : v*v + 3*w ≤ w*w + v + 2 := by
      nlinarith only [hx, show 2 ≤ w+v by omega]
    omega
  have htu := le_antisymm (aux _ _ _ _ hc hb) (aux _ _ _ _ hb hc)
  subst u
  have h1 := hb.2.2
  have h2 := hc.2.2
  exact ⟨rfl,by omega⟩

lemma noncomplete_params (hn : 2 ≤ n) (hc : n+k=m+1) (hm : 2*m+n < n*n) :
    ∃ t r ℓ, Block k t r ∧ n=t+1+ℓ ∧ 2*m+t=t*t+2*r+2*ℓ := by
  obtain ⟨t,r,hr,hrt,he⟩ := block_exists k
  have ht : t < n := by
    by_contra h
    have htn : n ≤ t := by omega
    have hx : n*n + 3*t ≤ t*t + 3*n := by
      nlinarith only [htn, show 3 ≤ t+n by omega]
    omega
  exact ⟨t,r,n-(t+1),⟨hr,hrt,he⟩,by omega,by omega⟩

theorem parameterize (hy : y ∈ G.V) (hr : G.Reaches y)
    (hm : G.mass G.V + G.V.card < G.V.card*G.V.card) :
    ∃ t r ℓ, G.HasSize t r ℓ := by
  obtain ⟨m,hc⟩ := G.mass_even G.V
  have hlo := connected_size hy hr
  have hn : 2 ≤ G.V.card := by
    by_contra h
    have hu : G.V.card ≤ 1 := by omega
    nlinarith
  rw [hc] at hm hlo
  obtain ⟨t,r,ℓ,hb,ho,he⟩ := noncomplete_params (m := m) (k := m+1-G.V.card) hn (by omega) hm
  exact ⟨t,r,ℓ,hb.1,hb.2.1,ho,by rw [hc]; exact he⟩

lemma full_adjacency (hm : G.mass G.V + G.V.card = G.V.card*G.V.card)
    (hx : x ∈ G.V) : G.N x = G.V.erase x := by
  have sub : G.N x ⊆ G.V.erase x :=
    fun z hz => mem_erase.mpr ⟨(G.adj_ne hz).symm,G.sub x hz⟩
  apply eq_of_subset_of_card_le sub
  have hcap := G.mass_cap (G.V.erase x)
  have hc := card_erase_add_one hx
  rw [G.mass_split hx, ← hc, D] at hm
  nlinarith

theorem complete_time {h : α → ℝ} (hm : G.mass G.V + G.V.card = G.V.card*G.V.card)
    (hy : y ∈ G.V) (hx : x ∈ G.V) (hne : x ≠ y) (e : G.Solution y h) :
    h x = (G.V.card:ℝ)-1 := by
  have he := clique_drift hx (full_adjacency hm hx) (e.2 x hx hne)
  have ht := G.target_sum hy e
  rw [D, full_adjacency hm hy] at ht
  rw [← add_sum_erase _ _ hy,e.1,zero_add] at he
  have hc : ((G.V.erase y).card : ℝ)+1 = G.V.card := by exact_mod_cast card_erase_add_one hy
  have hm' : (G.mass G.V:ℝ) + G.V.card = (G.V.card:ℝ)*G.V.card := by exact_mod_cast hm
  have hp : (0:ℝ) < G.V.card := by
    exact_mod_cast (card_pos.mpr ⟨x,hx⟩ : 0 < G.V.card)
  apply mul_left_cancel₀ hp.ne'
  linarith

end WalkExtrema.Graph
