import LinkedRotate

/-! A prescribed-start path with many marked vertices. -/
namespace LinkedStar
open Finset
variable {α : Type*} [DecidableEq α]
variable {R : α → α → Prop} {X Y K U P : Finset α} {a y : α} {j : ℕ}

/-- Find a fresh vertex of K using only the number of vertices already used in X. -/
theorem fresh_vertex (hk : K ⊆ X) (h : (P ∩ X).card < K.card) :
    ∃ x ∈ K, x ∉ P := by
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨x,hx,fun hp => hn (mem_inter.mpr ⟨hp,hk hx⟩)⟩

/-- Alternate through two completely joined subsets, beginning at a specified vertex. -/
theorem alternating
    (sym : ∀ u v, R u v → R v u) (hd : Disjoint X Y)
    (hk : K ⊆ X) (hu : U ⊆ Y) (ha : a ∈ K) (hc : ∀ x ∈ K, ∀ u ∈ U, R x u)
    (hj : 0 < j) (hjK : j ≤ K.card) (hjU : j ≤ U.card) :
    ∃ Q u, Path (Step R Y) a Q u ∧ Q ⊆ X ∪ Y ∧ u ∈ Y ∧ (Q ∩ Y).card = j := by
  have stage : ∀ i : ℕ, i < j → ∃ (P : Finset α) (x : α), Path (Step R Y) a P x ∧
      P ⊆ X ∪ Y ∧ x ∈ K ∧ (P ∩ X).card = i + 1 ∧ (P ∩ Y).card = i := by
    intro i
    induction i with
    | zero =>
      intro _
      have hax := hk ha
      have hay := disjoint_left.mp hd hax
      exact ⟨{a},a,.point _,singleton_subset_iff.mpr (mem_union_left Y hax),ha,
        by simp [hax],by simp [hay]⟩
    | succ i ih =>
      intro hi
      obtain ⟨P,x,p,hP,hx,cX,cY⟩ := ih (by omega)
      obtain ⟨u,hU,nu⟩ := fresh_vertex hu (show (P ∩ Y).card < U.card by omega)
      obtain ⟨z,hK,nz⟩ := fresh_vertex hk (show (P ∩ X).card < K.card by omega)
      have hy := hu hU
      have hZ := hk hK
      have hny := disjoint_left.mp hd hZ
      have hnx := disjoint_right.mp hd hy
      have hne : z ≠ u := fun h => hny (h ▸ hy)
      refine ⟨insert z (insert u P),z,
        (p.next nu ⟨hc x hx u hU, Or.inr hy⟩).next (by simp [hne,nz])
          ⟨sym _ _ (hc z hK u hU),Or.inl hy⟩,
        insert_subset (mem_union_left _ hZ) (insert_subset (mem_union_right _ hy) hP),hK,?_,?_⟩
      · rw [insert_inter_of_mem hZ,insert_inter_of_notMem hnx,
          card_insert_of_notMem (show z ∉ P ∩ X from fun h => nz (mem_inter.mp h).1),cX]
      · rw [insert_inter_of_notMem hny,insert_inter_of_mem hy,
          card_insert_of_notMem (show u ∉ P ∩ Y from fun h => nu (mem_inter.mp h).1),cY]
  obtain ⟨P,x,p,hP,hx,_,cY⟩ := stage (j-1) (by omega)
  obtain ⟨u,hU,nu⟩ := fresh_vertex hu (show (P ∩ Y).card < U.card by omega)
  have hy := hu hU
  refine ⟨insert u P,u,p.next nu ⟨hc x hx u hU,Or.inr hy⟩,
    insert_subset (mem_union_right _ hy) hP,hy,?_⟩
  rw [insert_inter_of_mem hy,
    card_insert_of_notMem (show u ∉ P ∩ Y from fun h => nu (mem_inter.mp h).1),cY]
  omega

/-- Stop at the j-th marked vertex. -/
theorem take_marked (p : Path (Step R Y) a P y) (hj : 0 < j)
    (hle : j ≤ (P ∩ Y).card) :
    ∃ Q u, Path (Step R Y) a Q u ∧ Q ⊆ P ∧ u ∈ Y ∧ (Q ∩ Y).card = j := by
  induction p with
  | point =>
    by_cases ha : a ∈ Y
    · have h : (({a} : Finset α) ∩ Y).card = 1 := by simp [ha]
      exact ⟨_,a,.point _,Subset.refl _,ha,by omega⟩
    · simp [ha] at hle
      omega
  | @next z w S p hn he ih =>
    by_cases hc : j ≤ (S ∩ Y).card
    · obtain ⟨Q,u,q,hQ,hu,cq⟩ := ih hc
      exact ⟨Q,u,q,Subset.trans hQ (subset_insert _ _),hu,cq⟩
    have hw : w ∈ Y := by
      by_contra h
      rw [insert_inter_of_notMem h] at hle
      contradiction
    refine ⟨_,w,p.next hn he,Subset.refl _,hw,?_⟩
    rw [insert_inter_of_mem hw,card_insert_of_notMem
      (show w ∉ S ∩ Y from fun h => hn (mem_inter.mp h).1)] at hle ⊢
    omega

variable [DecidableRel R] {d : ℕ}

/-- A marked path with a prescribed starting point under a minimum-degree condition.
The path ends in Y and no two consecutive vertices lie outside Y. -/
theorem rooted_path
    (sym : ∀ u v, R u v → R v u) (irr : ∀ u, ¬ R u u)
    (hd : Disjoint X Y) (hj : 0 < j) (bound : 2 * j ≤ Y.card + 1)
    (hdj : j ≤ d) (ha : a ∈ X) (start : j ≤ (Y.filter (R a)).card)
    (cross : ∀ u ∈ Y, d ≤ (X.filter (R u)).card)
    (total : ∀ u ∈ Y, X.card + j ≤ d + 1 + (X.filter (R u)).card + (Y.filter (R u)).card) :
    ∃ P y, Path (Step R Y) a P y ∧ P ⊆ X ∪ Y ∧ y ∈ Y ∧ (P ∩ Y).card = j := by
  classical
  let family := (X ∪ Y).powerset.filter fun P => ∃ y ∈ Y, Path (Step R Y) a P y
  have init : family.Nonempty := by
    obtain ⟨y,hy⟩ := card_pos.mp (hj.trans_le start)
    obtain ⟨hY,hR⟩ := mem_filter.mp hy
    have hne : y ≠ a := fun h => disjoint_left.mp hd ha (h ▸ hY)
    refine ⟨insert y {a},mem_filter.mpr ⟨mem_powerset.mpr ?_,y,hY,
        (Path.point a).next (by simp [hne]) ⟨hR,Or.inr hY⟩⟩⟩
    exact insert_subset (mem_union_right _ hY) (singleton_subset_iff.mpr (mem_union_left _ ha))
  obtain ⟨P,hP,maximal⟩ := exists_max_image family (fun P => (P ∩ Y).card) init
  obtain ⟨hpw,y,hy,p⟩ := mem_filter.mp hP
  have hsub := mem_powerset.mp hpw
  by_cases hgood : j ≤ (P ∩ Y).card
  · obtain ⟨Q,u,q,hQ,hu,cq⟩ := take_marked p hj hgood
    exact ⟨Q,u,q,Subset.trans hQ hsub,hu,cq⟩
  let U := Y \ P
  let K := X.filter fun x => ∃ u ∈ U, R x u
  have hk : K ⊆ X := filter_subset _ _
  have hu : U ⊆ Y := sdiff_subset
  have cu : j ≤ U.card := by
    dsimp [U]
    rw [card_sdiff]
    omega
  have edge : ∀ u ∈ U, X.filter (R u) ⊆ K := by
    intro u hu' x hx
    obtain ⟨hxX,hux⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxX,u,hu',sym _ _ hux⟩
  have upper := rotation_bound sym irr hd p hsub hy (by
    intro Q u q hQ hU
    exact maximal Q (mem_filter.mpr ⟨mem_powerset.mpr hQ,u,hU,q⟩)) K hk (by
      intro x hx
      obtain ⟨_,u,hu',hxu⟩ := mem_filter.mp hx
      exact ⟨u,(mem_sdiff.mp hu').1,(mem_sdiff.mp hu').2,hxu⟩)
  have ck : K.card ≤ d := by
    have := total y hy
    have := card_sdiff_add_card_eq_card hk
    omega
  have eqK : ∀ u ∈ U, X.filter (R u) = K :=
    fun u h => eq_of_subset_of_card_le (edge u h) (ck.trans (cross u (hu h)))
  obtain ⟨v,hv⟩ := card_pos.mp (hj.trans_le cu)
  have low : d ≤ K.card := eqK v hv ▸ cross v (hu hv)
  have hak : a ∈ K := by
    by_contra h
    have sub : Y.filter (R a) ⊆ P ∩ Y := by
      intro u h'
      obtain ⟨hy',har⟩ := mem_filter.mp h'
      refine mem_inter.mpr ⟨?_,hy'⟩
      by_contra hnu
      exact h (mem_filter.mpr ⟨ha,u,mem_sdiff.mpr ⟨hy',hnu⟩,har⟩)
    have := card_le_card sub
    omega
  apply alternating sym hd hk hu hak _ hj (hdj.trans low) cu
  intro x hx u hu'
  have : x ∈ X.filter (R u) := (eqK u hu').symm ▸ hx
  exact sym _ _ (mem_filter.mp this).2

#print axioms rooted_path
end LinkedStar
