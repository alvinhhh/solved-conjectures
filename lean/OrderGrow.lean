import OrderHalf

namespace DigraphOrder
open Finset
variable {α : Type*} {D : α → α → Prop} {V : Finset α}

def atSize (D : α → α → Prop) (V : Finset α) (m : ℕ) :=
  ∃ S ⊆ V, live D S ∧ S.card = m

def localBound (D : α → α → Prop) (V : Finset α) (m : ℕ) :=
  ∀ A ⊆ V, A.Nonempty → closed D V A → short D A m

theorem atSize_mono {W : Finset α} {m : ℕ} (sub : V ⊆ W) (h : atSize D V m) :
    atSize D W m := by
  obtain ⟨S,t,hs,e⟩ := h
  exact ⟨S,t.trans sub,hs,e⟩

private theorem grow [DecidableEq α] (S : Finset α) (sub : S ⊆ V) (h : live D S) :
    ∃ T ⊆ V, S ⊆ T ∧ live D T ∧ closed D V (V \ T) ∧
      ∀ j, S.card ≤ j → j ≤ T.card → atSize D T j := by
  by_cases hc : closed D V (V \ S)
  · exact ⟨S,sub,Subset.rfl,h,hc,fun _ lo hi => ⟨S,Subset.rfl,h,le_antisymm lo hi⟩⟩
  unfold closed at hc
  push Not at hc
  obtain ⟨x,hx,y,hy,e,hn⟩ := hc
  obtain ⟨xv,xs⟩ := mem_sdiff.mp hx
  have ys : y ∈ S := by_contra fun ne => hn (mem_sdiff.mpr ⟨hy,ne⟩)
  have next : live D (insert x S) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|g
    · exact ⟨y,mem_insert_of_mem ys,e⟩
    obtain ⟨w,hw,ed⟩ := h z g
    exact ⟨w,mem_insert_of_mem hw,ed⟩
  have inc : insert x S ⊆ V := insert_subset xv sub
  obtain ⟨T,tv,st,lt',ct,interval⟩ := grow (insert x S) inc next
  have ts : S ⊆ T := fun _ hm => st (mem_insert_of_mem hm)
  refine ⟨T,tv,ts,lt',ct,?_⟩
  intro j lo hi
  rcases lo.eq_or_lt with he|hl
  · exact ⟨S,ts,h,he⟩
  exact interval j (by rw [card_insert_of_notMem xs]; omega) hi
termination_by V.card - S.card
decreasing_by
  have hi := card_le_card inc
  rw [card_insert_of_notMem xs] at hi ⊢
  omega

private theorem seed [DecidableEq α] (ne : V.Nonempty) (h : two D V)
    {m : ℕ} (loc : localBound D V m) :
    ∃ T ⊆ V, T.Nonempty ∧ closed D V (V \ T) ∧
      ∀ j, min m ((T.card+1)/2) ≤ j → j ≤ T.card → atSize D T j := by
  let p := fun A : Finset α => A ⊆ V ∧ A.Nonempty ∧ closed D V A
  obtain ⟨K,⟨kv,kn,kc⟩,small⟩ := min_set p ⟨V, Subset.rfl, ne, fun _ _ _ hy _ => hy⟩
  have bound : short D K (min m ((K.card+1)/2)) := by
    rcases le_total m ((K.card+1)/2) with hl|hl
    · rw [min_eq_left hl]
      exact loc K kv kn kc
    rw [min_eq_right hl]
    exact half (closed_two h kv kc) kn
  obtain ⟨A,ak,an,al,ab⟩ := bound
  obtain ⟨U,uk,au,ul,uc,rangeU⟩ := grow A ak al
  have eq : U = K := by
    apply eq_of_subset_of_card_le uk
    by_contra! hlt
    have hne := sdiff_nonempty_of_card_lt_card hlt
    have cc : closed D V (K \ U) := fun x hx y hy e =>
      uc x hx y (kc x (mem_sdiff.mp hx).1 y hy e) e
    have sm := small (K \ U) ⟨sdiff_subset.trans kv,hne,cc⟩
    have := card_sdiff_add_card_eq_card uk
    have := card_pos.mpr (an.mono au)
    omega
  subst U
  obtain ⟨T,tv,kt,_,ct,rangeT⟩ := grow K kv ul
  refine ⟨T,tv,kn.mono kt,ct,?_⟩
  intro j hj top
  have := card_le_card kt
  rcases le_total j K.card with low|high
  · exact atSize_mono kt (rangeU j (by omega) low)
  exact rangeT j high top

theorem interpolate (ne : V.Nonempty) (h : two D V)
    {m : ℕ} (pos : 0 < m) (size : m ≤ V.card) (loc : localBound D V m) :
    atSize D V m := by
  classical
  induction V using Finset.strongInductionOn generalizing m with
  | _ V ih =>
    obtain ⟨T,tv,tn,ct,rangeT⟩ := seed ne h loc
    by_cases ht : m ≤ T.card
    · exact atSize_mono tv (rangeT m (min_le_left _ _) ht)
    let U := V \ T
    have uv : U ⊆ V := sdiff_subset
    have total : U.card + T.card = V.card := card_sdiff_add_card_eq_card tv
    have tn' := card_pos.mpr tn
    have un : U.Nonempty := card_pos.mp (by omega)
    have ltV : U ⊂ V := ⟨uv, fun he => by have := card_le_card he; omega⟩
    have hu := closed_two h uv ct
    by_cases big : m ≤ U.card
    · refine atSize_mono uv (ih U ltV un hu pos big ?_)
      intro W wu wn wc
      exact loc W (wu.trans uv) wn fun x hx y hy e => wc x hx y (ct x (wu hx) y hy e) e
    let i := max ((T.card+1)/2) (m-U.card)
    have base : (T.card+1)/2 ≤ i := le_max_left _ _
    have it : i ≤ T.card := by unfold i; omega
    have ju : m-i ≤ U.card := by unfold i; omega
    have low : (U.card+1)/2 ≤ m-i := by unfold i; omega
    have uj := card_pos.mpr un
    have localU : localBound D U (m-i) := by
      intro W wu wn wc
      obtain ⟨Z,sub,nz,lz,sz⟩ := half (closed_two hu wu wc) wn
      have := card_le_card wu
      exact ⟨Z,sub,nz,lz,by omega⟩
    obtain ⟨A,at',al,ac⟩ := rangeT i ((min_le_right _ _).trans base) it
    obtain ⟨B,bu,bl,bc⟩ := ih U ltV un hu (by omega : 0 < m-i) ju localU
    have dis : Disjoint A B := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (bu hb)).2 (at' ha)
    refine ⟨A ∪ B,union_subset (at'.trans tv) (bu.trans uv),?_,?_⟩
    · intro x hx
      rcases mem_union.mp hx with a|b
      · obtain ⟨y,hy,e⟩ := al x a
        exact ⟨y,mem_union_left _ hy,e⟩
      obtain ⟨y,hy,e⟩ := bl x b
      exact ⟨y,mem_union_right _ hy,e⟩
    rw [card_union_of_disjoint dis,ac,bc]
    omega

end DigraphOrder

#print axioms DigraphOrder.atSize
#print axioms DigraphOrder.localBound
#print axioms DigraphOrder.atSize_mono
#print axioms DigraphOrder.interpolate
