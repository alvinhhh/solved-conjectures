import TrapGame

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
namespace RootGame
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {g : V → V → Prop} {w : V → ℝ}
    {A L T R B S : Finset V} {x a : V}

def Center (g : V → V → Prop) (w : V → ℝ) (x : V) : Prop :=
  ∀ S, Joined g S → x ∉ S → mass w S ≤ 3/2

structure Branch (g : V → V → Prop) (w : V → ℝ) (A : Finset V) (x : V)
    : Prop extends Arm g A x where
  rear : Joined g (univ \ A)
  small : mass w A < 3/2

theorem branch (sym : ∀ ⦃i j⦄, g i j → g j i) (hw : ∀ i, 0 ≤ w i)
    (total : mass w univ = 3) (all : Joined g univ) (absent : ¬ Center g w x) :
    ∃ A, Branch g w A x := by
  have first : ∃ S, Joined g S ∧ x ∉ S ∧ 3/2 < mass w S := by
    by_contra h
    exact absent fun S hj hx ↦ le_of_not_gt fun big ↦ h ⟨S,hj,hx,big⟩
  obtain ⟨S,hS,hx,big⟩ := first
  obtain ⟨H,_,sub,missed,con,anchor⟩ := extend_piece sym hS (subset_univ S) hx
  have eq : (univ : Finset V) \ (univ \ H) = H := by ext; simp
  refine ⟨univ \ H, ⟨mem_sdiff.mpr ⟨mem_univ _,missed⟩, anchor_remainder sym all anchor, ?_⟩,
    by rw [eq]; exact con, ?_⟩
  · intro i hi j e
    by_cases h : j ∈ H
    · exact Or.inr ((anchor j h i (mem_univ i) (sym e)).resolve_left (mem_sdiff.mp hi).2)
    · exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  · linarith only [away w H, mono_mass hw sub, total, big]

omit [Fintype V] in
theorem Arm.separate (h : Arm g A x) (j : Joined g L)
    (out : x ∉ L) {s : V} (sl : s ∈ L) (sa : s ∉ A) : Disjoint L A := by
  by_contra n
  exact sa (h.single j out n sl)

omit [Fintype V] in
/-- Select a heaviest arm, breaking ties by inclusion. -/
theorem select_arm (hw : ∀ t, 0 ≤ w t) (F : V → Finset V) (arms : ∀ i, Arm g (F i) i)
    (alive : S.Nonempty) :
    ∃ s ∈ S, ∀ i ∈ S, mass w (F i) ≤ mass w (F s) ∧
        (i ∉ F s → Disjoint (F s) (F i)) := by
  obtain ⟨u,hu,hm⟩ := exists_max_image S (fun i ↦ mass w (F i)) alive
  let G := S.filter (fun i ↦ mass w (F i) = mass w (F u))
  have um : u ∈ G := mem_filter.mpr ⟨hu,rfl⟩
  obtain ⟨s,hs,hc⟩ := exists_max_image G (fun i ↦ (F i).card) ⟨u,um⟩
  obtain ⟨sm,eq⟩ := mem_filter.mp hs
  refine ⟨s,sm,?_⟩
  intro i hi
  have top : mass w (F i) ≤ mass w (F s) := (hm i hi).trans_eq eq.symm
  refine ⟨top, ?_⟩
  intro no
  by_contra meet
  have ss := (arms i).single (arms s).connected no meet
  have strict : F s ⊂ F i := ⟨ss, fun h ↦ no (h (arms i).root)⟩
  have ig : i ∈ G := mem_filter.mpr ⟨hi,(le_antisymm top (mono_mass hw ss)).trans eq⟩
  exact (not_le.mpr (card_lt_card strict)) (hc i ig)

def Reach (g : V → V → Prop) (L R T B : Finset V) : Prop :=
  B ⊆ R ∧ T ⊆ B ∧ Joined g B ∧ ∃ l ∈ L, ∃ a ∈ R \ B, g l a

structure Step (g : V → V → Prop) (L T B : Finset V) (a : V) : Prop where
  sub : B ⊆ univ \ L
  stay : T ⊆ B
  joined : Joined g B
  piece : Arm g ((univ \ L) \ B) a
  left : ∃ l ∈ L, g l a
  right : ∃ b ∈ B, g b a

theorem step (sym : ∀ ⦃i j⦄, g i j → g j i)
    (jr : Joined g (univ \ L)) (start : Reach g L (univ \ L) T T) (t : T.Nonempty) :
    ∃ B a, Step g L T B a := by
  classical
  let R := (univ : Finset V) \ L
  let F := R.powerset.filter (Reach g L R T)
  have tF : T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr start.1,start⟩
  obtain ⟨B,hb,hm⟩ := exists_max_image F card ⟨T,tF⟩
  obtain ⟨br,tb,jb,l,hl,a,ha,e⟩ := (mem_filter.mp hb).2
  have not_add : ∀ i ∈ R \ B, ∀ b ∈ B, g b i → ∀ m ∈ L, ∀ k ∈ R \ B, g m k → k = i := by
    intro i hi b bb bi m ml k hk mk
    by_contra ne
    have fact : insert i B ∈ F := by
      have sub := insert_subset (mem_sdiff.mp hi).1 br
      exact mem_filter.mpr ⟨mem_powerset.mpr sub,sub,tb.trans (subset_insert _ _),
       add_point jb bb bi (sym bi),m,ml,k,mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,
       fun h ↦ (mem_insert.mp h).elim ne (mem_sdiff.mp hk).2⟩, mk⟩
    have h := hm _ fact
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2] at h
    exact Nat.not_succ_le_self _ h
  have at_a : Anchored g R a B := by
    intro i hi j hj ij
    by_cases q : j ∈ B
    · exact Or.inl q
    · exact Or.inr (not_add j (mem_sdiff.mpr ⟨hj,q⟩) i hi ij l hl a ha e).symm
  obtain ⟨p,pt⟩ := t
  obtain ⟨b,_,r,hr,er,bb,no⟩ := cross jr (· ∈ B) (br (tb pt))
    (mem_sdiff.mp ha).1 (tb pt) (mem_sdiff.mp ha).2
  have rr := (at_a b bb r hr er).resolve_left no
  have ea : g b a := rr ▸ er
  refine ⟨B,a,br,tb,jb,⟨ha, anchor_remainder sym jr at_a, ?_⟩, ⟨l,hl,e⟩, ⟨b,bb,ea⟩⟩
  intro i hi j ij
  by_cases jl : j ∈ L
  · exact Or.inr (not_add a ha b bb ea j jl i hi (sym ij))
  by_cases jb' : j ∈ B
  · exact Or.inr ((at_a j jb' i (mem_sdiff.mp hi).1 (sym ij)).resolve_left (mem_sdiff.mp hi).2)
  · exact Or.inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,jl⟩,jb'⟩)

theorem reach_start (l : L.Nonempty) (tr : T ⊆ univ \ L)
    (jt : Joined g T) (jout : Joined g (univ \ T)) (no : ¬univ \ L ⊆ T) :
    Reach g L (univ \ L) T T := by
  have n : ∃ i ∈ univ \ L, i ∉ T := by
    by_contra n
    exact no fun i hi ↦ by by_contra nt; exact n ⟨i,hi,nt⟩
  obtain ⟨i,hi,nt⟩ := n
  obtain ⟨p,pl⟩ := l
  have pt : p ∉ T := fun q ↦ (mem_sdiff.mp (tr q)).2 pl
  obtain ⟨j,_,a,ha,e,hj,na⟩ := cross jout (· ∈ L)
    (mem_sdiff.mpr ⟨mem_univ p,pt⟩) (mem_sdiff.mpr ⟨mem_univ i,nt⟩)
    pl (mem_sdiff.mp hi).2
  exact ⟨tr,Subset.rfl,jt,j,hj,a,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,na⟩,
    (mem_sdiff.mp ha).2⟩,e⟩

structure March (g : V → V → Prop) (w : V → ℝ) (S T L : Finset V) : Prop where
  left : S ⊆ L
  right : T ⊆ univ \ L
  jl : Joined g L
  jr : Joined g (univ \ L)
  cap : mass w L ≤ 3/2

theorem maximal_march (hs : Branch g w S x) (dis : Disjoint S T) :
    ∃ L, March g w S T L ∧ ∀ U, March g w S T U → U.card ≤ L.card := by
  classical
  let F := (univ : Finset (Finset V)).filter (March g w S T)
  have t : T ⊆ univ \ S :=
    fun i hi ↦ mem_sdiff.mpr ⟨mem_univ i,disjoint_left.mp dis.symm hi⟩
  have start : S ∈ F := mem_filter.mpr
    ⟨mem_univ _,Subset.rfl,t,hs.connected,hs.rear,hs.small.le⟩
  obtain ⟨L,hl,hm⟩ := exists_max_image F card ⟨S,start⟩
  exact ⟨L,(mem_filter.mp hl).2,fun U hU ↦ hm U (mem_filter.mpr ⟨mem_univ _,hU⟩)⟩

theorem Step.excess (h : Step g L T B a) (sym : ∀ ⦃i j⦄, g i j → g j i)
    (total : mass w univ = 3) (m : March g w S T L)
    (top : ∀ U, March g w S T U → U.card ≤ L.card) :
    Joined g (univ \ B) ∧ mass w B < 3/2 := by
  have sub : L ⊆ univ \ B := fun i hi ↦ mem_sdiff.mpr ⟨mem_univ i,
    fun q ↦ (mem_sdiff.mp (h.sub q)).2 hi⟩
  have eq : (univ : Finset V) \ B = L ∪ ((univ \ L) \ B) := by
    ext i
    by_cases hi : i ∈ L
    · simp [hi, (mem_sdiff.mp (sub hi)).2]
    · simp [hi]
  obtain ⟨l,hl,e⟩ := h.left
  have joined : Joined g (univ \ B) := by
    rw [eq]
    exact combine m.jl h.piece.connected hl h.piece.root e (sym e)
  refine ⟨joined, ?_⟩
  by_contra! low
  have E : (univ : Finset V) \ (univ \ B) = B := by ext; simp
  have high : mass w (univ \ B) ≤ 3/2 := by linarith only [low,total,away w B]
  have q : March g w S T (univ \ B) := by
    refine ⟨m.left.trans sub, ?_, joined, ?_, high⟩
    · rw [E]
      exact h.stay
    · rw [E]
      exact h.joined
  have n := mem_sdiff.mp h.piece.root
  have lt : L ⊂ univ \ B :=
    ⟨sub, fun u ↦ (mem_sdiff.mp n.1).2 (u (mem_sdiff.mpr ⟨mem_univ _,n.2⟩))⟩
  exact (not_le.mpr (card_lt_card lt)) (top _ q)

theorem Step.eq_branch (h : Step g L T B a) (alt : Branch g w A a)
    (lh : L.Nonempty) (dl : Disjoint L A) (db : Disjoint B A) :
    (univ \ L) \ B = A := by
  obtain ⟨l,hl⟩ := lh
  have outside : l ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ l,disjoint_left.mp dl hl⟩
  have miss : a ∉ univ \ A := fun q ↦ (mem_sdiff.mp q).2 alt.root
  have mt : l ∉ (univ \ L) \ B := fun q ↦ (mem_sdiff.mp (mem_sdiff.mp q).1).2 hl
  have dk := h.piece.separate alt.rear miss outside mt
  apply Subset.antisymm
  · intro i hi
    by_contra n
    exact disjoint_left.mp dk (mem_sdiff.mpr ⟨mem_univ i,n⟩) hi
  · intro i hi
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ i,disjoint_left.mp dl.symm hi⟩,
      disjoint_left.mp db.symm hi⟩

end RootGame
end
