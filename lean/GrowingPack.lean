import GrowingCore

/-! A minimum-radius candidate containing the arrival suffices for every
newly eligible group. The threshold may be larger than the minimum
support size of retained records. -/
noncomputable section
namespace MovingCenters.Incremental
open Finset
open scoped Classical

variable {X : Type*} {D : Dist X} {M : Set X} {B : Balls D M}
  {N C E G P Q T A : Finset X} {U V : Finset (Finset X)} {x z : X} {h b q k e i : ℕ}


theorem Separate.update (B : Balls D M) (pack : Separate N b U) (le : b ≤ q)
    (x : X) : ∃ V, Separate (insert x N) b V ∧ Update B N x q U V := by
  let R := (insert x N).powerset.filter (fun G => q ≤ G.card ∧ x ∈ G)
  have ok : Separate (insert x N) b U :=
    ⟨fun _ ht => (pack.sub _ ht).trans (subset_insert _ _),pack.size,pack.apart⟩
  by_cases ex : R.Nonempty
  · obtain ⟨P,hp,small⟩ := R.exists_min_image B.radius ex
    obtain ⟨hp,card,xp⟩ := mem_filter.mp hp
    have sub := mem_powerset.mp hp
    have use (G : Finset X) (s : G ⊆ insert x N) (c : q ≤ G.card) (a : x ∈ G) :
        B.radius P ≤ B.radius G := small G (mem_filter.mpr ⟨mem_powerset.mpr s,c,a⟩)
    by_cases blocked : ∃ T ∈ U, Proxy B P T
    · exact ⟨U,ok,fun _ h => Or.inl h,fun _ h => Or.inl h,
        fun G s c a => ⟨P,xp,use G s c a,blocked⟩⟩
    let V := U.filter (fun T => ¬ Meets T P)
    have vu : V ⊆ U := filter_subset _ _
    have sep : Separate (insert x N) b (insert P V) := by
      refine ⟨?_,?_,?_⟩
      · intro T hT
        rcases mem_insert.mp hT with rfl|ht
        · exact sub
        · exact ok.sub _ (vu ht)
      · intro T hT
        rcases mem_insert.mp hT with rfl|ht
        · exact le.trans card
        · exact ok.size _ (vu ht)
      · intro G hg T ht ne m
        rcases mem_insert.mp hg with rfl|hg <;> rcases mem_insert.mp ht with rfl|ht
        · exact ne rfl
        · exact (mem_filter.mp ht).2 m.rev
        · exact (mem_filter.mp hg).2 m
        · exact ok.apart _ (vu hg) _ (vu ht) ne m
    refine ⟨insert P V,sep,?_,?_,?_⟩
    · intro T ht
      by_cases m : Meets T P
      · right
        exact ⟨P,mem_insert_self _ _,m,lt_of_not_ge (fun h => blocked ⟨T,ht,m.rev,h⟩)⟩
      · exact Or.inl (mem_insert_of_mem (mem_filter.mpr ⟨ht,m⟩))
    · intro T ht
      rcases mem_insert.mp ht with rfl|ht
      · exact Or.inr xp
      · exact Or.inl (vu ht)
    · intro G s c a
      exact ⟨P,xp,use G s c a,P,mem_insert_self _ _,⟨x,xp,xp⟩,by linarith only [B.nonneg P]⟩
  · refine ⟨U,ok,fun _ h => Or.inl h,fun _ h => Or.inl h,?_⟩
    intro G s c a
    exact (ex ⟨G,mem_filter.mpr ⟨mem_powerset.mpr s,c,a⟩⟩).elim

theorem Update.trail (up : Update B N x q U V) (tg : G ⊆ insert x N) (cg : q ≤ G.card)
    (prev : G ⊆ N → ∃ T ∈ U, Trail B G T) : ∃ T ∈ V, Trail B G T := by
  by_cases hit : x ∈ G
  · obtain ⟨P,xp,r,T,ht,px⟩ := up.birth G tg cg hit
    have a := (D.symm x (B.site P)).trans_le (B.bound _ _ xp)
    refine ⟨T,ht,x,hit,?_⟩
    linarith only [a,D.tri x (B.site P) (B.site T),px.meet.distance B,px.rad,r]
  · have sub : G ⊆ N := fun t ht => (mem_insert.mp (tg ht)).resolve_left
        (by rintro rfl; exact hit ht)
    obtain ⟨P,hp,z,hz,bound⟩ := prev sub
    rcases up.stay P hp with h|⟨T,ht,move⟩
    · exact ⟨P,h,z,hz,bound⟩
    exact ⟨T,ht,z,hz,(move.closer z (by norm_num : (11:ℝ) ≤ 77/5)).trans bound⟩

theorem Update.small (up : Update B N x h U V) (newpack : Separate (insert x N) b V)
    (lo : b ≤ h) (pos : 0 < h) (prev : CoverSmall B N b h U) :
    CoverSmall B (insert x N) b h V := by
  intro G tg cg sp
  have use (T : Finset X) (ht : T ∈ V)
      (near : D.d (B.site G) (B.site T) + B.radius T ≤ 27/5 * B.radius G)
      (rd : B.radius T ≤ 6/5*B.radius G) : Proxy B G T :=
    ⟨sp.touch tg (lo.trans cg) (newpack.sub _ ht) (newpack.size _ ht)
      (card_pos.mp (pos.trans_le cg)) near,rd⟩
  by_cases hit : x ∈ G
  · obtain ⟨P,xp,r,T,ht,px⟩ := up.birth G tg cg hit
    have gp : Meets G P := ⟨_,hit,xp⟩
    refine ⟨T,ht,use T ht ?_ (by linarith only [r,px.rad])⟩
    linarith only [D.tri (B.site G) (B.site P) (B.site T),gp.distance B,px.meet.distance B,px.rad,r]
  · have sub : G ⊆ N := fun t ht => (mem_insert.mp (tg ht)).resolve_left
        (by rintro rfl; exact hit ht)
    obtain ⟨P,hp,px⟩ := prev G sub cg (sp.before (subset_insert _ _))
    rcases up.stay P hp with h|⟨T,ht,move⟩
    · exact ⟨P,h,px⟩
    refine ⟨T,ht,use T ht ?_ (by linarith only [B.nonneg G,move.drop,px.rad])⟩
    linarith only [D.tri (B.site G) (B.site P) (B.site T),px.meet.distance B,
      move.meet.distance B,px.rad,move.drop]

theorem Layer.advance (a : Layer B N q U) (pos : 0 < q) (x : X) :
    ∃ V, Layer B (insert x N) q V ∧ Update B N x q U V := by
  obtain ⟨V,p,m⟩ := a.pack.update B le_rfl x
  exact ⟨V,⟨p,m.small p le_rfl pos a.small,
    fun G s c => m.trail s c (fun t => a.reach G t c)⟩,m⟩

end MovingCenters.Incremental

#print axioms MovingCenters.Incremental.Separate.update
#print axioms MovingCenters.Incremental.Update.trail
#print axioms MovingCenters.Incremental.Update.small
#print axioms MovingCenters.Incremental.Layer.advance
