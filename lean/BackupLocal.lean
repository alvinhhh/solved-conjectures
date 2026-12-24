import BackupRows

/-! Two different bit strings have at most two common neighbours in the
cube, even allowing either string itself as a possible neighbour. -/
namespace Backup.Grid
open Finset
open scoped Classical
variable {k : ℕ}

def OneAway (a b : Tag k) : Prop := a = b ∨ ∃ c, toggle a c = b

private theorem mismatch (t : Tag k) (a : Label k) : t ≠ toggle t a := by
  intro e
  have h := congrFun e a
  simp [toggle] at h

private theorem forced {t u : Tag k} {c a : Label k}
    (diff : t c ≠ u c) (other : a ≠ c)
    (h : OneAway u (toggle t a)) : toggle u c = toggle t a := by
  have ne : u c ≠ toggle t a c := by simpa [toggle,Ne.symm other] using diff.symm
  rcases h with e | ⟨b,e⟩
  · exact (ne (congrFun e c)).elim
  by_cases bc : b = c
  · exact bc ▸ e
  have hval := congrFun e c
  rw [show toggle u b c = u c by simp [toggle,Ne.symm bc]] at hval
  exact (ne hval).elim

theorem two_tags (v : Point k) (i : Fin k) (t : Tag k) (diff : v.tag ≠ t) :
    ∃ A : Finset (Point k), A.card ≤ 2 ∧
    ∀ w ∈ dest v i, OneAway t w.tag → w ∈ A := by
  obtain ⟨c,hc⟩ : ∃ c, v.tag c ≠ t c := by
    by_contra! h
    exact diff (funext h)
  by_cases ex : ∃ s, toggle t c = toggle v.tag (i,s)
  · obtain ⟨s,hs⟩ := ex
    refine ⟨{jump v i c.2, jump v i s}, card_le_two, ?_⟩
    intro w hw reach
    obtain ⟨r,rfl⟩ := dest_mem.mp hw
    by_cases e : (i,r) = c
    · exact mem_insert.mpr (Or.inl (congrArg (jump v i) (congrArg Prod.snd e)))
    have he : (i,r) = (i,s) := toggles _ ((forced hc e reach).symm.trans hs)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg (jump v i) (congrArg Prod.snd he))))
  · refine ⟨{jump v i c.2}, by simp, ?_⟩
    intro w hw reach
    obtain ⟨r,rfl⟩ := dest_mem.mp hw
    by_cases e : (i,r) = c
    · exact mem_singleton.mpr (congrArg (jump v i) (congrArg Prod.snd e))
    exact (ex ⟨r, forced hc e reach⟩).elim

theorem point_local (v : Point k) (i : Fin k) (x : Point k) (hne : x ≠ v) :
    ∃ A : Finset (Point k), A.card ≤ 2 ∧
    ∀ w ∈ dest v i, (layout k).LocalPoint x w → w ∈ A := by
  by_cases e : v.tag = x.tag
  · refine ⟨∅,by simp,?_⟩
    intro w hw h
    exfalso
    obtain ⟨s,rfl⟩ := dest_mem.mp hw
    have ht : x.tag ≠ (jump v i s).tag := by rw [← e]; exact mismatch _ _
    rcases h with eq | ⟨j,eq⟩ | ⟨j,t,eq⟩
    · exact ht (congrArg Point.tag eq)
    · have eg := congrArg (fun l : Line k => l.1.tag) eq
      exact ht eg
    · have tg : toggle x.tag (j,t) = toggle v.tag (i,s) := congrArg Point.tag eq
      rw [← e] at tg
      have he := toggles _ tg
      have a := congrArg Prod.fst he
      have b := congrArg Prod.snd he
      change j = i at a
      change t = s at b
      subst j t
      have h' := congrArg (fun p => jump p i s) eq
      rw [undo,undo] at h'
      exact hne h'
  obtain ⟨A,bound,cap⟩ := two_tags v i x.tag e
  refine ⟨A,bound,fun w hw h => cap w hw ?_⟩
  rcases h with eq | ⟨j,eq⟩ | ⟨j,t,eq⟩
  · exact Or.inl (congrArg Point.tag eq)
  · have eg := congrArg (fun l : Line k => l.1.tag) eq
    exact Or.inl eg
  · exact Or.inr ⟨(j,t),congrArg Point.tag eq⟩

theorem line_local (v : Point k) (i : Fin k) (a : Line k)
    (hne : a ≠ (layout k).line v i) :
    ∃ A : Finset (Point k), A.card ≤ 2 ∧
    ∀ w ∈ dest v i, (layout k).LocalLine a w → w ∈ A := by
  by_cases e : v.tag = a.1.tag
  · refine ⟨∅,by simp,?_⟩
    intro w hw h
    exfalso
    obtain ⟨s,rfl⟩ := dest_mem.mp hw
    rcases h with ⟨j,eq⟩ | ⟨j,hue,t,eq⟩
    · have eg := congrArg (fun l : Line k => l.1.tag) eq
      exact mismatch v.tag (i,s) (e.trans eg)
    · have tg : toggle a.1.tag (a.2,t) = toggle v.tag (i,s) := congrArg Point.tag eq
      rw [← e] at tg
      have he := toggles _ tg
      have col : a.2 = i := congrArg Prod.fst he
      have slot : t = s := congrArg Prod.snd he
      have hj : a.2 = j := hue
      have ji := hj.symm.trans col
      rw [ji,slot] at eq
      change jump a.1 a.2 s = mask (jump v i s) i at eq
      rw [col] at eq
      have ej : jump a.1 i s = jump (mask v i) i s := eq
      have h' := congrArg (fun p => jump p i s) ej
      rw [undo,undo] at h'
      exact hne (Prod.ext h' col)
  obtain ⟨A,bound,cap⟩ := two_tags v i a.1.tag e
  refine ⟨A,bound,fun w hw h => cap w hw ?_⟩
  rcases h with ⟨j,eq⟩ | ⟨j,_,t,eq⟩
  · have eg := congrArg (fun l : Line k => l.1.tag) eq
    exact Or.inl eg
  · have et := congrArg Point.tag eq
    exact Or.inr ⟨(a.2,t),et⟩

noncomputable def frame (k : ℕ) (hk : 2 ≤ k) : (layout k).Frame where
  many := enough hk
  rows := row
  separate := unique
  targets := dest
  count := dest_size
  step := fun _ _ _ h => dest_mem.mp h
  sparse := sparse
  point := point_local
  lines := line_local

end Backup.Grid

#print axioms Backup.Grid.OneAway
#print axioms Backup.Grid.two_tags
#print axioms Backup.Grid.point_local
#print axioms Backup.Grid.line_local
#print axioms Backup.Grid.frame
