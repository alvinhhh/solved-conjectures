import AnimalPairs

/-! The projections of a row word to its adjacent pairs. Adding a new leaf changes one projection. -/

namespace DirectedAnimals.Quota

open List Acute
open scoped Classical

def parRow (y : ℤ) := if 0 < y then y-1 else y+1

def onPair (c z : ℤ) : Bool := z == parRow c || z == c

def project (c : ℤ) (w : List ℤ) := w.filter (onPair c)

def without (c : ℤ) (w : List ℤ) := w.filter fun z => z != c

def prior (d : ℕ) (c : ℤ) (w : List ℤ) : Prop :=
  ∀ s t, w = s ++ c::t → d ≤ s.count (parRow c)

variable {c y z : ℤ} {s t w u : List ℤ} {d : ℕ}

theorem par_ne (c : ℤ) : parRow c ≠ c := by unfold parRow; split <;> omega

theorem par_lt (hc : c ≠ 0) : (parRow c).natAbs < c.natAbs := by
  unfold parRow; split <;> omega

theorem par_near (c : ℤ) : near (parRow c) c := by
  unfold parRow near; split <;> omega

@[simp] theorem onPair_iff : onPair c y ↔ y = parRow c ∨ y = c := by simp [onPair]

theorem project_par (w : List ℤ) (c : ℤ) :
    (project c w).count (parRow c) = w.count (parRow c) := count_filter (by simp)

theorem project_self (w : List ℤ) (c : ℤ) :
    (project c w).count c = w.count c := count_filter (by simp)

theorem without_count (ne : y ≠ c) (w : List ℤ) :
    (without c w).count y = w.count y := count_filter (by simp [ne])

theorem unaffected (e : c ≠ y) (f : c ≠ parRow y) (w : List ℤ) :
    project y (without c w) = project y w := by
  unfold without project
  rw [filter_filter]
  congr 1
  funext z
  by_cases h : z = c
  · simp [h,onPair,e,f]
  · simp [h]

theorem prior_cons (d : ℕ) (y c : ℤ) (w : List ℤ) :
    prior d c (y::w) ↔ (y = c → d = 0) ∧
      prior (if y = parRow c then d-1 else d) c w := by
  constructor
  · intro h
    constructor
    · rintro rfl
      simpa using h [] w rfl
    · intro s t e
      have g := h (y::s) t (by rw [cons_append,e])
      by_cases b : y = parRow c
      · rw [ite_eq_left b]
        rw [b,count_cons_self] at g
        omega
      simpa [b,count_cons_of_ne b] using g
  · rintro ⟨h,g⟩ (_|⟨a,s⟩) t e
    · obtain ⟨rfl,rfl⟩ := cons.inj e
      simp [h rfl]
    · obtain ⟨rfl,rfl⟩ := cons.inj e
      have v := g s t rfl
      by_cases b : y = parRow c
      · rw [b,count_cons_self]
        rw [ite_eq_left b] at v
        omega
      simpa [b,count_cons_of_ne b] using v

theorem legal_iff (d : ℕ) (c : ℤ) (w : List ℤ) :
    legal (parRow c) c d (project c w) ↔ prior d c w := by
  induction w generalizing d with
  | nil => simp [project,legal,prior]
  | cons y w ih =>
    rw [prior_cons]
    by_cases e : y = parRow c
    · subst y
      simp [project,legal,par_ne,← ih]
    by_cases h : y = c
    · subst y
      cases d <;> simp [project,legal,(par_ne c).symm,← ih]
    simp [project,onPair,e,h,← ih]

theorem first_split (h : y ∈ w) : ∃ s t, w = s++y::t ∧ y ∉ s := by
  induction w with
  | nil => contradiction
  | cons z w ih =>
    by_cases e : y = z
    · subst z; exact ⟨[],w,rfl,by simp⟩
    obtain ⟨s,t,rfl,v⟩ := ih ((mem_cons.mp h).resolve_left e)
    exact ⟨z::s,t,rfl,by simp [e,v]⟩

theorem empty_projection (hp : parRow c ∉ w) (hc : c ∉ w) : project c w = [] := by
  apply filter_eq_nil_iff.mpr
  intro y hy
  simp only [onPair_iff]
  rintro (rfl|rfl)
  · exact hp hy
  · exact hc hy

/-- Interleave all the new sites, retaining the earlier row order. -/
theorem insert_row (hc : c ∉ w) (letters : ∀ z ∈ u, z = parRow c ∨ z = c)
    (e : u.count (parRow c) = w.count (parRow c)) :
    ∃ v, without c v = w ∧ project c v = u := by
  induction u generalizing w with
  | nil =>
    have h : parRow c ∉ w := count_eq_zero.mp e.symm
    refine ⟨w,filter_eq_self.mpr ?_,empty_projection h hc⟩
    intro z hz
    have : z ≠ c := by rintro rfl; contradiction
    simp [this]
  | cons z u ih =>
    have tail := fun a (ha : a ∈ u) => letters a (mem_cons_of_mem _ ha)
    rcases letters z (by simp) with h|h <;> subst z
    · rw [count_cons_self] at e
      obtain ⟨s,t,rfl,v⟩ := first_split (show parRow c ∈ w from count_pos_iff.mp (by omega))
      have hs : c ∉ s := fun b => hc (mem_append_left _ b)
      have ht : c ∉ t := fun b => hc (mem_append_right _ (mem_cons_of_mem _ b))
      rw [count_append,count_eq_zero.mpr v,count_cons_self,zero_add,Nat.succ.injEq] at e
      obtain ⟨l,b,a⟩ := ih ht tail e
      have keep : without c s = s := by
        apply filter_eq_self.mpr
        intro y hy
        have : y ≠ c := by rintro rfl; contradiction
        simp [this]
      exact ⟨s++parRow c::l,by simp [without,par_ne,show s.filter (fun z => z != c) = s from keep,
        show l.filter (fun z => z != c) = t from b],
        by simp [project,show s.filter (onPair c) = [] from empty_projection v hs,
                 show l.filter (onPair c) = u from a]⟩
    · rw [count_cons_of_ne (par_ne c).symm] at e
      obtain ⟨l,b,a⟩ := ih hc tail e
      exact ⟨c::l,by simpa [without] using b,by simp [project,show l.filter (onPair c) = u from a]⟩

end DirectedAnimals.Quota
