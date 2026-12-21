import AnimalMerge

/-! Construction of a row word from independently chosen orders on the adjacent pairs. -/

namespace DirectedAnimals.Quota

open List Acute
open scoped Classical

abbrev Pops := ℤ → ℕ

def active (P : Pops) (s : Finset ℤ) : Prop := ∀ y, y ∈ s ↔ y ≠ 0 ∧ 0 < P y

abbrev Orders (P : Pops) (s : Finset ℤ) (d : ℕ) :=
  (c : s) → Tape (parRow c) c d (P (parRow c)) (P c)

def records {P : Pops} {s : Finset ℤ} {d : ℕ} (l : List ℤ) (a : Orders P s d) : Prop :=
  (∀ y, l.count y = P y) ∧ ∀ c : s, project c l = (a c).val

variable {P : Pops} {s : Finset ℤ} {d : ℕ} {l : List ℤ} {a : Orders P s d}

theorem records.exists (hs : active P s) (a : Orders P s d) :
    ∃ l, records l a := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ns
    · refine ⟨replicate (P 0) 0,?_,?_⟩
      · intro y
        by_cases y0 : y = 0
        · simp [y0]
        have h := hs y
        simp [y0] at h
        simp [count_replicate,Ne.symm y0,h]
      · intro c
        exact False.elim (Finset.notMem_empty _ c.property)
    obtain ⟨c,hc,top⟩ := s.exists_max_image Int.natAbs ns
    have outer (y : ℤ) (hy : y ∈ s) : parRow y ≠ c := by
      have t := top y hy
      have g := par_lt ((hs y).mp hy).1
      intro e
      rw [e] at g
      omega
    let R : Pops := Function.update P c 0
    have sub : active R (s.erase c) := by
      intro y
      by_cases eq : y = c
      · simp [eq,R]
      simp [hs y,eq,R]
    let A : Orders R (s.erase c) d := fun y =>
      let z : s := ⟨y.val,Finset.mem_of_mem_erase y.property⟩
      ⟨(a z).val,
        by rw [(a z).property.1]; exact (Function.update_of_ne (outer _ z.property) 0 P).symm,
        by rw [(a z).property.2.1]; exact (Function.update_of_ne
          (Finset.mem_erase.mp y.property).1 0 P).symm,(a z).property.2.2⟩
    obtain ⟨w,hw,ha⟩ := ih (s.erase c) (Finset.erase_ssubset hc) sub A
    let v := a ⟨c,hc⟩
    have missing : c ∉ w := count_eq_zero.mp (by simp [hw,R])
    have agree : v.val.count (parRow c) = w.count (parRow c) := by
      rw [v.property.1,hw]
      exact (Function.update_of_ne (par_ne c) 0 P).symm
    obtain ⟨u,hu,hv⟩ := insert_row missing (fun _ => v.property.2.2.mem) agree
    refine ⟨u,?_,?_⟩
    · intro y
      by_cases e : y = c
      · subst y
        rw [← project_self u c,hv,v.property.2.1]
      rw [← without_count e,hu,hw]
      exact Function.update_of_ne e _ _
    · rintro ⟨y,hy⟩
      by_cases e : y = c
      · subst y; exact hv
      rw [← unaffected (Ne.symm e) (Ne.symm (outer y hy)) u,hu]
      exact ha ⟨y,Finset.mem_erase.mpr ⟨e,hy⟩⟩

/-- Uniformly enforce the parent rule, including rows with no sites. -/
def ready (d : ℕ) (l : List ℤ) : Prop := ∀ c, c ≠ 0 → prior d c l

theorem records.ready (hs : active P s) (h : records l a) : ready d l := by
  intro c hc
  by_cases e : c ∈ s
  · apply (legal_iff _ _ _).mp
    rw [h.2 ⟨c,e⟩]
    exact (a ⟨c,e⟩).property.2.2
  intro t u eq
  have g : c ∈ l := by rw [eq]; simp
  exact False.elim (e ((hs c).mpr ⟨hc, (h.1 c) ▸ count_pos_iff.mpr g⟩))

end DirectedAnimals.Quota
