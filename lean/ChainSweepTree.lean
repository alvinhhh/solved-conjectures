import ChainSweepPairs
import ChainSweepCycles

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ChainSweep.Config
variable {k : ℕ} [NeZero k] {V : Type} [LinearOrder V] (F : Config k V)

/-- Perfect binary trees of height h. A split need not cover its parent. -/
inductive Tree : ℕ → Finset V → Prop where
  | leaf {X} (bad : ¬ F.Sortable X) : Tree 0 X
  | fork {h X U W} (hu : U ⊆ X) (hw : W ⊆ X) (a : F.Apart U W)
      (left : Tree h U) (right : Tree h W) : Tree (h+1) X

variable {F} {X U W : Finset V} {h n m : ℕ} {c : Fin k → Bool}

theorem Tree.bad (t : F.Tree h X) : ¬ F.Sortable X := by
  induction t with
  | leaf bad => exact bad
  | fork hu _ _ _ _ ih _ => exact fun s => ih (s.shrink hu)

theorem Tree.nonempty (t : F.Tree h X) : X.Nonempty := by
  rcases X.eq_empty_or_nonempty with rfl | hx
  · exact (t.bad F.sortable_empty).elim
  · exact hx

theorem Tree.mono (t : F.Tree h U) (hu : U ⊆ X) : F.Tree h X := by
  cases t with
  | leaf bad => exact .leaf (fun s => bad (s.shrink hu))
  | fork hv hw a left right => exact .fork (hv.trans hu) (hw.trans hu) a left right

theorem Tree.lower (t : F.Tree (h+1) X) : F.Tree h X := by
  cases t with
  | fork hu _ _ left _ => exact left.mono hu

theorem Tree.truncate (t : F.Tree h X) (nh : n ≤ h) : F.Tree n X := by
  induction nh with
  | refl => exact t
  | step _ ih => exact ih t.lower

/-- Descend only along strict drops. Once the graph is bipartite, truncate
the remaining tree at the requested height. -/
theorem Tree.bipartite (t : F.Tree (m+h) X) (b : (F.edges X).card ≤ m) :
    ∃ Y ⊆ X, F.Tree h Y ∧ ∃ c, F.Proper Y c := by
  induction m generalizing X with
  | zero =>
    rw [Nat.zero_add] at t
    refine ⟨X, Finset.Subset.refl _, t, fun _ => false, ?_⟩
    intro i j e
    have hpos := Finset.card_pos.mpr (show (F.edges X).Nonempty from ⟨_, e.mem⟩)
    omega
  | succ m ih =>
    by_cases hc : ∃ c, F.Proper X c
    · exact ⟨X, Finset.Subset.refl _, t.truncate (by omega), hc⟩
    rw [Nat.succ_add] at t
    cases t with
    | fork hu hw a left right =>
      rcases edge_drop a hu hw hc with drop | drop
      · obtain ⟨Y, hy, hy'⟩ := ih left (by omega)
        exact ⟨Y, hy.trans hu, hy'⟩
      · obtain ⟨Y, hy, hy'⟩ := ih right (by omega)
        exact ⟨Y, hy.trans hw, hy'⟩

/-- An ordered group of leaves with one cheap cycle, all in a single color class.
Only indices moved by that cycle must be present throughout this group. -/
def Run (F : Config k V) (X : Finset V) (c : Fin k → Bool) (σ : Fin k → Fin k)
    (l : List (Entry k V)) : Prop :=
  (∀ Y ∈ l, Y.set ⊆ X ∧ Cycle σ ∧ (∀ i ∈ moved σ, ∀ j ∈ moved σ, c i = c j) ∧
    F.Cheaper σ Y) ∧ l.Pairwise (F.Follows σ)

variable {σ : Fin k → Fin k} {l r : List (Entry k V)}

theorem Run.mono (hl : F.Run U c σ l) (hu : U ⊆ X) : F.Run X c σ l :=
  ⟨fun Y hY => ⟨(hl.1 Y hY).1.trans hu, (hl.1 Y hY).2⟩, hl.2⟩

theorem Run.append (hl : F.Run U c σ l) (hr : F.Run W c σ r) (hu : U ⊆ X) (hw : W ⊆ X)
    (order : ∀ i ∈ moved σ, F.Before U W i) : F.Run X c σ (l ++ r) := by
  constructor
  · intro Y hY
    rcases List.mem_append.mp hY with h | h
    · exact (hl.mono hu).1 Y h
    · exact (hr.mono hw).1 Y h
  · refine List.pairwise_append.mpr ⟨hl.2, hr.2, ?_⟩
    intro Y hy Z hz i hi
    exact (order i hi).shrink (hl.1 _ hy).1 (hr.1 _ hz).1

theorem Run.join (hl : F.Run U c σ l) (hr : F.Run W c σ r) (hu : U ⊆ X) (hw : W ⊆ X)
    (a : F.Apart U W) (hc : F.Proper X c) :
    ∃ b, F.Run X c σ b ∧ b.length = l.length + r.length := by
  by_cases hn : l = []
  · exact ⟨r, hr.mono hw, by simp [hn]⟩
  by_cases hm : r = []
  · exact ⟨l, hl.mono hu, by simp [hm]⟩
  obtain ⟨Y, hy⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr hn)
  obtain ⟨Z, hz⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr hm)
  obtain ⟨sy, _, mono, cy⟩ := hl.1 Y hy
  obtain ⟨sz, _, _, cz⟩ := hr.1 Z hz
  have cover : ∀ i ∈ moved σ, F.Meets U i ∧ F.Meets W i := by
    intro i hi
    obtain ⟨u, hU, hui⟩ := (cy.1 i hi).meets
    obtain ⟨w, hW, hwi⟩ := (cz.1 i hi).meets
    exact ⟨⟨u, sy hU, hui⟩, ⟨w, sz hW, hwi⟩⟩
  rcases coherent a hu hw hc _ mono cover with d | d
  · exact ⟨l ++ r, hl.append hr hu hw d, List.length_append⟩
  · exact ⟨r ++ l, hr.append hl hw hu d, List.length_append.trans (Nat.add_comm _ _)⟩

end ChainSweep.Config

#print axioms ChainSweep.Config.Tree.bipartite
#print axioms ChainSweep.Config.Run.join
