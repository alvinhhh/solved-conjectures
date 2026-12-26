import ChainSweepCycles
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Chain

set_option autoImplicit false
set_option warningAsError true

/-! The finite difference constraints behind CQW Lemma 7.1. We minimize over simple
paths starting at each vertex and negate the resulting distances. -/
noncomputable section
namespace ChainSweep

variable {k : ℕ} {i j : Fin k} {A : Finset (Fin k)}

theorem moved_list (l : List (Fin k)) (nd : l.Nodup) (two : 2 ≤ l.length) :
    moved l.formPerm = l.toFinset := by
  ext x
  rw [mem_moved, List.mem_toFinset]
  exact ⟨List.mem_of_formPerm_apply_ne, fun hx =>
    (l.formPerm_apply_mem_ne_self_iff nd x hx).mpr two⟩

theorem cycle_list (l : List (Fin k)) (nd : l.Nodup) (two : 2 ≤ l.length) :
    Cycle l.formPerm := by
  have eq := moved_list l nd two
  have card : (moved l.formPerm).card = l.length := by rw [eq, List.toFinset_card_of_nodup nd]
  refine ⟨by omega, l.formPerm.bijective, ?_, ?_⟩
  · intro x hx y hy
    rw [eq, List.mem_toFinset] at hx hy
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hy
    refine ⟨l.length - a + b, ?_⟩
    change (l.formPerm ^ (l.length - a + b)) l[a] = l[b]
    have hm : (a + (l.length - a + b)) % l.length = b := by
      rw [show a + (l.length - a + b) = l.length + b by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hb]
    rw [List.formPerm_pow_apply_getElem l nd _ a ha]
    exact (nd.getElem_inj_iff).mpr hm
  · intro x _
    rw [card]
    change (l.formPerm ^ l.length) x = x
    rw [l.formPerm_pow_length_eq_one_of_nodup nd]
    rfl

def pathCost (w : Fin k → Fin k → ℝ) : Fin k → List (Fin k) → ℝ
  | _, [] => 0
  | x, y :: l => w x y + pathCost w y l

private theorem cost_follow (w : Fin k → Fin k → ℝ) (σ : Fin k → Fin k)
    (i j : Fin k) (l tail : List (Fin k)) (nd : (i :: l).Nodup)
    (follow : (i :: l).IsChain (fun x y => σ x = y))
    (last : σ ((i :: l).getLast (by simp)) = j) :
    pathCost w i (l ++ j :: tail) =
      (∑ x ∈ (i :: l).toFinset, w x (σ x)) + pathCost w j tail := by
  induction l generalizing i with
  | nil =>
    change σ i = j at last
    simp [pathCost, last]
  | cons a l ih =>
    obtain ⟨eq, rest⟩ := List.isChain_cons_cons.mp follow
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    rw [List.getLast_cons_cons] at last
    have hnot : i ∉ (a :: l).toFinset := by simpa using fresh
    rw [List.cons_append, pathCost, List.toFinset_cons, Finset.sum_insert hnot,
      ih a nd' rest last, eq, add_assoc]

theorem close_path (w : Fin k → Fin k → ℝ) (i : Fin k) (p tail : List (Fin k))
    (nd : (i :: p).Nodup) :
    pathCost w i (p ++ i :: tail) =
      (∑ x ∈ (i :: p).toFinset, w x ((i :: p).formPerm x)) + pathCost w i tail := by
  apply cost_follow w (i :: p).formPerm i i p tail nd
  · rw [List.isChain_iff_getElem]
    exact fun n hn => List.formPerm_apply_lt_getElem _ nd n hn
  · exact List.formPerm_apply_getLast _ _

/-- A finite overapproximation of all simple path tails. -/
private def words (A : Finset (Fin k)) : ℕ → Finset (List (Fin k))
  | 0 => {[]}
  | n+1 => insert [] (A.biUnion fun j => (words A n).image (List.cons j))

private theorem mem_words {l : List (Fin k)} {n : ℕ}
    (hl : ∀ j ∈ l, j ∈ A) (len : l.length ≤ n) : l ∈ words A n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [words]
    | cons => simp at len
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons j l =>
      rw [words]
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hl j (by simp), ?_⟩)
      exact Finset.mem_image.mpr ⟨l, ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
        (by simpa using len), rfl⟩

def Simple (A : Finset (Fin k)) (i : Fin k) (l : List (Fin k)) :=
  (i :: l).Nodup ∧ ∀ j ∈ l, j ∈ A

theorem shortest (A : Finset (Fin k)) (w : Fin k → Fin k → ℝ) (i : Fin k) :
    ∃ l, Simple A i l ∧ ∀ r, Simple A i r → pathCost w i l ≤ pathCost w i r := by
  classical
  let P := (words A k).filter (Simple A i)
  have incl : ∀ l, Simple A i l → l ∈ P := by
    intro l hl
    have bound := card_finset_fin_le l.toFinset
    rw [List.toFinset_card_of_nodup hl.1.of_cons] at bound
    exact Finset.mem_filter.mpr ⟨mem_words hl.2 bound, hl⟩
  have nn : P.Nonempty := ⟨[], incl [] (by simp [Simple])⟩
  obtain ⟨l, hl, best⟩ := Finset.exists_min_image P (pathCost w i) nn
  exact ⟨l, (Finset.mem_filter.mp hl).2, fun r hr => best r (incl r hr)⟩

/-- An arc prepended to a simple path either keeps it simple or closes one
simple cycle. Removing that cycle cannot increase cost. -/
theorem prepend (w : Fin k → Fin k → ℝ) (loop : ∀ i ∈ A, w i i = 0)
    (quiet : ∀ σ, Cycle σ → (∀ x ∈ moved σ, x ∈ A) →
      0 ≤ ∑ x ∈ moved σ, w x (σ x)) (hi : i ∈ A) (hj : j ∈ A)
    {l : List (Fin k)} (hl : Simple A j l) :
    ∃ r, Simple A i r ∧ pathCost w i r ≤ w i j + pathCost w j l := by
  have inside : ∀ x ∈ j :: l, x ∈ A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hj
    exact hl.2 _ h
  by_cases hm : i ∈ j :: l
  · obtain ⟨p, tail, he⟩ := List.mem_iff_append.mp hm
    have nd := hl.1
    rw [he] at nd inside
    obtain ⟨np, nt, dis⟩ := List.nodup_append.mp nd
    have cyc : (i :: p).Nodup :=
      List.nodup_cons.mpr ⟨fun h => dis i h i (by simp) rfl, np⟩
    refine ⟨tail, ⟨nt, fun x hx => inside x (List.mem_append_right _
      (List.mem_cons_of_mem _ hx))⟩, ?_⟩
    change pathCost w i tail ≤ pathCost w i (j :: l)
    rw [he, close_path w i p tail cyc]
    refine le_add_of_nonneg_left ?_
    cases p with
    | nil => simp [loop i hi]
    | cons a p =>
      have two : 2 ≤ (i :: a :: p).length := by simp
      rw [← moved_list _ cyc two]
      apply quiet _ (cycle_list _ cyc two)
      intro x hx
      rw [moved_list _ cyc two, List.mem_toFinset] at hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hi
      exact inside _ (List.mem_append_left _ h)
  · exact ⟨j :: l, ⟨List.nodup_cons.mpr ⟨hm, hl.1⟩, inside⟩, le_rfl⟩

theorem offsets (A : Finset (Fin k)) (w : Fin k → Fin k → ℝ)
    (loop : ∀ i ∈ A, w i i = 0)
    (quiet : ∀ σ, Cycle σ → (∀ x ∈ moved σ, x ∈ A) →
      0 ≤ ∑ x ∈ moved σ, w x (σ x)) :
    ∃ θ : Fin k → ℝ, ∀ i ∈ A, ∀ j ∈ A, θ j ≤ θ i + w i j := by
  let l := fun i => (shortest A w i).choose
  have spec := fun i => (shortest A w i).choose_spec
  refine ⟨fun i => -pathCost w i (l i), ?_⟩
  intro i hi j hj
  obtain ⟨r, hr, le⟩ := prepend w loop quiet hi hj (spec j).1
  have h : pathCost w i (l i) ≤ w i j + pathCost w j (l j) :=
    ((spec i).2 r hr).trans le
  linarith only [h]

end ChainSweep

#print axioms ChainSweep.cycle_list
#print axioms ChainSweep.close_path
#print axioms ChainSweep.offsets
