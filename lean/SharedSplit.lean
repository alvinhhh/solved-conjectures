import SharedChains
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.List.Induction

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace OrderCover
open Finset

variable {α : Type} [DecidableEq α]

def splitRow (a : α) (r : ChainRow α) : List (ChainRow α) :=
  let (lo, run, hi) := r
  (lo, run ++ [a], hi) :: match run.reverse with
    | [] => []
    | z :: rev => [(a :: lo, rev.reverse, z :: hi)]

theorem goodRow_insert_perm {C : Finset α} {a : α} (ha : a ∉ C)
    {r q : ChainRow α} (hr : goodRow C r)
    (hp : (fullRow q).Perm (a :: fullRow r)) (hl : q.1.length = q.2.2.length) :
    goodRow (insert a C) q := by
  have hn : a ∉ fullRow r := by
    rw [← List.mem_toFinset, hr.2.1]
    exact ha
  refine ⟨hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hn, hr.1⟩), ?_, hl⟩
  rw [List.toFinset_eq_of_perm _ _ hp, List.toFinset_cons, hr.2.1]

theorem splitRow_good {C : Finset α} {a : α} (ha : a ∉ C)
    {r : ChainRow α} (hr : goodRow C r) :
    ∀ q ∈ splitRow a r, goodRow (insert a C) q := by
  obtain ⟨lo, run, hi⟩ := r
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · refine goodRow_insert_perm ha hr ?_ hr.2.2
    simpa only [fullRow, List.append_assoc, List.singleton_append] using
      (List.perm_middle : ((lo ++ run) ++ a :: hi).Perm (a :: ((lo ++ run) ++ hi)))
  · induction run using List.reverseRecOn with
    | nil => simp at hq
    | append_singleton s z _ =>
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.reverse_reverse, List.mem_singleton] at hq
      subst q
      refine goodRow_insert_perm ha hr ?_ (congrArg Nat.succ hr.2.2)
      simp [fullRow]

theorem rowWeight_snoc (f : Finset α → ℕ) (lo run hi : List α) (a : α) :
    rowWeight f (lo, run ++ [a], hi) =
      rowWeight f (lo, run, hi) + f (insert a (lo ++ run).toFinset) := by
  simp only [rowWeight, levelSet, List.length_append, List.length_singleton]
  rw [sum_range_succ]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    rw [List.take_append_of_le_length (Nat.le_of_lt_succ (mem_range.mp ht))]
  · have h : (run ++ [a]).take (run.length + 1) = run ++ [a] := by
      simp
    rw [h, ← List.append_assoc]
    congr 1
    ext x
    simp

theorem splitRow_weight (a : α) (f : Finset α → ℕ) (r : ChainRow α) :
    ((splitRow a r).map (rowWeight f)).sum =
      rowWeight (fun S => f S + f (insert a S)) r := by
  have hadd : rowWeight (fun S => f S + f (insert a S)) r =
      rowWeight f r + rowWeight (fun S => f (insert a S)) r := by
    simp only [rowWeight, sum_add_distrib]
  rw [hadd]
  obtain ⟨lo, run, hi⟩ := r
  induction run using List.reverseRecOn with
  | nil => simp [splitRow, rowWeight, levelSet, sum_range_succ]
  | append_singleton s z _ =>
    have hshift : rowWeight f (a :: lo, s, z :: hi) =
        rowWeight (fun S => f (insert a S)) (lo, s, hi) := by
      simp [rowWeight, levelSet]
    simp only [splitRow, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.reverse_reverse, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [rowWeight_snoc f lo (s ++ [z]) hi a, hshift,
      rowWeight_snoc (fun S => f (insert a S)) lo s hi z, add_assoc]
    have he : (lo ++ (s ++ [z])).toFinset = insert z (lo ++ s).toFinset := by
      ext x
      simp
    rw [he, add_comm (f (insert a _))]

theorem splitRows_weight (a : α) (f : Finset α → ℕ) (P : List (ChainRow α)) :
    ((P.flatMap (splitRow a)).map (rowWeight f)).sum =
      (P.map (rowWeight (fun S => f S + f (insert a S)))).sum := by
  induction P with
  | nil => rfl
  | cons r P ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, splitRow_weight,
      ih, List.map_cons, List.sum_cons]

theorem decompose (C : Finset α) : ∃ P : List (ChainRow α), Decomposes C P := by
  induction C using Finset.induction_on with
  | empty =>
    refine ⟨[([], [], [])], ?_, ?_⟩
    · simp [goodRow, fullRow]
    · intro f
      simp [rowWeight, levelSet]
  | @insert a C ha ih =>
    obtain ⟨P, hgood, hsum⟩ := ih
    refine ⟨P.flatMap (splitRow a), ?_, ?_⟩
    · intro q hq
      obtain ⟨r, hr, hqr⟩ := List.mem_flatMap.mp hq
      exact splitRow_good ha (hgood r hr) q hqr
    · intro f
      rw [splitRows_weight, hsum, sum_add_distrib, sum_powerset_insert ha]

end OrderCover
