import StreamWords
import Mathlib.Data.List.Sort

/-! Sorting the intervals between markers makes all descending pairs
inside any one interval disappear. -/
noncomputable section
namespace BinomialRows.Stream
variable {α : Type*} [LinearOrder α] {z : α} {w v : List α}

inductive Ordered (z : α) : List α → Prop
  | last (g : List α) (hz : g.count z = 0) (hs : g.Pairwise (· ≤ ·)) : Ordered z g
  | more (g u : List α) (hz : g.count z = 0) (hs : g.Pairwise (· ≤ ·))
      (rest : Ordered z u) : Ordered z (g ++ z::u)

def Tracks (z : α) (R : Other z → ℕ → ℕ) (w : List α) : Prop :=
  ∀ j, Follows z j.val (R j) w

theorem pair_cons (x y a : α) (u : List α) :
    occ [x,y] (a::u) = occ [x,y] u + if x = a then u.count y else 0 := by
  rw [occ,occ_one]

theorem pair_append (x y : α) (u v : List α) :
    occ [x,y] (u++v) = occ [x,y] u + occ [x,y] v + u.count x * v.count y := by
  induction u with
  | nil => simp [occ]
  | cons a u ih =>
    rw [List.cons_append,pair_cons,pair_cons,ih,List.count_append,
      List.count_cons]
    by_cases h : x = a
    · subst a; simp; ring
    · simp [h,Ne.symm h]

theorem ascending (w : List α) :
    w.Pairwise (· ≤ ·) ↔ ∀ x y, y < x → occ [x,y] w = 0 := by
  induction w with
  | nil => simp [occ]
  | cons a w ih =>
    rw [List.pairwise_cons,ih]
    constructor
    · rintro ⟨ha,hw⟩ x y hy
      rw [occ,hw _ _ hy,occ_one]
      split
      · rename_i he
        subst x
        rw [List.count_eq_zero_of_not_mem (fun h => (ha _ h).not_gt hy)]
      · rfl
    · intro h
      refine ⟨?_,?_⟩
      · intro y hy
        by_contra! hlt
        have hh := h a y hlt
        rw [occ,ite_eq_left rfl,occ_one] at hh
        have he := List.count_pos_iff.mpr hy
        omega
      · intro x y hy
        have hh := h x y hy
        rw [occ] at hh
        omega

def restRank {z : α} (R : Other z → ℕ → ℕ) := fun j i => R j (i+1) - R j 0

variable {R : Other z → ℕ → ℕ} {g : List α}

theorem Tracks.head (h : Tracks z R (g++z::w)) (hz : g.count z = 0) (j : Other z) :
    g.count j.val = R j 0 := (h j _ _ rfl).trans (by rw [hz])

theorem Tracks.tail (h : Tracks z R (g++z::w)) (hz : g.count z = 0) :
    Tracks z (restRank R) w := by
  intro j a b e
  have he := h j (g ++ z::a) b (by rw [e]; simp)
  rw [List.count_append,List.count_append,List.count_cons_of_ne (Ne.symm j.property),
    List.count_cons_self,hz,zero_add,h.head hz j] at he
  unfold restRank
  omega

theorem Tracks.fresh (R : Other z → ℕ → ℕ) (hz : g.count z = 0) : Tracks z R g := by
  intro j u v e
  rw [e,List.count_append,List.count_cons_self] at hz
  omega

theorem Tracks.prepend (h : Tracks z (restRank R) w) (hm : ∀ j, Monotone (R j))
    (hz : g.count z = 0) (hc : ∀ j : Other z, g.count j.val = R j 0) :
    Tracks z R (g++z::w) := by
  intro j
  apply (Tracks.fresh R hz j).join
  · intro u b e
    cases u with
    | nil => simp [hc,hz]
    | cons a t =>
      obtain ⟨he,rfl⟩ := List.cons.inj e
      subst a
      simpa [Ne.symm j.property,hz,hc,restRank] using h j t b rfl
  · intro i
    rw [hc]
    exact hm _ (Nat.zero_le _)

theorem order_gaps (h : Tracks z R w) (hm : ∀ j, Monotone (R j)) :
    ∃ v, Ordered z v ∧ Tracks z R v ∧ v.Perm w := by
  suffices aux : ∀ m : ℕ, ∀ (R : Other z → ℕ → ℕ) (u : List α), u.count z = m →
      Tracks z R u → (∀ j, Monotone (R j)) → ∃ v, Ordered z v ∧ Tracks z R v ∧ v.Perm u from
    aux _ _ w rfl h hm
  intro m
  induction m with
  | zero =>
    intro T u hu _ _
    have hs := List.pairwise_mergeSort' (· ≤ ·) u
    have hp := List.mergeSort_perm u (fun a b => decide (a ≤ b))
    have hz := (hp.count_eq z).trans hu
    exact ⟨_,.last _ hz hs,Tracks.fresh T hz,hp⟩
  | succ m ih =>
    intro T u hu ht hm
    obtain ⟨l,b,rfl,hl⟩ := split_at (show 0 < u.count z by omega)
    rw [List.count_append,List.count_cons_self,hl,zero_add] at hu
    obtain ⟨v,hv,hf,he⟩ := ih (restRank T) b (Nat.succ.inj hu) (ht.tail hl)
      (fun j _ _ hh => Nat.sub_le_sub_right (hm j (Nat.succ_le_succ hh)) _)
    have hs := List.pairwise_mergeSort' (· ≤ ·) l
    have hp := List.mergeSort_perm l (fun a b => decide (a ≤ b))
    have hz := (hp.count_eq z).trans hl
    exact ⟨_,.more _ _ hz hs hv,hf.prepend hm hz (fun j => (hp.count_eq _).trans (ht.head hl j)),
      hp.append (he.cons z)⟩

end BinomialRows.Stream

#print axioms BinomialRows.Stream.Ordered
#print axioms BinomialRows.Stream.Tracks
#print axioms BinomialRows.Stream.pair_cons
#print axioms BinomialRows.Stream.pair_append
#print axioms BinomialRows.Stream.ascending
#print axioms BinomialRows.Stream.restRank
#print axioms BinomialRows.Stream.Tracks.head
#print axioms BinomialRows.Stream.Tracks.tail
#print axioms BinomialRows.Stream.Tracks.fresh
#print axioms BinomialRows.Stream.Tracks.prepend
#print axioms BinomialRows.Stream.order_gaps
