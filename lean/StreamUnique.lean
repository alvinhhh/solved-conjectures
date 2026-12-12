import StreamOrder
import StreamRate

/-! The sorted representative is a singleton. The cross terms in a
descending-pair count are fixed by the marker ranks and the total counts. -/
noncomputable section
namespace BinomialRows.Stream
variable {α : Type*} [LinearOrder α] {z : α} {u v w : List α}
  {R : Other z → ℕ → ℕ}

private theorem ordered_pairs (hw : Ordered z w) (h : Tracks z R w)
    (g : Tracks z R v) (hp : w.Perm v) :
    (∀ x y, y < x → occ [x,y] w ≤ occ [x,y] v) ∧
    ((∀ x y, y < x → occ [x,y] w = occ [x,y] v) → w = v) := by
  induction hw generalizing R v with
  | last l _ hs =>
    have hz := (ascending l).mp hs
    refine ⟨fun x y hxy => by rw [hz _ _ hxy]; omega,fun e => ?_⟩
    apply hp.eq_of_pairwise' hs
    exact (ascending _).mpr (fun x y hy => (e x y hy).symm.trans (hz x y hy))
  | more l b hl hs _ ih =>
    have height := hp.count_eq z
    rw [List.count_append,List.count_cons_self,hl,zero_add] at height
    obtain ⟨k,f,rfl,hk⟩ := split_at (show 0 < v.count z by omega)
    have front : l.Perm k := by
      apply List.perm_iff_count.mpr
      intro x
      by_cases hx : x = z
      · subst x; exact hl.trans hk.symm
      · exact (h.head hl ⟨x,hx⟩).trans (g.head hk ⟨x,hx⟩).symm
    have back : b.Perm f := by
      apply List.perm_iff_count.mpr
      intro x
      have hc := hp.count_eq x
      rw [List.count_append,List.count_append,List.count_cons,List.count_cons,front.count_eq] at hc
      omega
    obtain ⟨low,eq⟩ := ih (h.tail hl) (g.tail hk) back
    have cancel (x y) (hy : y < x) :
        occ [x,y] (k++z::f) + occ [x,y] b =
        occ [x,y] (l++z::b) + occ [x,y] k + occ [x,y] f := by
      rw [pair_append,pair_append,(ascending l).mp hs x y hy,front.count_eq,
        (back.cons z).count_eq,pair_cons,pair_cons,back.count_eq]
      omega
    constructor
    · intro x y hy
      have := low x y hy
      have := cancel x y hy
      omega
    · intro he
      have zero (x y) (hy : y < x) : occ [x,y] k = 0 ∧ occ [x,y] b = occ [x,y] f := by
        have := he x y hy
        have := low x y hy
        have := cancel x y hy
        omega
      have fl : l = k := front.eq_of_pairwise' hs ((ascending k).mpr (fun x y hy => (zero x y hy).1))
      rw [fl,eq (fun x y hy => (zero x y hy).2)]

def UniqueClass (k : ℕ) (w : List α) := ∀ v : List α, Equivalent k v w → v = w

theorem UniqueClass.initial {k : ℕ} (h : UniqueClass k (u++v)) : UniqueClass k u := by
  intro a he
  exact List.append_cancel_right (h _ (equiv_suffix he v))

theorem UniqueClass.least {k : ℕ} (h : UniqueClass k w) : Least k w := by
  intro v hv
  rw [h _ hv]
  exact lt_irrefl w

variable {n d P : ℕ} [NeZero P]

theorem unique_grid [Fintype α] (n : ℕ) (hd : 1 ≤ d) (c : Grid z d P) :
    ∃ w, StreamWord z n d (ranks n c) w ∧ UniqueClass (d+2) w := by
  obtain ⟨w,hw⟩ := grid_words n hd c
  obtain ⟨v,hv,ht,hp⟩ := order_gaps (R:=ranks n c) (w:=w) hw.track (fun j => ranks_mono n (c j))
  have uniq : UniqueClass (d+2) v := by
    intro u hu
    have hu' : Tracks z (ranks n c) u := fun j =>
      recover z j.val _ (aim n (c j)) hd (span_aim z n _ hd)
        (fun i => (aim_bounds n (c j) i).1) (fun i => (aim_bounds n (c j) i).2) hu (ht j)
    have perm : v.Perm u := List.perm_iff_count.mpr (fun a => by
      rw [← occ_one,← occ_one]; exact (hu [a] (by simp)).symm)
    exact ((ordered_pairs hv ht hu' perm).2 (fun x y _ => (hu [x,y] (by simp)).symm)).symm
  exact ⟨v,⟨(hp.count_eq z).trans hw.refs,uniq.least,ht,hw.start,hw.slope⟩,uniq⟩

end BinomialRows.Stream

#print axioms BinomialRows.Stream.UniqueClass
#print axioms BinomialRows.Stream.UniqueClass.initial
#print axioms BinomialRows.Stream.UniqueClass.least
#print axioms BinomialRows.Stream.unique_grid
