import OrderChains

/-! Simple paths that enter a shared permutation. -/
namespace OrderCover
open Finset
variable {α : Type*} [DecidableEq α]

/-- Vertices reached after each move, excluding the starting vertex. -/
def post (v : List α) : List α → List (List α)
  | [] => []
  | x :: l => move v x :: post (move v x) l

theorem post_append (v w t : List α) :
    post v (w ++ t) = post v w ++ post (finish v w) t := by
  induction w generalizing v with
  | nil => rfl
  | cons x l ih => simp [post,ih,finish]

private theorem post_head {v w u : List α} (h : u ∈ post v w) :
    ∃ a ∈ w, u.head? = some a := by
  induction w generalizing v with
  | nil => simp [post] at h
  | cons x w ih =>
    rw [post,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x,by simp,rfl⟩
    obtain ⟨a,ha,e⟩ := ih h
    exact ⟨a, List.mem_cons_of_mem _ ha,e⟩

private theorem post_distinct (v : List α) {w : List α} (nd : w.Nodup) :
    (post v w).Nodup := by
  induction w generalizing v with
  | nil => simp [post]
  | cons x w ih =>
    obtain ⟨nw,nd⟩ := List.nodup_cons.mp nd
    rw [post,List.nodup_cons]
    refine ⟨fun h => ?_,ih _ nd⟩
    obtain ⟨a,ha,e⟩ := post_head h
    exact nw ((Option.some.inj (show some x = some a from e)).symm ▸ ha)

private theorem penultimate (v : List α) {w : List α} (nd : w.Nodup)
    (x a : α) (t : List α) (hx : w.head? ≠ some x)
    (mem : x :: a :: t ∈ post v w) : a ∈ w := by
  induction w generalizing v with
  | nil => simp [post] at mem
  | cons y w ih =>
    obtain ⟨nw,nd⟩ := List.nodup_cons.mp nd
    rw [post,List.mem_cons] at mem
    rcases mem with h|h
    · exact (hx (congrArg List.head? h.symm)).elim
    cases w with
    | nil => simp [post] at h
    | cons z w =>
      by_cases e : z = x
      · subst z
        rw [post,List.mem_cons] at h
        rcases h with h|h
        · have ny : y ≠ x := fun eq => nw (by simp [eq])
          simp [move,ny] at h
          simp [h.1]
        obtain ⟨b,hb,he⟩ := post_head h
        have xb : x = b := Option.some.inj he
        exact ((List.nodup_cons.mp nd).1 (xb.symm ▸ hb)).elim
      exact List.mem_cons_of_mem y (ih _ nd (by simp [e]) h)

/-- Put the marker last at the starting vertex. -/
def seed (P R B : List α) (x : α) := (R ++ B) ++ (P.erase x ++ [x])

def entry (P : List α) (x : α) :=
  if P.reverse.head? = some x then P.reverse else x :: P.reverse

private theorem stack (v P : List α) (h : P.Nodup) (dis : ∀ y ∈ P, y ∉ v) :
    finish (v ++ P) P.reverse = P ++ v := by
  induction P generalizing v with
  | nil => simp [finish]
  | cons x p ih =>
    obtain ⟨np,nd⟩ := List.nodup_cons.mp h
    have inv (u u' w : List α) (e : u.erase x = u'.erase x) :
        (finish u w).erase x = (finish u' w).erase x := by
      induction w generalizing u u' with
      | nil => exact e
      | cons y w ih' =>
        apply ih' (move u y) (move u' y)
        by_cases hy : y = x
        · simp [hy,move,e]
        simp only [move,List.erase_cons_tail (show ¬ (y == x) by simpa using hy)]
        rw [List.erase_comm y x,e,List.erase_comm]
    have xv := dis x (by simp)
    have eq := inv (v ++ x :: p) (v ++ p) p.reverse (by
      rw [List.erase_append_right _ xv,List.erase_append_right _ xv,List.erase_cons_head,
        List.erase_of_not_mem np])
    rw [ih v nd (fun y hy => dis y (by simp [hy])),List.erase_of_not_mem
        (show x ∉ p ++ v by simp [np,xv])] at eq
    rw [List.reverse_cons,show finish (v ++ x :: p) (p.reverse ++ [x]) =
      move (finish (v ++ x :: p) p.reverse) x by simp [finish]]
    simp [move,eq]

theorem enter {P R B : List α} {x : α} (hx : x ∈ P)
    (nd : (P ++ (R ++ B)).Nodup) :
    finish (seed P R B x) (entry P x) = P ++ (R ++ B) := by
  have same (v : List α) (w : List α) (hw : x ∈ w) :
      finish (move v x) w = finish v w := by
    obtain ⟨u,t,e⟩ := List.append_of_mem hw
    rw [e,show finish (move v x) (u ++ x :: t) =
      finish (move (finish (move v x) u) x) t by simp [finish],reset]
    simp [finish]
  let v := (R ++ B) ++ P
  have vd : v.Nodup := List.perm_append_comm.nodup_iff.mp nd
  have a := List.nodup_append.mp nd
  have sx : seed P R B x = source v x := by
    unfold seed source v
    rw [List.erase_append_right P (show x ∉ R ++ B from fun h => a.2.2 _ hx _ h rfl)]
    simp only [List.append_assoc]
  have e : move (seed P R B x) x = move v x := by rw [sx,source_move vd]
  have ha := same v P.reverse (List.mem_reverse.mpr hx)
  have sb := same (seed P R B x) P.reverse (List.mem_reverse.mpr hx)
  rw [e,ha] at sb
  have fin : finish v P.reverse = P ++ (R ++ B) :=
    stack _ _ a.1 (fun y hy h => a.2.2 _ hy _ h rfl)
  rw [entry]
  split
  · exact sb.symm.trans fin
  · change finish (move (seed P R B x) x) P.reverse = _
    rw [e,ha,fin]


private theorem seed_first {P R B : List α} {x : α} (len : 2 ≤ B.length)
    (nd : (P ++ (R ++ B)).Nodup) :
    ∃ a u, seed P R B x = a :: u ∧ a ∉ P := by
  have h := (List.nodup_append.mp nd).2.2
  obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil (show R ++ B ≠ [] by
    intro e
    have := congrArg List.length e
    rw [List.length_append,List.length_nil] at this
    omega)
  exact ⟨a,_,by rw [seed,e]; rfl, fun ha => h _ ha a (by simp [e]) rfl⟩

private theorem seed_avoids {P R B H : List α} {x : α} (len : 2 ≤ B.length)
    (hx : x ∈ P) (nd : (P ++ (R ++ B)).Nodup) (hh : H.Sublist B) :
    seed P R B x ∉ post (P ++ (R ++ B)) H := by
  intro hit
  obtain ⟨a,ha,he⟩ := post_head hit
  have ab := hh.subset ha
  have db := (List.nodup_append.mp nd).2.1
  cases R with
  | cons r rt =>
    have ra : r = a := Option.some.inj he
    exact (List.nodup_cons.mp db).1 (by simp [ra,ab])
  | nil =>
    cases B with
    | nil => simp at len
    | cons b bs =>
      have ba : b = a := Option.some.inj he
      subst a
      obtain ⟨c,cs,ecs⟩ := List.exists_cons_of_ne_nil
        (show bs ≠ [] by rintro rfl; simp at len)
      subst bs
      have bcs := (List.nodup_cons.mp db).1
      cases hh with
      | cons _ sub => exact bcs (sub.subset ha)
      | cons_cons _ sub =>
        rw [post,List.mem_cons] at hit
        rcases hit with hit|hit
        · obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by rintro rfl; simp at hx)
          have ne := (List.nodup_append.mp nd).2.2
          have yb : y ≠ b := ne y (by simp) b (by simp)
          have yc : y ≠ c := ne y (by simp) c (by simp)
          simp [move,seed,yb,Ne.symm yc] at hit
        obtain ⟨i,hi,e⟩ := post_head hit
        have bi : b = i := Option.some.inj e
        exact bcs (bi.symm ▸ sub.subset hi)

/-- Simplicity of the whole path, including the starting order. -/
theorem chain_simple {P R B H : List α} {x : α} (len : 2 ≤ B.length)
    (hx : x ∈ P) (nd : (P ++ (R ++ B)).Nodup) (hh : H.Sublist B) :
    (seed P R B x :: post (seed P R B x) (entry P x ++ H)).Nodup := by
  let s := seed P R B x
  obtain ⟨a,u,ha,na⟩ := seed_first (x:=x) len nd
  have dn := List.nodup_append.mp nd
  have dw : (P.reverse ++ H).Nodup := List.nodup_append.mpr
    ⟨List.nodup_reverse.mpr dn.1, ((List.nodup_append.mp dn.2.1).2.1).sublist hh,
      fun y hy z hz => dn.2.2 y (List.mem_reverse.mp hy) z (List.mem_append_right R (hh.subset hz))⟩
  rw [List.nodup_cons]
  constructor
  · rw [post_append,enter hx nd,List.mem_append]
    rintro (h|h)
    · obtain ⟨i,hi,he⟩ := post_head h
      have ai : a = i := Option.some.inj (ha ▸ he : (a :: u).head? = some i)
      subst i
      rw [entry] at hi
      split at hi
      · exact na (List.mem_reverse.mp hi)
      · rcases List.mem_cons.mp hi with e | h'
        · exact na (e.symm ▸ hx)
        exact na (List.mem_reverse.mp h')
    exact seed_avoids len hx nd hh h
  rw [entry]
  split
  · exact post_distinct _ dw
  rename_i nx
  rw [List.cons_append,post,List.nodup_cons]
  refine ⟨?_,post_distinct _ dw⟩
  intro hit
  rw [post_append,List.mem_append] at hit
  rcases hit with hit|hit
  · have ax : a ≠ x := fun e => na (e.symm ▸ hx)
    rw [show move (seed P R B x) x = x :: a :: u.erase x by simp [ha,move,ax]] at hit
    exact na (List.mem_reverse.mp (penultimate _ (List.nodup_reverse.mpr dn.1) x a _ nx hit))
  obtain ⟨y,hy,he⟩ := post_head hit
  exact dn.2.2 _ hx _ (List.mem_append_right R (hh.subset hy)) (Option.some.inj he)

end OrderCover

#print axioms OrderCover.post
#print axioms OrderCover.post_append
#print axioms OrderCover.seed
#print axioms OrderCover.entry
#print axioms OrderCover.enter
#print axioms OrderCover.chain_simple
