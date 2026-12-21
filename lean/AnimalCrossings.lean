import AnimalOrder

/-! A bridge is determined by the edge labels of the steps away from the origin. -/

namespace DirectedAnimals.Acute

open List
open scoped Classical

open Walk

def edgeOf (x : ℤ) := if 0 < x then x-1 else x

inductive Closed : ℤ → List ℤ → Prop
  | nil : Closed 0 []
  | out (z : ℤ) {w} : Closed (dst z) w → Closed (src z) (dst z::w)
  | back (z : ℤ) {w} : Closed (src z) w → Closed (dst z) (src z::w)

def outward (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: w =>
    if x.natAbs < y.natAbs then edgeOf y :: outward y w else outward y w

variable {x y z : ℤ} {p w t : List ℤ}

theorem edge_dst (y : ℤ) : edgeOf (dst y) = y := by
  unfold edgeOf dst
  split_ifs <;> omega

theorem dst_inj (e : dst y = dst z) : y = z := by
  simpa only [edge_dst] using congrArg edgeOf e

theorem dst_ne (y : ℤ) : dst y ≠ 0 := by unfold dst; split <;> omega

theorem edge_right (h : x ≠ 0) : dst (edgeOf x) = x := by
  unfold dst edgeOf
  split_ifs <;> omega

theorem step_size (y : ℤ) : (dst y).natAbs = (src y).natAbs + 1 := by
  unfold dst src
  split_ifs <;> omega

theorem adj_out (y : ℤ) : adjacent (src y) (dst y) := by
  unfold adjacent dst src
  split_ifs <;> omega

theorem adj_back (y : ℤ) : adjacent (dst y) (src y) := by
  unfold adjacent dst src
  split_ifs <;> omega

theorem step_cases (h : adjacent x y) :
    ∃ a, (x = src a ∧ y = dst a) ∨ (x = dst a ∧ y = src a) := by
  refine ⟨min x y,?_⟩
  unfold adjacent at h
  unfold src dst
  split_ifs <;> omega

theorem can_src (y : ℤ) : can (src y) y := by
  unfold can src
  split <;> omega

theorem can_back (h : can (src y) z) : can (dst y) z := by
  unfold can at *
  unfold dst
  unfold src at h
  split at * <;> omega

theorem can_drop (h : can (dst y) z) (e : dst y ≠ src z) : can (src y) z := by
  unfold can at *
  unfold dst at h e
  unfold src at e ⊢
  split_ifs at * <;> omega

theorem cannot_skip (h : src z = dst y) : ¬can (src y) z := by
  unfold can src
  unfold src dst at h
  split_ifs at * <;> omega

@[simp] theorem outward_out (z : ℤ) (t : List ℤ) :
    outward (src z) (dst z :: t) = z :: outward (dst z) t := by
  rw [outward,ite_eq_left (by rw [step_size]; omega),edge_dst]

@[simp] theorem outward_back (z : ℤ) (t : List ℤ) :
    outward (dst z) (src z :: t) = outward (src z) t := by
  rw [outward,ite_eq_right (by rw [step_size]; omega)]

theorem Closed.path (a : Closed x w) : chain x (outward x w) := by
  induction a with
  | nil => trivial
  | out z _ ih => rw [outward_out]; exact ⟨can_src _,ih⟩
  | @back z w _ ih =>
    rw [outward_back]
    cases e : outward (src z) w with
    | nil => trivial
    | cons y u =>
      rw [e] at ih
      exact ⟨can_back ih.1,ih.2⟩

theorem Closed.length (a : Closed x w) :
    w.length = 2*(outward x w).length+x.natAbs := by
  induction a with
  | nil => rfl
  | out z _ ih =>
    rw [outward_out,length_cons,length_cons]
    have := step_size z
    omega
  | back z _ ih =>
    rw [outward_back,length_cons,step_size]
    omega

theorem Closed.ends_zero (a : Closed x w) (h : p.headD 0 = x) :
    (w.reverse++p).headD 0 = 0 := by
  induction a generalizing p with
  | nil => exact h
  | out z _ ih | back z _ ih =>
    rw [reverse_cons,append_assoc,singleton_append]
    exact ih rfl

theorem Closed.of_return (a : legal p w) (g : (w.reverse++p).headD 0 = 0) :
    Closed (p.headD 0) w := by
  induction w generalizing p with
  | nil =>
    change p.headD 0 = 0 at g
    rw [g]
    exact .nil
  | cons y w ih =>
    rw [reverse_cons,append_assoc,singleton_append] at g
    have b : Closed y w := ih a.2.2 g
    obtain ⟨z,⟨hx,rfl⟩|⟨hx,rfl⟩⟩ := step_cases a.1
    · rw [hx]; exact .out z b
    · rw [hx]; exact .back z b

theorem Closed.out_not_back (a : Closed (src z) t) (e : src y = dst z)
    (f : outward (src z) t = y :: w) : False := by
  have p := a.path
  rw [f] at p
  exact cannot_skip e p.1

theorem Closed.unique_aux (a : Closed x w) (b : Closed y t)
    (e : x = y) (f : outward x w = outward y t) : w = t := by
  induction a generalizing y t with
  | nil =>
    have u := b.length
    rw [← f,← e] at u
    exact (length_eq_zero_iff.mp u).symm
  | out z h ih =>
    rw [outward_out] at f
    cases b with
    | nil => simp [outward] at f
    | out u b =>
      rw [outward_out] at f
      obtain ⟨rfl,v⟩ := cons.inj f
      rw [ih b rfl v]
    | back u b =>
      rw [outward_back] at f
      exact False.elim (b.out_not_back e f.symm)
  | back z h ih =>
    rw [outward_back] at f
    cases b with
    | nil => exact False.elim (dst_ne _ e)
    | out u b =>
      rw [outward_out] at f
      exact False.elim (h.out_not_back e.symm f)
    | back u b =>
      rw [outward_back] at f
      obtain rfl := dst_inj e
      rw [ih b rfl f]

theorem Closed.unique (a : Closed x w) (b : Closed x t)
    (f : outward x w = outward x t) : w = t := a.unique_aux b rfl f

theorem closed_exists (h : chain x t) : ∃ w, Closed x w ∧ outward x w = t := by
  suffices ∀ n : ℕ, 2*t.length+x.natAbs ≤ n →
      ∃ w, Closed x w ∧ outward x w = t from this _ le_rfl
  intro n
  induction n generalizing x t with
  | zero =>
    intro hn
    have ht : t.length = 0 := by omega
    obtain rfl := length_eq_zero_iff.mp ht
    obtain rfl : x = 0 := by omega
    exact ⟨[],.nil,rfl⟩
  | succ n ih =>
    intro hn
    by_cases e : ∃ z u, t = z::u ∧ x = src z
    · obtain ⟨z,u,rfl,rfl⟩ := e
      rw [length_cons] at hn
      obtain ⟨w,hw,v⟩ := ih h.2 (by rw [step_size]; omega)
      exact ⟨_ , .out z hw,by rw [outward_out,v]⟩
    by_cases zero : x = 0
    · subst x
      cases t with
      | nil => exact ⟨[],.nil,rfl⟩
      | cons z u =>
        have a := h.1
        apply False.elim
        apply e
        refine ⟨z,u,rfl,?_⟩
        unfold can at a
        unfold src
        split <;> omega
    obtain ⟨z,rfl⟩ : ∃ z, x = dst z := ⟨edgeOf x,(edge_right zero).symm⟩
    have c : chain (src z) t := by
      cases t with
      | nil => trivial
      | cons y u => exact ⟨can_drop h.1 (fun v => e ⟨y,u,rfl,v⟩),h.2⟩
    rw [step_size] at hn
    obtain ⟨w,hw,v⟩ := ih c (by omega)
    exact ⟨_,.back z hw,by rw [outward_back,v]⟩

end DirectedAnimals.Acute
