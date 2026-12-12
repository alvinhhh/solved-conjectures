import LineWord

namespace KuhnLine.Code
variable {n p d : ℕ}

def bit (w : Word n p) (i j : Fin n) : Bool :=
  w (index n p (.inr (i,j)))

def rows (w : Word n p) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ j, bit w i j = true)

theorem rows_bound (w : Word n p) : (rows w).card ≤ n := by
  simpa using (rows w).card_le_univ

theorem rows_emit (b : Box p d) (h : d ≤ n) :
    (rows (emit n b.node)).card = d := by
  let e : Fin d ↪ Fin n := ⟨fun i => i.castLE h,fun i j t => Fin.ext (congrArg (@Fin.val n) t)⟩
  have eq : rows (emit n b.node) = Finset.univ.map e := by
    ext i
    simp only [rows,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,bit,emit_wire,data]
    constructor
    · rintro ⟨j,a⟩
      split at a
      · next hi => exact ⟨⟨i.val,hi⟩,rfl⟩
      · contradiction
    · rintro ⟨j,rfl⟩
      refine ⟨(b.steps j).castLE h,?_⟩
      have a : (e j).val < d := j.isLt
      rw [dite_eq_left a,decide_eq_true_eq]
      rfl
  simp [eq]

def axis (w : Word n p) (h : d ≤ n) (i : Fin d) : Fin d :=
  if u : ∃ j : Fin d, bit w (i.castLE h) (j.castLE h) = true then
    Fin.find _ u
  else i

theorem axis_emit (b : Box p d) (h : d ≤ n) :
    axis (emit n b.node) h = ⇑b.steps := by
  funext i
  have u : ∃ j : Fin d, bit (emit n b.node) (i.castLE h) (j.castLE h) = true :=
    ⟨b.steps i,by simp [bit,emit_wire,data,i.isLt]⟩
  rw [axis,dite_eq_left u]
  have only_axis (j : Fin d) (a : bit (emit n b.node) (i.castLE h) (j.castLE h) = true) :
      j = b.steps i := by
    simp only [bit,emit_wire,data,Fin.val_castLE,dite_eq_left i.isLt,decide_eq_true_eq] at a
    exact Fin.ext a.symm
  exact only_axis _ (Fin.find_spec u)

def asOrder (r : Fin d → Fin d) : Order d :=
  if h : distinct r = true then inverseOrder r h else 1

theorem asOrder_apply (π : Order d) : asOrder π = π := by
  rw [asOrder,dite_eq_left ((distinct_iff _).mpr π.injective)]
  ext
  rfl

def atRows (hp : 0 < p) (w : Word n p) (d : ℕ) (h : d ≤ n) : Node p :=
  ⟨d,fun j => field hp w (j.castLE h),asOrder (axis w h)⟩

def parse (hp : 0 < p) (w : Word n p) : Node p :=
  atRows hp w (rows w).card (rows_bound w)

theorem parse_bound (hp : 0 < p) (w : Word n p) : (parse hp w).1 ≤ n := rows_bound w

theorem parse_emit (hp : 0 < p) (v : Node p) (h : v.1 ≤ n) :
    parse hp (emit n v) = v := by
  obtain ⟨d,b⟩ := v
  change parse hp (emit n b.node) = b.node
  have eq : (fun j : Fin d => field hp (emit n b.node) (j.castLE h)) = b.base :=
    funext (field_emit hp b h)
  simp only [parse,rows_emit b h]
  rw [atRows,eq,axis_emit,asOrder_apply]
  rfl

end KuhnLine.Code

#print axioms KuhnLine.Code.bit
#print axioms KuhnLine.Code.rows
#print axioms KuhnLine.Code.rows_bound
#print axioms KuhnLine.Code.rows_emit
#print axioms KuhnLine.Code.axis
#print axioms KuhnLine.Code.axis_emit
#print axioms KuhnLine.Code.asOrder
#print axioms KuhnLine.Code.asOrder_apply
#print axioms KuhnLine.Code.atRows
#print axioms KuhnLine.Code.parse
#print axioms KuhnLine.Code.parse_bound
#print axioms KuhnLine.Code.parse_emit
