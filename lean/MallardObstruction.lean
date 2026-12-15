import MallardBasic

namespace Mallard
variable {n : ℕ} {q : Vec n} {c : Fin n} {x y : V n}

theorem invariant {R : V n → V n → Prop} (f : V n → Prop)
    (moves : ∀ a b w, R a b → (f (a+w) ↔ f (b+w))) (h : Path R x y) :
    f x ↔ f y := by
  induction h with
  | refl => rfl
  | move w e => exact moves _ _ w e
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

def Narrow (v : V n) : Prop := ∃ i, ∀ j, j ≠ i → v.1 j = 0

private theorem spare (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c]
  have bc : b ≠ c := by simp [b,c]
  by_contra! h
  have ha := h a
  have hb := h b
  have hc := h c
  by_cases ia : a = i <;> by_cases ib : b = i <;> by_cases ic : c = i <;> grind

theorem thick (hn : 3 ≤ n) (hq : ∀ i, 3 ≤ q i) {u v : V n}
    (e : trades q c u v) (hu : 0 < u.2) (w : V n) : ¬Narrow (v+w) := by
  rintro ⟨i,h⟩
  rcases e with ⟨rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨j,k,_,rfl,rfl⟩
  · obtain ⟨k,ki,_⟩ := spare hn i i
    have hz := h k ki
    simp only [four,Prod.fst_add,Pi.add_apply] at hz
    have := hq k
    omega
  · obtain ⟨k,ki,kj⟩ := spare hn i j
    have hz := h k ki
    simp only [rest,Prod.fst_add,Pi.add_apply,kj,ite_false] at hz
    have := hq k
    omega
  · exact (lt_irrefl 0) hu

theorem packet_small (hq : ∀ i, 3 ≤ q i) (i : Fin n) (w : V n)
    (h : ∀ j, (packet q i+w).1 j ≤ 1) : False := by
  have := h i
  simp [packet,atom] at this
  have := hq i
  omega

private theorem match_left (hq : ∀ i, 3 ≤ q i) (e : trades q c x y) (hx : 0 < x.2)
    {u v : V n} (t : trades q c u v) (w : V n) (eq : u+w = x) :
    u = x ∧ v = y := by
  have small : ∀ j, (u+w).1 j ≤ 1 := by
    rw [eq]
    rcases e with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,j,_,rfl,rfl⟩
    · simp
    · intro j;by_cases h : j = i <;> simp [atom,h]
    · exact False.elim ((lt_irrefl 0) hx)
  have he := congrArg Prod.snd eq
  rcases t with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,j,_,rfl,rfl⟩
  · rcases e with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,j,_,rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · simp only [Prod.snd_add] at he;omega
    · exact False.elim ((lt_irrefl 0) hx)
  · have hh := congrArg (fun z : V n => z.1 i) eq
    rcases e with ⟨rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨j,k,_,rfl,rfl⟩
    · simp [atom] at hh
    · by_cases h : i = j
      · subst j;exact ⟨rfl,rfl⟩
      simp [atom,h] at hh
    · exact False.elim ((lt_irrefl 0) hx)
  · exact False.elim (packet_small hq i w small)

theorem isolated (hn : 3 ≤ n) (hq : ∀ i, 3 ≤ q i) (e : trades q c x y)
    (hx : 0 < x.2) : ¬Path (fun u v => trades q c u v ∧ (u ≠ x ∨ v ≠ y)) x y := by
  have narrow : Narrow x ∧ ∀ j, x.1 j ≤ 1 := by
    rcases e with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨i,j,_,rfl,rfl⟩
    · exact ⟨⟨c,by simp⟩,by simp⟩
    · exact ⟨⟨i,fun j h => by simp [atom,h]⟩,fun j => by by_cases h : j = i <;> simp [atom,h]⟩
    · exact False.elim ((lt_irrefl 0) hx)
  have hy : y.2 = 0 := by
    rcases e with ⟨_,rfl⟩|⟨i,_,rfl⟩|⟨i,j,_,_,rfl⟩ <;> rfl
  intro path
  suffices eq : y = x by rw [eq] at hy;omega
  refine (invariant (fun a => a = x) ?_ path).mp rfl
  rintro u v w ⟨t,del⟩
  constructor
  · intro h
    obtain ⟨r,s⟩ := match_left hq e hx t w h
    exact False.elim (del.elim (· r) (· s))
  · intro h
    exfalso
    by_cases hu : 0 < u.2
    · exact thick hn hq t hu w (h.symm ▸ narrow.1)
    rcases t with ⟨rfl,_⟩|⟨i,rfl,_⟩|⟨i,j,_,_,rfl⟩
    · exact hu (by simp)
    · exact hu (by simp)
    exact packet_small hq j w (h.symm ▸ narrow.2)

end Mallard
