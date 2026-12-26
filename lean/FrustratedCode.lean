import FrustratedLast

/-! Bijection between successful words and paths of height and rank pairs. -/
namespace Frustrated

abbrev Mark := Nat × Nat
abbrev Code := List Mark

def ht : Code → Nat
  | [] => 0
  | a :: _ => a.1

def valid : Code → Prop
  | [] => True
  | a :: c => valid c ∧ allowed (ht c) a.1 a.2

def build : Code → List Nat
  | [] => []
  | a :: c => extend (build c) (ht c) a.1 a.2

theorem build_length (c : Code) : (build c).length = c.length := by
  induction c with
  | nil => rfl
  | cons _ _ ih => simp only [build, extend, List.length_cons, List.length_map, ih]

theorem build_full {c : Code} (v : valid c) : full (build c) (ht c) := by
  induction c with
  | nil => exact ⟨_,Run.nil⟩
  | cons a c ih =>
    rw [valid] at v
    exact extend_full (ih v.1) v.2

theorem build_inj {c d : Code} (v : valid c) (w : valid d)
    (e : build c = build d) : c = d := by
  induction c generalizing d with
  | nil => cases d with
    | nil => rfl
    | cons => simp [build,extend] at e
  | cons a c ih =>
    cases d with
    | nil => simp [build,extend] at e
    | cons b d =>
      have hh := full_unique (e ▸ build_full v) (build_full w)
      change a.1 = b.1 at hh
      rw [valid] at v w
      simp only [build,extend,List.cons.injEq] at e
      have ab := Prod.ext hh e.1
      subst b
      obtain ⟨he,_⟩ := extension_unique (build_full v.1) (build_full w.1) v.2 w.2 e.2
      rw [ih v.1 w.1 he]

theorem full_code {xs h} (u : full xs h) :
    ∃ c, valid c ∧ build c = xs ∧ ht c = h := by
  generalize hn : xs.length = n
  induction n generalizing xs h with
  | zero =>
    have hx := List.length_eq_zero_iff.mp hn
    subst xs
    exact ⟨[],True.intro,rfl,full_unique (build_full (c := []) True.intro) u⟩
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons r xs =>
      obtain ⟨ys,k,a,b,e⟩ := full_decompose u
      rw [e,List.length_cons,List.length_map] at hn
      obtain ⟨c,v,eq,ek⟩ := ih a (Nat.succ.inj hn)
      refine ⟨(h,r) :: c,?_,?_,rfl⟩
      · rw [valid,ek]
        exact ⟨v,b⟩
      · simp only [build,extend,eq,ek,e]

def preferences (c : Code) := (build c).reverse

theorem decode_iff {n word} : successful n word ↔
    ∃ c, valid c ∧ c.length = n ∧ preferences c = word := by
  constructor
  · rintro ⟨len,f,h,u⟩
    have a : full word.reverse h := by
      unfold full
      rw [List.length_reverse,len]
      exact ⟨f,u⟩
    obtain ⟨c,v,e,_⟩ := full_code a
    refine ⟨c,v,?_,?_⟩
    · rw [← build_length,e,List.length_reverse,len]
    · rw [preferences,e,List.reverse_reverse]
  · rintro ⟨c,v,rfl,rfl⟩
    obtain ⟨f,a⟩ := build_full v
    rw [build_length] at a
    refine ⟨by rw [preferences,List.length_reverse,build_length],f,ht c,?_⟩
    rw [preferences,List.reverse_reverse]
    exact a

end Frustrated
