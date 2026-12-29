import CatalanReturn

/-! Classical patterns and the exact restrictions on both first-return parts. -/
namespace CatalanReturn
open List

inductive Shape where
  | p001 | p012 | p101 | p120 | p102 | p201
  deriving DecidableEq

def hit (p : Shape) (a b c : ℕ) : Prop :=
  match p with
  | .p001 => a=b ∧ b<c
  | .p012 => a<b ∧ b<c
  | .p101 => b<a ∧ a=c
  | .p120 => c<a ∧ a<b
  | .p102 => b<a ∧ a<c
  | .p201 => b<c ∧ c<a

def Avoid (p : Shape) (w : Word) : Prop :=
  ∀ a b c, [a,b,c] <+ w → ¬hit p a b c

def Allowed (p : Shape) (u v : Word) : Prop :=
  match p with
  | .p001 => Flat v
  | .p012 => Flat u
  | .p101 => u=[] ∨ Flat v
  | .p120 => v=[] ∨ Flat u
  | .p102 => u=[] ∨ Binary v
  | .p201 => Flat u ∨ Flat v

theorem avoid_nil (p : Shape) : Avoid p [] := by
  intro a b c h
  have := h.length_le
  simp at this

theorem flat_avoid (p : Shape) {w : Word} (h : Flat w) : Avoid p w := by
  intro a b c he
  have ha := h a (he.subset (by simp))
  have hb := h b (he.subset (by simp))
  have hc := h c (he.subset (by simp))
  cases p <;> simp [hit, ha, hb, hc]

theorem avoid_sub {p : Shape} {u w : Word} (h : Avoid p w) (hu : u <+ w) :
    Avoid p u := fun a b c he => h a b c (he.trans hu)

theorem hit_succ (p : Shape) (a b c : ℕ) :
    hit p (a+1) (b+1) (c+1) ↔ hit p a b c := by
  cases p <;> simp [hit]

theorem avoid_lift (p : Shape) (u : Word) : Avoid p (liftWord u) ↔ Avoid p u := by
  constructor
  · intro h a b c he hh
    exact h (a+1) (b+1) (c+1) (he.map Nat.succ) ((hit_succ _ _ _ _).mpr hh)
  · intro h a b c he hh
    obtain ⟨w,hw,hmap⟩ := sublist_map_iff.mp he
    rcases w with _ | ⟨x,_ | ⟨y,_ | ⟨z,t⟩⟩⟩ <;> simp at hmap
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hmap
    exact h x y z hw ((hit_succ _ _ _ _).mp hh)

theorem has012 {w : Word} (hw : Cat w) (hf : ¬Binary w) : [0,1,2] <+ w := by
  obtain ⟨t,rfl⟩ := first_zero hw (by intro h; subst w; exact hf (by simp [Binary]))
  exact (has12_from hw.2 (fun h => hf (by simpa [Binary] using h))).cons_cons 0

theorem binary_of_avoid012 {w : Word} (hw : Cat w) (ha : Avoid .p012 w) : Binary w := by
  by_contra hf
  exact ha 0 1 2 (has012 hw hf) ⟨by decide,by decide⟩

theorem has02 {w : Word} (hw : Cat w) (hf : ¬Binary w) : [0,2] <+ w :=
  ((Sublist.refl [2]).cons 1 |>.cons_cons 0).trans (has012 hw hf)

theorem has_before {w : Word} {b c : ℕ} (hw : Fits 1 w) (hb : 1 < b)
    (h : [b,c] <+ w) : [1,b,c] <+ w := by
  induction w with
  | nil => exact False.elim (by have := h.length_le; simp at this)
  | cons x t ih =>
    have hx : x ≤ 1 := hw.1
    have ht : [b,c] <+ t := by
      rcases sublist_cons_iff.mp h with h' | ⟨s,e,_⟩
      · exact h'
      · have he := (List.cons.inj e).1
        omega
    by_cases he : x=1
    · subst x
      exact ht.cons_cons 1
    rw [show x=0 by omega] at hw ⊢
    exact (ih hw.2 ht).cons 0

def start (u : Word) : Word := 0 :: liftWord u

theorem start_append (u v : Word) : start u ++ v = node u v := rfl

theorem one_start {u : Word} (hu : Cat u) (hne : u ≠ []) : [1] <+ start u :=
  ((singleton_sublist.mpr (zero_mem hu hne)).map Nat.succ).cons 0

theorem two_start {u : Word} (hu : Cat u) (hf : ¬Flat u) : [1,2] <+ start u :=
  ((has01 hu hf).map Nat.succ).cons 0

theorem allowed_of_avoid {u v : Word} (p : Shape) (hu : Cat u) (hv : Cat v)
    (h : Avoid p (node u v)) : Allowed p u v := by
  cases p with
  | p001 =>
    change Flat v
    by_contra hf
    have ha : [0] <+ start u := singleton_sublist.mpr (by simp [start])
    exact h 0 0 1 (ha.append (has01 hv hf)) ⟨rfl,by decide⟩
  | p012 =>
    change Flat u
    by_contra hf
    have ha : [0,1,2] <+ start u := ((has01 hu hf).map Nat.succ).cons_cons 0
    exact h 0 1 2 (ha.trans (sublist_append_left (start u) v)) ⟨by decide,by decide⟩
  | p101 =>
    by_cases he : u=[]
    · exact Or.inl he
    apply Or.inr
    by_contra hf
    exact h 1 0 1 ((one_start hu he).append (has01 hv hf)) ⟨by decide,rfl⟩
  | p120 =>
    by_cases he : v=[]
    · exact Or.inl he
    apply Or.inr
    by_contra hf
    exact h 1 2 0 ((two_start hu hf).append (singleton_sublist.mpr (zero_mem hv he)))
      ⟨by decide,by decide⟩
  | p102 =>
    by_cases he : u=[]
    · exact Or.inl he
    apply Or.inr
    by_contra hf
    exact h 1 0 2 ((one_start hu he).append (has02 hv hf)) ⟨by decide,by decide⟩
  | p201 =>
    by_cases hf : Flat u
    · exact Or.inl hf
    apply Or.inr
    by_contra hnf
    exact h 2 0 1 ((sublist_of_cons_sublist (two_start hu hf)).append (has01 hv hnf))
      ⟨by decide,by decide⟩

theorem start_small {u : Word} (hu : Flat u) : Binary (start u) := by
  intro x hx
  rcases mem_cons.mp hx with h | h
  · omega
  obtain ⟨z,hz,rfl⟩ := mem_map.mp h
  rw [hu z hz]
  exact Nat.le_refl _

theorem start_present {u : Word} {a : ℕ} (ha : a ∈ start u) (hp : 0 < a) : u ≠ [] := by
  intro he
  subst u
  simp [start,liftWord] at ha
  omega

theorem start_avoid (p : Shape) {u v : Word} (ha : Avoid p u) (h : Allowed p u v) :
    Avoid p (start u) := by
  intro a b c he hh
  rcases sublist_cons_iff.mp he with hi | ⟨s,hs,hi⟩
  · exact (avoid_lift p u).mpr ha _ _ _ hi hh
  obtain ⟨rfl,rfl⟩ := List.cons.inj hs
  have hb : 0 < b := by
    obtain ⟨x,_,rfl⟩ := mem_map.mp (show b ∈ liftWord u from mem_of_cons_sublist hi)
    exact Nat.succ_pos _
  cases p <;> simp only [hit] at hh <;> try omega
  have hc := start_small (show Flat u from h) c (he.subset (by simp))
  omega

theorem split_three {a b c : ℕ} {w v : Word} (he : [a,b,c] <+ w ++ v) :
    [a,b,c] <+ w ∨ [a,b,c] <+ v ∨ (a ∈ w ∧ [b,c] <+ v) ∨ ([a,b] <+ w ∧ c ∈ v) := by
  obtain ⟨x,y,h,hx,hy⟩ := sublist_append_iff.mp he
  rcases x with _ | ⟨x,_ | ⟨z,_ | ⟨t,r⟩⟩⟩ <;> simp at h
  · subst y; exact Or.inr (Or.inl hy)
  · obtain ⟨rfl,rfl⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨singleton_sublist.mp hx, hy⟩))
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨hx,singleton_sublist.mp hy⟩))
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact Or.inl hx

theorem crossing (p : Shape) {u v : Word} (hv : Cat v) (av : Avoid p v) (h : Allowed p u v)
    {a b c : ℕ} (ha : a ∈ start u) (hb : b ∈ start u ∨ [b,c] <+ v) (hc : c ∈ v) :
    ¬hit p a b c := by
  intro hh
  cases p <;> simp only [hit] at hh <;> simp only [Allowed] at h
  · have := h c hc
    omega
  · have := binary_of_avoid012 hv av c hc
    omega
  · have hf := h.resolve_left (start_present ha (by omega))
    have := hf c hc
    omega
  · have hf := h.resolve_left (by intro he; subst v; simp at hc)
    have has := start_small hf a ha
    rcases hb with hs | hs
    · have := start_small hf b hs
      omega
    · have ho := has_before (fits_mono hv (Nat.zero_le _)) (show 1<b by omega) hs
      exact av 1 b c ho ⟨by omega,by omega⟩
  · have hbv := h.resolve_left (start_present ha (by omega))
    have := hbv c hc
    omega
  · rcases h with hf | hf
    · have := start_small hf a ha
      omega
    · have := hf c hc
      omega

theorem avoid_node (p : Shape) {u v : Word} (hu : Cat u) (hv : Cat v) :
    Avoid p (node u v) ↔ Avoid p u ∧ Avoid p v ∧ Allowed p u v := by
  constructor
  · intro h
    refine ⟨(avoid_lift p u).mp (avoid_sub h ?_), avoid_sub h ?_, allowed_of_avoid p hu hv h⟩
    · exact (sublist_append_left (liftWord u) v).cons 0
    · exact (sublist_append_right (liftWord u) v).cons 0
  · rintro ⟨au,av,allowed⟩ a b c he
    rcases split_three (w := start u) (v := v) he with hh | hh | ⟨ha,hbc⟩ | ⟨hab,hc⟩
    · exact start_avoid p au allowed a b c hh
    · exact av a b c hh
    · exact crossing p hv av allowed ha (Or.inr hbc) (hbc.subset (by simp))
    · exact crossing p hv av allowed (mem_of_cons_sublist hab) (Or.inl (hab.subset (by simp))) hc

end CatalanReturn
