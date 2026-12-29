import CatalanAvoid
import Mathlib.Data.List.Chain

/-! Unique alternating-block decomposition after removing equal neighbors. -/
namespace CatalanReturn
open List

def Red (w : Word) : Prop := w.IsChain (· ≠ ·)

theorem red_zero : Red [0] := isChain_singleton _
theorem red_nil : Red [] := isChain_nil

theorem red_cons (a b : ℕ) (w : Word) : Red (a::b::w) ↔ a≠b ∧ Red (b::w) := by
  unfold Red
  rw [isChain_cons_iff]
  simp

theorem red_lift (a : ℕ) (u : Word) {v : Word} (hv : Cat v) :
    Red ((a+1) :: (liftWord u ++ v)) ↔ Red (a::u) ∧ Red v := by
  induction u generalizing a with
  | nil =>
    by_cases he : v=[]
    · subst v; simp [liftWord, Red]
    obtain ⟨t,rfl⟩ := first_zero hv he
    change Red ((a+1)::0::t) ↔ _
    rw [red_cons]
    simp [Red]
  | cons x t ih =>
    change Red ((a+1)::(x+1)::(liftWord t ++ v)) ↔ _
    rw [red_cons, red_cons a, ih]
    simp [and_assoc]

theorem red_node {u v : Word} (hv : Cat v) (hne : u ≠ []) :
    Red (node u v) ↔ Red u ∧ Red v := by
  cases u with
  | nil => contradiction
  | cons a t =>
    change Red (0::(a+1)::(liftWord t ++ v)) ↔ _
    rw [red_cons, red_lift _ _ hv]
    simp

theorem red_first {w : Word} (hw : Cat w) (hr : Red w) (hn : w ≠ []) (hz : w ≠ [0]) :
    ∃ u v, w = node u v ∧ Cat u ∧ Cat v ∧ Red u ∧ Red v ∧ u ≠ [] := by
  obtain ⟨u,v,rfl,hu,hv⟩ := first_return hw hn
  have he : u ≠ [] := by
    intro he
    subst u
    by_cases h : v=[]
    · subst v; exact hz rfl
    obtain ⟨t,rfl⟩ := first_zero hv h
    exact ((red_cons 0 0 t).mp hr).1 rfl
  obtain ⟨ru,rv⟩ := (red_node hv he).mp hr
  exact ⟨u,v,rfl,hu,hv,ru,rv,he⟩

theorem red_flat {w : Word} (hr : Red w) (hf : Flat w) : w=[] ∨ w=[0] := by
  rcases w with _ | ⟨a, _ | ⟨b,t⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (by rw [hf a (by simp)])
  · exact False.elim (((red_cons a b t).mp hr).1
      ((hf a (by simp)).trans (hf b (by simp)).symm))

def bit : Bool → Word
  | false => []
  | true => [0]

def pairs : ℕ → Word → Word
  | 0,w => w
  | k+1,w => 0::1::pairs k w

theorem cat_single : Cat [0] := ⟨Nat.le_refl _, trivial⟩

theorem bit_cat (r : Bool) : Cat (bit r) := by
  cases r
  · exact cat_nil
  · exact cat_single

theorem bit_flat (r : Bool) : Flat (bit r) := by cases r <;> simp [Flat,bit]

theorem bit_red (r : Bool) : Red (bit r) := by
  cases r
  · exact red_nil
  · exact red_zero

theorem pairs_cat (q : ℕ) {w : Word} (hw : Cat w) : Cat (pairs q w) := by
  induction q with
  | zero => exact hw
  | succ q ih => exact make_cat cat_single ih

theorem pairs_red (q : ℕ) {w : Word} (hw : Cat w) (hr : Red w) : Red (pairs q w) := by
  induction q with
  | zero => exact hr
  | succ q ih =>
    exact (red_node (u := [0]) (pairs_cat q hw) (by simp)).mpr ⟨red_zero,ih⟩

theorem pairs_length (q : ℕ) (w : Word) : (pairs q w).length = 2*q+w.length := by
  induction q with
  | zero => simp [pairs]
  | succ q ih => simp only [pairs,length_cons,ih]; omega

theorem alt_binary (q : ℕ) (r : Bool) : Binary (pairs q (bit r)) := by
  induction q with
  | zero => cases r <;> simp [Binary,pairs,bit]
  | succ q ih => simpa [Binary,pairs] using ih

theorem alt_avoid (q : ℕ) (r : Bool) : Avoid .p102 (pairs q (bit r)) := by
  intro a b c h hh
  have := alt_binary q r c (h.subset (by simp))
  change b<a ∧ a<c at hh
  omega

theorem alt_spec {w : Word} (hc : Cat w) (hr : Red w) (hb : Binary w) :
    ∃ q r, w = pairs q (bit r) := by
  by_cases he : w=[]
  · exact ⟨0,false,he⟩
  by_cases hz : w=[0]
  · exact ⟨0,true,hz⟩
  obtain ⟨u,v,rfl,hu,hv,ru,rv,hn⟩ := red_first hc hr he hz
  have hf : Flat u := by
    intro x hx
    have hs : x+1 ∈ node u v := by
      exact mem_cons_of_mem _ (mem_append_left _ (mem_map_of_mem hx))
    have := hb _ hs
    omega
  have heq := (red_flat ru hf).resolve_left hn
  have hbv : Binary v := fun x hx => hb x (mem_cons_of_mem _ (mem_append_right _ hx))
  have hvlt : v.length < (node u v).length := by rw [node_length]; omega
  obtain ⟨q,r,h⟩ := alt_spec hv rv hbv
  subst u
  exact ⟨q+1,r,by rw [h]; rfl⟩
termination_by w.length

def pattern : Bool → Shape
  | false => .p102
  | true => .p201

def Good (b : Bool) (w : Word) : Prop :=
  Cat w ∧ Red w ∧ Avoid (pattern b) w ∧ w ≠ []

def layer (b : Bool) (q : ℕ) (r : Bool) (u : Word) : Word :=
  if b then pairs q (node u (bit r)) else node u (pairs q (bit r))

theorem layer_length (b : Bool) (q : ℕ) (r : Bool) (u : Word) :
    (layer b q r u).length = u.length + 1 + 2*q + r.toNat := by
  cases b <;> cases r <;>
    simp only [layer, ite_true, Bool.false_eq_true, ite_false, node_length, pairs_length,
      bit, length_nil, length_cons, Bool.toNat_true, Bool.toNat_false] <;> omega

theorem good_zero (b : Bool) : Good b [0] :=
  ⟨cat_single, red_zero, flat_avoid _ (by simp [Flat]), by simp⟩

theorem pairs_avoid201 (q : ℕ) {w : Word} (hc : Cat w) (ha : Avoid .p201 w) :
    Avoid .p201 (pairs q w) := by
  induction q with
  | zero => exact ha
  | succ q ih =>
    exact (avoid_node .p201 cat_single (pairs_cat q hc)).mpr
      ⟨flat_avoid _ (by simp [Flat]),ih,Or.inl (by simp [Flat])⟩

theorem good_layer {b : Bool} {u : Word} (hu : Good b u) (q : ℕ) (r : Bool) :
    Good b (layer b q r u) := by
  have hn : layer b q r u ≠ [] := by
    intro h
    have hh := layer_length b q r u
    rw [h, length_nil] at hh
    omega
  obtain ⟨hc,hr,ha,he⟩ := hu
  cases b with
  | false =>
    have hv := pairs_cat q (bit_cat r)
    exact ⟨make_cat hc hv,(red_node hv he).mpr ⟨hr,pairs_red q (bit_cat r) (bit_red r)⟩,
      (avoid_node .p102 hc hv).mpr ⟨ha, alt_avoid q r, Or.inr (alt_binary q r)⟩,hn⟩
  | true =>
    have hv := make_cat hc (bit_cat r)
    exact ⟨pairs_cat q hv,pairs_red q hv ((red_node (bit_cat r) he).mpr ⟨hr,bit_red r⟩),
      pairs_avoid201 q hv ((avoid_node .p201 hc (bit_cat r)).mpr
        ⟨ha,flat_avoid _ (bit_flat r), Or.inr (bit_flat r)⟩),hn⟩

theorem open201 {w : Word} (hw : Good true w) (hz : w ≠ [0]) :
    ∃ u q r, Good true u ∧ w = layer true q r u := by
  obtain ⟨hc,hr,ha,he⟩ := hw
  obtain ⟨u,v,rfl,hu,hv,ru,rv,hn⟩ := red_first hc hr he hz
  obtain ⟨au,av,h⟩ := (avoid_node .p201 hu hv).mp ha
  by_cases hf : Flat v
  · have g : Good true u := ⟨hu,ru,au,hn⟩
    rcases red_flat rv hf with e|e
    · exact ⟨u,0,false,g,by rw [e]; rfl⟩
    · exact ⟨u,0,true,g,by rw [e]; rfl⟩
  have huf : Flat u := (show Flat u ∨ Flat v from h).resolve_right hf
  have heu := (red_flat ru huf).resolve_left hn
  have hne : v ≠ [] := by intro h; subst v; exact hf (by simp [Flat])
  have hzv : v ≠ [0] := by intro h; subst v; exact hf (by simp [Flat])
  have hvlt : v.length < (node u v).length := by rw [node_length]; omega
  obtain ⟨t,q,r,g,ht⟩ := open201 ⟨hv,rv,av,hne⟩ hzv
  subst u
  exact ⟨t,q+1,r,g,by rw [ht]; rfl⟩
termination_by w.length

theorem open_layer {b : Bool} {w : Word} (hw : Good b w) (hz : w ≠ [0]) :
    ∃ u q r, Good b u ∧ w = layer b q r u := by
  cases b with
  | true => exact open201 hw hz
  | false =>
    obtain ⟨hc,hr,ha,he⟩ := hw
    obtain ⟨u,v,rfl,hu,hv,ru,rv,hn⟩ := red_first hc hr he hz
    obtain ⟨au,_,h⟩ := (avoid_node .p102 hu hv).mp ha
    obtain ⟨q,r,hv'⟩ := alt_spec hv rv ((show u=[] ∨ Binary v from h).resolve_left hn)
    exact ⟨u,q,r,⟨hu,ru,au,hn⟩,by rw [hv']; rfl⟩

end CatalanReturn
