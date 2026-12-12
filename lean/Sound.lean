import Fiber
namespace BKKP73
local instance xorComm : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem dotL (x y z : W) : dot (x ^^^ y) z = (dot x z ^^ dot y z) := by
  simp only [dot,BitVec.getLsbD_xor,Bool.and_xor_distrib_right]
  ac_rfl

theorem dotR (x y z : W) : dot x (y ^^^ z) = (dot x y ^^ dot x z) := by
  simp only [dot,BitVec.getLsbD_xor,Bool.and_xor_distrib_left]
  ac_rfl

@[simp] theorem dotZero (x : W) : dot (0#5) x = false := by
  simp [dot]
@[simp] theorem zeroDot (x : W) : dot x (0#5) = false := by
  simp [dot]

theorem pickAdd (b c : Bool) (x : W) :
    pick (b ^^ c) x = (pick b x ^^^ pick c x) := by
  cases b <;> cases c <;> simp [pick]
theorem dotPick (b : Bool) (x y : W) : dot (pick b x) y = dot x (pick b y) := by
  cases b <;> simp [pick,dot]

def plug (s : Slope) (a x : L) : L :=
  ⟨x.p,x.w ^^^ pick s.b a.w,x.t ^^ (s.b && a.t) ^^ dot s.a a.w⟩

theorem plug_act (r : Op) (a : L) (s t : Slope) (x y : L) :
    plug (step (r x.p y.p).u (r x.p y.p).v s t) a (act r x y) =
    act r (plug s a x) (plug t a y) := by
  simp only [plug,act,step,pickAdd,dotL,dotPick,dotR,Bool.and_xor_distrib_right]
  ac_rfl

def evaluate (a b c d e : L) (s : Sym) : L :=
  plug s.e e (plug s.d d (plug s.c c (plug s.b b (plug s.a a s.origin))))

theorem eval_act (a b c d e : L) (r : Op) (x y : Sym) :
    evaluate a b c d e (lift r x y) = act r (evaluate a b c d e x) (evaluate a b c d e y) := by
  unfold evaluate
  dsimp only [lift]
  have ha := plug_act r a x.a y.a x.origin y.origin
  have hb := plug_act r b x.b y.b (plug x.a a x.origin) (plug y.a a y.origin)
  have hc := plug_act r c x.c y.c (plug x.b b (plug x.a a x.origin)) (plug y.b b (plug y.a a y.origin))
  have hd := plug_act r d x.d y.d (plug x.c c (plug x.b b (plug x.a a x.origin))) (plug y.c c (plug y.b b (plug y.a a y.origin)))
  have he := plug_act r e x.e y.e (plug x.d d (plug x.c c (plug x.b b (plug x.a a x.origin)))) (plug y.d d (plug y.c c (plug y.b b (plug y.a a y.origin))))
  simp only [show ∀ (s : Slope) (u v : L), (plug s u v).p = v.p from fun _ _ _ => rfl] at hb
  simp only [show ∀ (s : Slope) (u v : L), (plug s u v).p = v.p from fun _ _ _ => rfl] at hc
  simp only [show ∀ (s : Slope) (u v : L), (plug s u v).p = v.p from fun _ _ _ => rfl] at hd
  simp only [show ∀ (s : Slope) (u v : L), (plug s u v).p = v.p from fun _ _ _ => rfl] at he
  rw [ha,hb,hc,hd,he]

theorem unbox (a b c d e : L) :
    evaluate a b c d e (first a.p) = a ∧ evaluate a b c d e (second b.p) = b ∧
    evaluate a b c d e (third c.p) = c ∧ evaluate a b c d e (fourth d.p) = d ∧
    evaluate a b c d e (fifth e.p) = e := by
  simp [evaluate,plug,pick,z0,z1,first,second,third,fourth,fifth,dot]

theorem preserved (a b c d e : L) :
    lhs (act law) (act left) (act right) a b c d e = rhs (act law) (act left) (act right) a b c d e := by
  have h := congrArg (evaluate a b c d e) (symbolic a.p b.p c.p d.p e.p)
  obtain ⟨ha,hb,hc,hd,he⟩ := unbox a b c d e
  simp only [lhs,rhs,mid,iso,eval_act,ha,hb,hc,hd,he] at h
  exact h

#print axioms preserved
end BKKP73
