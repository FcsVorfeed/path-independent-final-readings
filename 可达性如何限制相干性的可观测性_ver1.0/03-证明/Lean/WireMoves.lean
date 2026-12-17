import Incoming
/- 编号线的状态翻动一位。图外点也记录出口奇偶，但不能作为可选的灯。
  用分层时刻剩余灯表与点的翻转关系，证明没有平行线时两前态至多共享一后继。 -/
set_option autoImplicit false
namespace Observable
variable {E V X : Type} [DecidableEq E] [DecidableEq V]

def toggle {A : Type} [DecidableEq A] (a : A) (s : A → Bool) : A → Bool :=
  fun i => if i = a then !(s i) else s i

@[simp] theorem toggle_twice {A : Type} [DecidableEq A] (a : A) (s : A → Bool) :
    toggle a (toggle a s) = s := by
  funext i
  by_cases h : i = a <;> simp [toggle,h]

theorem key_unique {A : Type} [DecidableEq A] {a b : A} {s : A → Bool}
    (h : toggle a s = toggle b s) : a = b := by
  by_contra hn
  have ha := congrFun h a
  simp [toggle,hn] at ha

/-- X 为带时刻的有效表。相同线态只可出现一次，因为最近优先时每步势能恰减一。
    pending y 是该步移动着的那一盏以外的灯位，另计移动前图外的奇偶。
    只在合法转移上要求这些关系。 -/
structure Wiring (R : X → X → Prop) (E V : Type) [DecidableEq E] [DecidableEq V] where
  bits : X → E → Bool
  oneState : Function.Injective bits
  lights : X → V → Bool
  pending : X → V → Bool
  source : E → V
  target : E → V
  current : X → V
  realize : ∀ {x y}, R x y → ∃ e, source e = current x ∧
    bits y = toggle e (bits x) ∧
    lights x = toggle (source e) (pending y) ∧
    lights y = toggle (target e) (toggle (source e) (lights x))

variable {R : X → X → Prop}

def Simple (g : Wiring R E V) : Prop :=
  ∀ a b, g.source a = g.source b → g.target a = g.target b → a = b

theorem two_successors_parallel (g : Wiring R E V) {x z y w : X}
    (ne : x ≠ z) (xy : R x y) (zy : R z y) (xw : R x w) (zw : R z w)
    (two : y ≠ w) :
    g.current x = g.current z ∧ ∃ e f, e ≠ f ∧
      g.source e = g.source f ∧ g.target e = g.target f := by
  obtain ⟨a,sa,ba,la,ta⟩ := g.realize xy
  obtain ⟨b,sb,bb,lb,tb⟩ := g.realize zy
  obtain ⟨c,_,bc,_,_⟩ := g.realize xw
  obtain ⟨d,sd,bd,_,_⟩ := g.realize zw
  have diff : a ≠ b := by
    intro eq
    subst b
    apply ne
    apply g.oneState
    have q := congrArg (toggle a) (ba.symm.trans bb)
    simpa using q
  have ac : a ≠ c := by
    intro eq
    subst c
    exact two (g.oneState (ba.trans bc.symm))
  have ad : a = d := by
    by_contra h
    have one := congrFun (ba.symm.trans bb) a
    have other := congrFun (bc.symm.trans bd) a
    simp [toggle, ac, h] at other
    simp [toggle, diff, other] at one
  have who : g.current x = g.current z := sa.symm.trans ((congrArg g.source ad).trans sd)
  rw [la, toggle_twice] at ta
  rw [lb, toggle_twice] at tb
  exact ⟨who, a, b, diff, sa.trans (who.trans sb.symm), key_unique (ta.symm.trans tb)⟩

theorem different_source (g : Wiring R E V) {x z y w : X}
    (ne : g.current x ≠ g.current z) (xy : R x y) (zy : R z y)
    (xw : R x w) (zw : R z w) : y = w := by
  by_contra two
  exact ne (two_successors_parallel g (fun eq => ne (congrArg g.current eq)) xy zy xw zw two).1

theorem simple_overlap (g : Wiring R E V) (simple : Simple g) :
    SparseOverlap R := by
  intro x z y w ne xy zy xw zw
  by_contra two
  obtain ⟨_,a,b,diff,s,t⟩ := two_successors_parallel g ne xy zy xw zw two
  exact diff (simple a b s t)

theorem wire_memory_lower [Fintype X] [DecidableRel R] [DecidableEq X]
    {M : X → Type} [∀ x, NormedAddCommGroup (M x)]
    [∀ x, InnerProductSpace ℂ (M x)] [∀ x, FiniteDimensional ℂ (M x)]
    (g : Wiring R E V) (simple : Simple g) (F : Forward R M)
    {p : X → X → ℝ} (law : FixedChances F p)
    (root : X) (initial : 1 ≤ Module.finrank ℂ (M root)) {m : ℕ}
    (capacity : ∀ x, Module.finrank ℂ (M x) ≤ m) (n : ℕ) (y : X) :
    paths R root n y ≤ m :=
  memory_lower F (simple_overlap g simple) law root initial capacity n y

end Observable