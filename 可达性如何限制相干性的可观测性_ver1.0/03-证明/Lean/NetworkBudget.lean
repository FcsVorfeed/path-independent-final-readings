import Nearest
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Observable.Net
variable {E V : Type} [DecidableEq E] [Fintype E] (g : Net E V)

omit [Fintype E] in
/-- 同一个前态的两种不同下行选择，不会给出同一个后态。 -/
theorem flip_injective (s : E → Bool) {a b : E} (eq : toggle a s = toggle b s) : a = b :=
  key_unique eq

theorem arrived {s : E → Bool} {a : E} (fa : g.first s (g.src a))
    (pos : 0 < g.height (g.dst a)) :
    g.lit (toggle a s) (g.dst a) := by
  have k := g.down a
  apply (g.hit_switch (Or.inr rfl) pos).mpr
  exact g.below_off fa (by omega)

theorem different_targets {s z : E → Bool} {a b : E}
    (fa : g.first s (g.src a)) (fb : g.first z (g.src b))
    (src : g.src a = g.src b) (pos : 0 < g.height (g.dst a))
    (eq : toggle a s = toggle b z) : g.dst a = g.dst b := by
  by_contra dest
  have k := g.down a
  have lower : g.height (g.dst a) < g.height (g.src b) := by rw [← src]; omega
  have miss : ¬g.hit b (g.dst a) := by
    rintro (e|e)
    · exact (ne_of_lt lower) (congrArg _ e.symm)
    · exact dest e.symm
  have on_ := g.arrived fa pos
  rw [eq,g.miss_same miss] at on_
  exact g.below_off fb lower on_

theorem two_common (simple : g.distinct) : SparseOverlap g.move := by
  rintro s z y w ne ⟨a,fa,rfl⟩ ⟨b,fb,ab⟩ ⟨c,_,rfl⟩ ⟨d,fd,cd⟩
  by_contra two
  have ac : a ≠ c := fun e => two (congrArg (fun i => toggle i s) e)
  have diff : a ≠ b := by
    intro e
    subst b
    have q := congrArg (toggle a) ab
    exact ne (by simpa using q)
  have ad : a = d := by
    by_contra h
    have one := congrFun ab a
    have other := congrFun cd a
    simp [toggle, ac, h] at other
    simp [toggle, diff, other] at one
  subst d
  have same := g.first_unique fd fb
  apply diff
  apply simple a b same
  by_cases ha : 0 < g.height (g.dst a)
  · exact g.different_targets fa fb same ha ab
  · have da := g.down a
    have db := g.down b
    rw [← same] at db
    have ea := (g.bottom_iff (g.dst a)).mp (by omega)
    have eb := (g.bottom_iff (g.dst b)).mp (by omega)
    exact ea.trans eb.symm

/-- 只保留由初始线表通过完整最近优先关系实际可达的结点。 -/
abbrev Live (r : E → Bool) := {s // Relation.ReflTransGen g.move r s}

def initial (r : E → Bool) : g.Live r := ⟨r,Relation.ReflTransGen.refl⟩

def arrow (r : E → Bool) (s t : g.Live r) := g.move s.1 t.1

theorem complete (r : E → Bool) (s : g.Live r) (e : E)
    (ready : g.first s.1 (g.src e)) :
    ∃! y : g.Live r, g.arrow r s y ∧ y.1 = toggle e s.1 := by
  have step : g.move s.1 (toggle e s.1) := ⟨e,ready,rfl⟩
  exact ⟨⟨_,s.2.tail step⟩,⟨step,rfl⟩,fun y h => Subtype.ext h.2⟩

theorem sparse_live (simple : g.distinct) (r : E → Bool) :
    SparseOverlap (g.arrow r) := by
  intro s z y w ne sy zy sw zw
  apply Subtype.ext
  exact g.two_common simple (fun e => ne (Subtype.ext e)) sy zy sw zw

variable [Fintype V]

theorem sink_off (r : E → Bool) (s : g.Live r) :
    (¬∃ y, g.arrow r s y) ↔ ∀ w, ¬g.lit s.1 w := by
  rw [← g.halt]
  constructor
  · rintro stop ⟨w,h⟩
    exact stop ⟨⟨w,s.2.tail h⟩,h⟩
  · rintro stop ⟨w,h⟩
    exact stop ⟨w.1,h⟩

variable [DecidableEq V]

def clock (r : E → Bool) (s : g.Live r) := g.potential r - g.potential s.1

theorem all_graded (r : E → Bool) :
    Graded (g.arrow r) (g.clock r) (g.initial r) (g.potential r) := by
  have bound (t : E → Bool) (h : Relation.ReflTransGen g.move r t) :
      g.potential t ≤ g.potential r := by
    induction h with
    | refl => exact le_rfl
    | tail _ step ih =>
      have q := g.falls step
      omega
  refine ⟨by simp [clock,initial], fun x => Nat.sub_le _ _, ?_⟩
  intro x y step
  have eq : g.potential x.1 = g.potential y.1 + 1 := g.falls step
  have upper := bound x.1 x.2
  unfold clock
  omega

omit [DecidableEq V] in
theorem final_clock (r : E → Bool) (y : g.Live r) (off_ : ∀ v, ¬ g.lit y.val v) :
    g.clock r y = g.potential r := by
  have z : g.potential y.1 = 0 :=
    Finset.sum_eq_zero fun v _ => if_neg (off_ v)
  simp [clock,z]

/-- 直接从下降线、入口与初值开始。边没有省略。结论的右边只对可达全灭表量化，
    计数长度直接采用初始势能。 -/
theorem nearest_exact (simple : g.distinct) (r : E → Bool)
    {p : g.Live r → g.Live r → ℝ}
    (positive : Stochastic (g.arrow r) p) (m : ℕ) :
    Budget (g.arrow r) (g.initial r) p m ↔
      ∀ y : g.Live r, (∀ v, ¬g.lit y.val v) →
        paths (g.arrow r) (g.initial r) (g.potential r) y ≤ m := by
  rw [exact_memory (g.all_graded r) (g.sparse_live simple r) positive m]
  apply forall_congr'
  intro y
  rw [g.sink_off]
  constructor
  · intro h off_
    have a := h off_
    rw [count, g.final_clock r y off_] at a
    exact a
  · intro h off_
    rw [count, g.final_clock r y off_]
    exact h off_

end Observable.Net