import Matching
import Timed

/- 把任意最近灯策略与已有五层接线定理直接对接。没有把 NP 完全性本身
   作为形式化结论；这里检查的是相同实例上的存在性等价和精确步数。 -/
set_option autoImplicit false
namespace TimedMatching
open EdgeLift Lengths Matching Timed

private theorem weightAppend {V : Type} (h : V → Nat) (d : V → Bool) (xs ys : List V) :
    Endpoint.weight h (xs ++ ys) d = Endpoint.weight h xs d + Endpoint.weight h ys d := by
  induction xs with
  | nil => simp [Endpoint.weight]
  | cons x xs ih =>
    simp only [List.cons_append, Endpoint.weight, ih]
    omega

private theorem weightMap {V A : Type} (h : V → Nat) (d : V → Bool) (xs : List A)
    (f : A → V) (k : Nat) (eq : ∀ a, (if d (f a) then h (f a) else 0) = k) :
    Endpoint.weight h (xs.map f) d = xs.length * k := by
  induction xs with
  | nil => simp [Endpoint.weight]
  | cons x xs ih =>
    simp only [List.map_cons,Endpoint.weight,eq x,ih,List.length_cons,Nat.succ_mul]
    omega

variable {X Y Z T : Type}
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
  (I : Instance X Y Z T)

theorem initial_cost :
    potential (graph I) (connected I) inputs initial = 10 * I.zs.items.length := by
  let h := fun v : Node X Y Z T => level v + 1
  have height : (machine (graph I) (connected I)).height = h := by
    funext v
    exact congrArg (fun n : Nat => n+1) (exact_level I v)
  unfold potential Endpoint.energy
  rw [height]
  change Endpoint.weight h (nodes I) (Lights I initial) = _
  rw [initial_lights I]
  simp only [nodes,weightAppend]
  rw [weightMap h inputs I.xs.items Node.sx 5 (by intro; rfl),
      weightMap h inputs I.ys.items Node.sy 5 (by intro; rfl),
      weightMap h inputs I.ts.items Node.triple 0 (by intro; rfl),
      weightMap h inputs I.zs.items Node.collect 0 (by intro; rfl),
      weightMap h inputs I.zs.items (fun z => Node.relay z false) 0 (by intro; rfl),
      weightMap h inputs I.zs.items (fun z => Node.relay z true) 0 (by intro; rfl)]
  simp only [Endpoint.weight,inputs,Bool.false_eq_true,if_false,I.sameX,I.sameY]
  omega

theorem perfect_iff_ten :
    (∃ p, Perfect I p) ↔
      (∃ t, Run I (10 * I.zs.items.length) initial t ∧ Stop I t ∧ pin t) := by
  rw [← partial_terminal_iff I, ← initial_cost I]
  exact full_length_iff

theorem perfect_iff_priority_ten
    (pick : Wires (Wire Z T) → Node X Y Z T)
    (pr : Priority (graph I) (connected I) inputs pick) :
    (∃ p, Perfect I p) ↔
      (∃ t, Guided (graph I) (connected I) inputs pick (10 * I.zs.items.length) initial t ∧
         Stop I t ∧ pin t) := by
  rw [← partial_terminal_iff I, ← initial_cost I]
  exact guided_hit_iff pr

/-- 给定完美匹配，可以固定同一个合格终局，再任选 j 从 0 到 q。
    每个 8q + 2j 都有合法运行到达它，出口保持正号。 -/
theorem same_terminal_lengths {p : T → Bool} (h : Perfect I p) :
    ∃ f, Stop I f ∧ pin f ∧ f.output = false ∧
      ∀ j : Nat, j ≤ I.zs.items.length →
        Run I (8 * I.zs.items.length + 2 * j) initial f := by
  obtain ⟨f,run,stop,good,out⟩ := Matching.sufficient I h
  refine ⟨f,stop,good,out,?_⟩
  obtain ⟨lo,le,interval⟩ := Lengths.terminal_interval run stop
  have par := ((interval _).mp run).2.2
  intro j hj
  apply (interval _).mpr
  rw [initial_cost I]
  omega

#print axioms same_terminal_lengths
#print axioms initial_cost
#print axioms perfect_iff_ten
#print axioms perfect_iff_priority_ten
end TimedMatching
