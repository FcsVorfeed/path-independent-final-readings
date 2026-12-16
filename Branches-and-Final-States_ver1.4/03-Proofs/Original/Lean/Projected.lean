import Paths

/- 只追踪指定边中的一部分。沿用原网络的实际可翻边、距离、运行和停机定义。
   以下是投影递推的语义证明，以及给定割证书后省略其余指定位的充要性。
   未将图算法的运行时间或构造生成森林的程序形式化。 -/
set_option autoImplicit false
namespace Projected
open EdgeLift Paths
variable {V E I : Type} [DecidableEq E]

def readBits (watch : I → E) (s : Wires E) : I → Bool :=
  fun i => s.bit (watch i)

def applyBits (watch : I → E) (a : I → Bool) (p : Wires E) : I → Bool :=
  fun i => a i ^^ p.bit (watch i)

def advance (watch : I → E) (e : E) (a : I → Bool) : I → Bool :=
  fun i => if watch i = e then !(a i) else a i

/- 对一盏灯执行一次从高到低的传播。出口线单独预检，不占记录位。 -/
inductive Propagate (g : Graph V E) (hc : Connected g) (watch : I → E) :
    V → (I → Bool) → (I → Bool) → Prop where
  | finish (a) : Propagate g hc watch g.port a a
  | step {v w : V} {e : E} {a z : I → Bool} (joined : Joins g e v w)
      (lower : distance g hc w < distance g hc v)
      (tail : Propagate g hc watch w (advance watch e a) z) :
      Propagate g hc watch v a z

variable {g : Graph V E} {hc : Connected g} {watch : I → E}
  {v : V} {a z : I → Bool} {p : Wires E}

private theorem applies (e : E) :
    applyBits watch a (edgeFlip e p) = applyBits watch (advance watch e a) p := by
  funext i
  by_cases h : watch i = e <;> simp [applyBits, edgeFlip, Endpoint.flip, advance, h]

theorem propagate_iff :
    Propagate g hc watch v a z ↔
    ∃ p, Route g hc v p ∧ applyBits watch a p = z := by
  constructor
  · intro h
    induction h with
    | finish m => exact ⟨_, .finish, by funext i; simp [applyBits, outputFlip, zero]⟩
    | @step v w e a z j d _ ih =>
      obtain ⟨p, r, eq⟩ := ih
      exact ⟨_, .step j d r, by rw [applies, eq]⟩
  · rintro ⟨p, r, rfl⟩
    induction r generalizing a with
    | finish =>
      have eq : applyBits watch a (outputFlip zero) = a := by
        funext i; simp [applyBits, outputFlip, zero]
      rw [eq]
      exact .finish _
    | @step v w e p j d _ ih =>
      rw [applies]
      exact .step j d ih

def admissible (g : Graph V E) (hc : Connected g) (lit : V → Bool)
    (v : V) (p : Wires E) : Prop := if lit v then Route g hc v p else p = zero

def transition (g : Graph V E) (hc : Connected g) (watch : I → E)
    (lit : V → Bool) (v : V) (a z : I → Bool) : Prop :=
  if lit v then Propagate g hc watch v a z else a = z

variable {lit : V → Bool}

theorem transition_iff :
    transition g hc watch lit v a z ↔
    ∃ p, admissible g hc lit v p ∧ applyBits watch a p = z := by
  cases h : lit v with
  | true => simp [transition, admissible, h, propagate_iff]
  | false =>
    have eq : applyBits watch a zero = a := by funext i; simp [applyBits, zero]
    simp [transition, admissible, h, eq]

/- 按顶点顺序处理初灯，一轮的输出记录是下一轮的输入记录。 -/
def Process (g : Graph V E) (hc : Connected g) (watch : I → E) (lit : V → Bool) :
    List V → (I → Bool) → (I → Bool) → Prop
  | [], a, z => a = z
  | v :: vs, a, z => ∃ b, transition g hc watch lit v a b ∧ Process g hc watch lit vs b z

omit [DecidableEq E] in
private theorem agreeTotal {f q : V → Wires E} (vs : List V)
    (agree : ∀ v ∈ vs, f v = q v) : total f vs = total q vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [total, total, agree v (by simp), ih (fun w hw => agree w (by simp [hw]))]

omit [DecidableEq E] in
private theorem appliesAdd (q : Wires E) :
    applyBits watch a (add p q) = applyBits watch (applyBits watch a p) q := by
  funext i
  simp [applyBits, add]

variable [DecidableEq V]

theorem process_iff {vs : List V} (unique : vs.Nodup) :
    Process g hc watch lit vs a z ↔
    ∃ f : V → Wires E, (∀ v ∈ vs, admissible g hc lit v (f v)) ∧
      applyBits watch a (total f vs) = z := by
  induction vs generalizing a with
  | nil =>
    have eq : applyBits watch a zero = a := by funext i; simp [applyBits, zero]
    constructor
    · intro h
      exact ⟨fun _ => zero, by simp, by rw [total, eq]; exact h⟩
    · rintro ⟨f, _, h⟩
      rw [total, eq] at h
      exact h
  | cons v vs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    constructor
    · rintro ⟨b, step, more⟩
      obtain ⟨p, first, eq⟩ := transition_iff.mp step
      obtain ⟨f, fam, result⟩ := (ih rest).mp more
      let q := fun w => if w = v then p else f w
      have atv : q v = p := by simp [q]
      have tail : ∀ w ∈ vs, q w = f w := by
        intro w hw
        have neq : w ≠ v := fun e => fresh (e ▸ hw)
        simp [q, neq]
      refine ⟨q, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with e | h
        · subst w; rwa [atv]
        · rw [tail w h]; exact fam w h
      · rw [total, atv, agreeTotal vs tail, appliesAdd, eq, result]
    · rintro ⟨f, fam, result⟩
      rw [total, appliesAdd] at result
      exact ⟨_, transition_iff.mpr ⟨f v, fam v (by simp), rfl⟩,
        (ih rest).mpr ⟨f, fun w hw => fam w (by simp [hw]), result⟩⟩

variable {input : V → Bool} {s t : Wires E}

/-- 预测的记录能出现，当且仅当原规则有一个停机终局给出该记录。 -/
theorem projected_terminal_iff :
    Process g hc watch (view g input s).bad g.vertices (readBits watch s) z ↔
      ∃ t, Terminal g hc input s t ∧ readBits watch t = z := by
  rw [process_iff g.vertices_once]
  constructor
  · rintro ⟨f, localMoves, result⟩
    have family : Family g hc (view g input s).bad f :=
      fun v => localMoves v (g.vertices_all v)
    have path := schedule family
    exact ⟨add s (total f g.vertices), ⟨⟨_, path.1⟩, path.2⟩, result⟩
  · rintro ⟨t, full, rfl⟩
    obtain ⟨f, family, diff⟩ := terminal_iff_paths.mp full
    refine ⟨f, fun v _ => family v, ?_⟩
    rw [diff]
    funext i
    simp [applyBits, readBits, add]


/- 一份割证书给每个点标 0 或 1，出口标 0。在所有真实下行边上，
   当且仅当两端异色才计入割的奇偶性。同层边不移动，可以全部忽略。 -/
def Cut (g : Graph V E) (hc : Connected g) (pick : E → Bool) (side : V → Bool) : Prop :=
  side g.port = false ∧ ∀ {e v w}, Joins g e v w → distance g hc w < distance g hc v →
    pick e = (side v ^^ side w)

variable {pick : E → Bool} {side : V → Bool}

omit [DecidableEq V] in
private theorem cutPath {v : V} {b : Bool} (cut : Cut g hc pick side)
    (possible : Possible g hc pick false v b) : b = side v := by
  rcases possible_iff.mp possible with ⟨rfl, rfl⟩ | ⟨w, e, j, lower, tail⟩
  · exact cut.1.symm
  · have ih := cutPath cut tail
    rw [cut.2 j lower] at ih
    cases h : side v <;> cases k : side w <;> cases b <;> simp_all
termination_by distance g hc v

theorem cut_fixed (cut : Cut g hc pick side) :
    ∀ t u, Terminal g hc input s t → Terminal g hc input s u →
      score g pick false t = score g pick false u := by
  apply fixed_product_iff.mpr
  rintro v _ ⟨ha, hb⟩
  have c := (cutPath cut ha).trans (cutPath cut hb).symm
  cases c

omit [DecidableEq E] [DecidableEq V] in
private theorem parityAgree {x y : E → Bool} (es : List E) (eq : ∀ e ∈ es, x e = y e) :
    Endpoint.parity es x = Endpoint.parity es y := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [Endpoint.parity, Endpoint.parity, eq e (by simp), ih (fun i hi => eq i (by simp [hi]))]

omit [DecidableEq E] [DecidableEq V] in
private theorem scoreAgree {u : Wires E} (eq : ∀ e, pick e = true → t.bit e = u.bit e) :
    score g pick false t = score g pick false u := by
  have agreed : Endpoint.parity (g.edges.filter pick) t.bit =
      Endpoint.parity (g.edges.filter pick) u.bit :=
    parityAgree _ (fun e he => eq e (List.mem_filter.mp he).2)
  simp [score, agreed]

omit [DecidableEq V] in
private theorem forceLast {u : Wires E} {e : E} (selected : pick e = true)
    (same : score g pick false t = score g pick false u)
    (others : ∀ j, pick j = true → j ≠ e → t.bit j = u.bit j) : t.bit e = u.bit e := by
  apply Classical.byContradiction
  intro different
  let es := g.edges.filter pick
  have alt : Endpoint.parity es t.bit = Endpoint.parity es (Endpoint.flip e u.bit) := by
    apply parityAgree
    intro j hj
    by_cases h : j = e
    · subst j
      cases ht : t.bit e <;> cases hu : u.bit e <;> simp_all [Endpoint.flip]
    · have eq := others j (List.mem_filter.mp hj).2 h
      simp [Endpoint.flip, h, eq]
  have changed := (Endpoint.change es (fun _ => 1) u.bit e (g.edges_once.filter pick)
    (List.mem_filter.mpr ⟨g.edges_all e, selected⟩)).1
  have agree : Endpoint.parity es t.bit = Endpoint.parity es u.bit := by
    simpa [es, score] using same
  rw [agree, changed] at alt
  cases h : Endpoint.parity es u.bit <;> simp [h] at alt

/- 给每根省略的指定线 e 一个割 cert e。
   割上除了 e 以外只允许有观测线。可用留白森林补成树后的基本割来构造。 -/
def Covers (g : Graph V E) (hc : Connected g) (watch : I → E)
    (pin : E → Prop) (cert : E → E → Bool) : Prop :=
  (∀ i, pin (watch i)) ∧
  ∀ e, pin e → (¬ ∃ i, watch i = e) →
    (∃ side, Cut g hc (cert e) side) ∧ cert e e = true ∧
    ∀ j, cert e j = true → j ≠ e → ∃ i, watch i = j

def Consistent (g : Graph V E) (watch : I → E) (pin : E → Prop) (cert : E → E → Bool)
    (ref goal : Wires E) : Prop :=
  ∀ e, pin e → (¬ ∃ i, watch i = e) →
    score g (cert e) false goal = score g (cert e) false ref

/-- 观测位的命中与割预检合用，恰好等价于全部指定内线的停机可达性。
    ref 是任意一次真正的停机结果，可由 can_finish 取得。 -/
theorem reduced_iff {pin : E → Prop} {cert : E → E → Bool} {ref goal : Wires E}
    (cover : Covers g hc watch pin cert) (base : Terminal g hc input s ref) :
    (∃ u, Terminal g hc input s u ∧ ∀ e, pin e → u.bit e = goal.bit e) ↔
    (Consistent g watch pin cert ref goal ∧
      Process g hc watch (view g input s).bad g.vertices
        (readBits watch s) (readBits watch goal)) := by
  rw [projected_terminal_iff]
  constructor
  · rintro ⟨u, term, fits⟩
    refine ⟨?_, u, term, ?_⟩
    · intro e pe missed
      obtain ⟨⟨side, cut⟩, _, others⟩ := cover.2 e pe missed
      have eq : score g (cert e) false u = score g (cert e) false goal := by
        apply scoreAgree
        intro j chosen
        by_cases h : j = e
        · subst j; exact fits _ pe
        · obtain ⟨i, rfl⟩ := others j chosen h
          exact fits _ (cover.1 i)
      exact eq.symm.trans (cut_fixed cut _ _ term base)
    · funext i
      exact fits _ (cover.1 i)
  · rintro ⟨test, u, term, matchBits⟩
    refine ⟨u, term, ?_⟩
    intro e pe
    by_cases seen : ∃ i, watch i = e
    · obtain ⟨i, rfl⟩ := seen
      exact congrFun matchBits i
    obtain ⟨⟨side, cut⟩, picked, others⟩ := cover.2 e pe seen
    have same := (cut_fixed cut _ _ term base).trans (test e pe seen).symm
    apply forceLast picked same
    intro j select ne
    obtain ⟨i, rfl⟩ := others j select ne
    exact congrFun matchBits i

#print axioms propagate_iff
#print axioms transition_iff
#print axioms process_iff
#print axioms projected_terminal_iff
#print axioms cut_fixed
#print axioms reduced_iff
end Projected
