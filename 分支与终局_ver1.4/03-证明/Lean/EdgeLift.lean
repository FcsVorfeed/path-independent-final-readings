import Endpoint

/- 编号内边、实际翻线与最坏运行长度。仅依赖原 Endpoint 和 Lean 4.27.0 标准库。
   以下所有网络均为有限的，允许平行内边。true 代表负号，乘积对应异或。
   本文件不把数学图解释成受实验验证的量子或时空动力学。 -/
set_option autoImplicit false
namespace EdgeLift
open Endpoint

variable {V E : Type}

section Count

/- 给任意严格下降的高度重新编号。一个点的秩是严格低于它的点数加一。
   秩无需连续，且高度相同的点不会互相计数。 -/
def below (xs : List V) (h : V → Nat) (v : V) : Nat :=
  xs.countP fun u => decide (h u < h v)

def rank (xs : List V) (h : V → Nat) (v : V) : Nat := below xs h v + 1

theorem below_cons (x : V) (xs : List V) (h : V → Nat) (v : V) :
    below (x :: xs) h v = below xs h v + (if h x < h v then 1 else 0) := by
  simp [below, List.countP_cons]

theorem below_mono (xs : List V) (h : V → Nat) {u v : V} (lt : h u < h v) :
    below xs h u ≤ below xs h v := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [below_cons, below_cons]; split <;> split <;> omega

theorem rank_strict (xs : List V) (h : V → Nat) {u v : V}
    (mem : u ∈ xs) (lt : h u < h v) : rank xs h u < rank xs h v := by
  unfold rank
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rw [below_cons, below_cons]
    rcases List.mem_cons.mp mem with eq | tail
    · subst x
      have := below_mono xs h lt
      simp [lt]; omega
    · have := ih tail
      split <;> split <;> omega

def ranked (g : Network V) : Network V :=
  {g with
    height := rank g.nodes g.height
    positive := fun _ => Nat.zero_lt_succ _
    bottom := by
      have z : below g.nodes g.height g.port = 0 := by
        refine List.countP_eq_zero.mpr ?_
        intro v _
        simp [g.bottom, Nat.ne_of_gt (g.positive v)]
      exact congrArg Nat.succ z
    lower := fun {_ w} e => rank_strict _ _ (g.covers w) (g.lower e)}

private theorem add_vertex (x : V) (xs ys : List V) (h : V → Nat) :
    weight (rank (x :: xs) h) ys (fun _ => true) =
      weight (rank xs h) ys (fun _ => true) +
        ys.countP (fun v => decide (h x < h v)) := by
  induction ys with
  | nil => simp [weight]
  | cons v ys ih =>
    simp only [weight, if_true, ih, List.countP_cons, decide_eq_true_eq]
    unfold rank
    rw [below_cons]
    omega

private theorem count_pairs (x : V) (xs : List V) (h : V → Nat) :
    below xs h x + xs.countP (fun v => decide (h x < h v)) ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons v xs ih =>
    simp only [below_cons, List.countP_cons, decide_eq_true_eq, List.length_cons]
    split <;> split <;> omega

theorem rank_sum_twice (xs : List V) (h : V → Nat) :
    weight (rank xs h) xs (fun _ => true) * 2 ≤ xs.length * (xs.length + 1) := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    have bound := count_pairs x xs h
    simp only [weight, if_true, add_vertex x xs xs h, List.length_cons]
    conv => lhs; arg 1; arg 1; unfold rank; rw [below_cons, if_neg (Nat.lt_irrefl _)]
    rw [Nat.add_mul xs.length 1 (xs.length+1+1), Nat.mul_add xs.length (xs.length+1) 1,
        Nat.mul_one, Nat.one_mul]
    omega

theorem weights_le (xs : List V) (h : V → Nat) (d : V → Bool) :
    weight h xs d ≤ weight h xs (fun _ => true) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [weight, if_true]; split <;> omega

variable [DecidableEq V]

theorem ranked_run {g : Network V} {s t : State V} {n : Nat} (r : Run g n s t) :
    Run (ranked g) n s t := by
  induction r with
  | nil s => exact Run.nil _
  | next m _ ih =>
    refine Run.next ?_ ih
    cases m with
    | along d b v w lit link => exact Move.along d b v w lit link
    | emit d b lit => exact Move.emit d b lit

/-- 适用任意正整数下降标号。无须假设标号值本身不超过节点数。 -/
theorem triangular_bound {g : Network V} {s t : State V} {n : Nat} (r : Run g n s t) :
    n ≤ g.nodes.length * (g.nodes.length + 1) / 2 := by
  have a : n ≤ energy (ranked g) s := by
    have := (Endpoint.bound (ranked_run r)).2
    omega
  have b := weights_le g.nodes (rank g.nodes g.height) s.bad
  exact Nat.le_trans (Nat.le_trans a b) ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (rank_sum_twice g.nodes g.height))

end Count

/- V 是顶点类型，E 是内边编号类型。边只用端点表示，不把相同端点的平行边混同。
   从每一顶点都能走到出口点，形式上正是此处的连通性假设。 -/
structure Graph (V E : Type) where
  vertices : List V
  vertices_once : vertices.Nodup
  vertices_all : ∀ v, v ∈ vertices
  edges : List E
  edges_once : edges.Nodup
  edges_all : ∀ e, e ∈ edges
  src : E → V
  dst : E → V
  distinct : ∀ e, src e ≠ dst e
  port : V

def Joins (g : Graph V E) (e : E) (v w : V) : Prop :=
  (g.src e = v ∧ g.dst e = w) ∨ (g.src e = w ∧ g.dst e = v)

inductive ToPort (g : Graph V E) : V → Nat → Prop where
  | done : ToPort g g.port 0
  | step {v w : V} {e : E} {n : Nat} :
      Joins g e v w → ToPort g w n → ToPort g v (n+1)

def Connected (g : Graph V E) : Prop := ∀ v, ∃ n, ToPort g v n

private theorem least {p : Nat → Prop} (ex : ∃ n, p n) :
    ∃ n, p n ∧ ∀ m, p m → n ≤ m := by
  obtain ⟨n,hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, m < n ∧ p m
    · obtain ⟨m,l,h⟩ := smaller
      exact ih m l h
    · exact ⟨n,hn,fun m h => Nat.le_of_not_gt fun l => smaller ⟨m,l,h⟩⟩

section Distance
variable (g : Graph V E) (hc : Connected g)

noncomputable def distance (v : V) : Nat :=
  Classical.choose (least (hc v))

theorem shortest (v : V) :
    ToPort g v (distance g hc v) ∧ ∀ m, ToPort g v m → distance g hc v ≤ m :=
  Classical.choose_spec (least (hc v))

theorem dist_port : distance g hc g.port = 0 :=
  Nat.eq_zero_of_le_zero ((shortest g hc _).2 _ ToPort.done)

theorem closer (v : V) (ne : v ≠ g.port) :
    ∃ w, (∃ e, Joins g e v w) ∧ distance g hc w < distance g hc v := by
  have walk := (shortest g hc v).1
  generalize eq : distance g hc v = k at walk ⊢
  cases walk with
  | done => exact False.elim (ne rfl)
  | @step v w e n joins tail =>
    exact ⟨w,⟨e,joins⟩,Nat.lt_succ_of_le ((shortest g hc w).2 n tail)⟩

noncomputable def machine : Network V where
  nodes := g.vertices
  unique := g.vertices_once
  covers := g.vertices_all
  port := g.port
  height := fun v => distance g hc v + 1
  positive := fun _ => Nat.zero_lt_succ _
  bottom := by rw [dist_port]
  route := fun v w => (∃ e, Joins g e v w) ∧ distance g hc w < distance g hc v
  lower := fun link => Nat.succ_lt_succ link.2
  progress := closer g hc

theorem unit_drop {v w : V} (link : (machine g hc).route v w) :
    (machine g hc).height w + 1 = (machine g hc).height v := by
  change (∃ e, Joins g e v w) ∧ distance g hc w < distance g hc v at link
  obtain ⟨⟨e,joined⟩,lt⟩ := link
  have h := (shortest g hc v).2 _ (ToPort.step joined (shortest g hc w).1)
  change distance g hc w + 1 + 1 = distance g hc v + 1
  omega

end Distance

/- 实体状态只存每条编号内边的符号，以及唯一出口线的符号。
   input v 是接在 v 处所有固定入口的异或。局部检查只读与 v 相接的边。 -/
structure Wires (E : Type) where
  bit : E → Bool
  output : Bool

def outputFlip (s : Wires E) : Wires E := ⟨s.bit, !s.output⟩
def edgeFlip [DecidableEq E] (e : E) (s : Wires E) : Wires E :=
  ⟨Endpoint.flip e s.bit, s.output⟩

section Correspondence
variable [DecidableEq V] (g : Graph V E)

def term (b : E → Bool) (v : V) (e : E) : Bool :=
  if v = g.src e ∨ v = g.dst e then b e else false

def view (input : V → Bool) (s : Wires E) : State V :=
  ⟨fun v => input v ^^ parity g.edges (term g s.bit v) ^^
              (if v = g.port then s.output else false), s.output⟩

def negatives (b : E → Bool) (es : List E) : List (V × V) :=
  (es.filter b).map (fun e => (g.src e,g.dst e))

private theorem incidence (b : E → Bool) (input : V → Bool) (v : V) (es : List E) :
    wire (negatives g b es) input v = (input v ^^ parity es (term g b v)) := by
  induction es with
  | nil => simp [wire, negatives, parity]
  | cons e es ih =>
    cases bit : b e with
    | false =>
      have skip : negatives g b (e :: es) = negatives g b es := by
        simp [negatives, bit]
      rw [skip, ih, parity]
      simp [term, bit]
    | true =>
      have keep : negatives g b (e :: es) = (g.src e,g.dst e) :: negatives g b es := by
        simp [negatives, bit]
      rw [keep, wire, parity]
      have diff := g.distinct e
      by_cases first : v = g.src e
      · simp only [Endpoint.flip, first, diff, if_true, if_false]
        subst v
        rw [ih]
        simp [term,bit]
      · by_cases second : v = g.dst e
        · simp only [Endpoint.flip, if_neg first, if_pos second]
          rw [ih]
          simp [term,second,bit]
        · simp only [Endpoint.flip, if_neg first, if_neg second]
          rw [ih]
          simp [term,first,second]

/-- 逐点异或与“每条负线贡献两次”构造相符。 -/
theorem view_start (hc : Connected g) (input : V → Bool) (s : Wires E) :
    view g input s = start (machine g hc) input (negatives g s.bit g.edges) s.output := by
  rcases s with ⟨b,out⟩
  unfold view start
  congr 1
  funext v
  change (input v ^^ parity g.edges (term g b v) ^^ (if v = g.port then out else false)) =
    (if out then Endpoint.flip g.port (wire (negatives g b g.edges) input)
      else wire (negatives g b g.edges) input) v
  cases out <;> by_cases hit : v = g.port <;>
    simp only [Endpoint.flip, if_true, Bool.false_eq_true, if_false, incidence] <;>
    simp [hit]

theorem view_output (input : V → Bool) (s : Wires E) :
    view g input (outputFlip s) = ⟨Endpoint.flip g.port (view g input s).bad,!s.output⟩ := by
  unfold view outputFlip
  congr 1
  funext v
  by_cases hit : v = g.port <;> simp [Endpoint.flip,hit]

variable [DecidableEq E]

private theorem term_flip (e : E) (b : E → Bool) (v : V) :
    term g (Endpoint.flip e b) v =
      if v = g.src e ∨ v = g.dst e then Endpoint.flip e (term g b v) else term g b v := by
  funext f
  by_cases eq : f = e
  · subst f
    by_cases hit : v = g.src e ∨ v = g.dst e
    · rw [if_pos hit]
      simp only [term, Endpoint.flip, if_pos hit, if_true]
    · rw [if_neg hit]
      simp only [term, if_neg hit]
  · split <;> simp [term,Endpoint.flip,eq]

theorem view_edge (input : V → Bool) (s : Wires E) {e : E} {u w : V}
    (joined : Joins g e u w) :
    view g input (edgeFlip e s) =
      ⟨Endpoint.flip w (Endpoint.flip u (view g input s).bad),s.output⟩ := by
  have neq : u ≠ w := by
    have diff := g.distinct e
    rcases joined with ⟨a,b⟩ | ⟨a,b⟩ <;> grind
  unfold view edgeFlip
  congr 1
  funext v
  have iff : (v = g.src e ∨ v = g.dst e) ↔ (v = u ∨ v = w) := by
    rcases joined with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,or_comm]
  have h := (change _ (fun _ => 1) (term g s.bit v) e g.edges_once (g.edges_all e)).1
  simp only [term_flip, iff, Endpoint.flip]
  by_cases a : v = u
  · have b : v ≠ w := a ▸ neq
    simp only [if_pos (Or.inl a), if_neg b, if_pos a]
    rw [h]
    simp
  · by_cases b : v = w
    · simp only [if_pos (Or.inr b), if_pos b, if_neg a]
      rw [h]
      simp
    · simp [a,b]

end Correspondence

section Dynamics
variable [DecidableEq V] [DecidableEq E]

/-- 一步只改一个编号内边，或只改出口线。允许任意亮灯节点及其任意降距边。 -/
inductive Repair (g : Graph V E) (hc : Connected g) (input : V → Bool) :
    Wires E → Wires E → Prop where
  | inner {s : Wires E} {e : E} {v w : V}
      (lit : (view g input s).bad v = true) (joined : Joins g e v w)
      (toward : distance g hc w < distance g hc v) :
      Repair g hc input s (edgeFlip e s)
  | emit {s : Wires E} (lit : (view g input s).bad g.port = true) :
      Repair g hc input s (outputFlip s)

inductive Repairs (g : Graph V E) (hc : Connected g) (input : V → Bool) :
    Nat → Wires E → Wires E → Prop where
  | nil (s) : Repairs g hc input 0 s s
  | cons {s t u n} : Repair g hc input s t → Repairs g hc input n t u →
      Repairs g hc input (n+1) s u

variable {g : Graph V E} {hc : Connected g} {input : V → Bool} {s t : Wires E} {n : Nat}

theorem step_projects (m : Repair g hc input s t) :
    Move (machine g hc) (view g input s) (view g input t) := by
  cases m with
  | @inner e v w lit joined toward =>
    rw [view_edge g input s joined]
    exact Move.along _ _ v w lit ⟨⟨e,joined⟩,toward⟩
  | emit lit =>
    rw [view_output]
    exact Move.emit _ _ lit

/-- 反向提升很重要。若只知道每一步都投影，无法排除具体状态比抽象状态提前卡死。 -/
theorem step_lifts {a : State V} (m : Move (machine g hc) (view g input s) a) :
    ∃ t, Repair g hc input s t ∧ view g input t = a := by
  cases m with
  | along _ _ v w lit link =>
    obtain ⟨⟨e,j⟩,h⟩ := link
    exact ⟨edgeFlip e s, Repair.inner lit j h, view_edge g input s j⟩
  | emit _ _ lit => exact ⟨outputFlip s, Repair.emit lit, view_output g input s⟩

theorem stop_iff :
    (¬ ∃ t, Repair g hc input s t) ↔
      ¬ ∃ a, Move (machine g hc) (view g input s) a := by
  constructor
  · rintro stop ⟨_,m⟩
    obtain ⟨t,r,_⟩ := step_lifts m
    exact stop ⟨t,r⟩
  · rintro stop ⟨_,r⟩
    exact stop ⟨_,step_projects r⟩

theorem run_projects (r : Repairs g hc input n s t) :
    Run (machine g hc) n (view g input s) (view g input t) := by
  induction r with
  | nil s => exact Run.nil _
  | cons m _ ih => exact Run.next (step_projects m) ih

private theorem lift_aux {a b : State V} (r : Run (machine g hc) n a b)
    (fromState : view g input s = a) :
    ∃ t, Repairs g hc input n s t ∧ view g input t = b := by
  induction r generalizing s with
  | nil a => exact ⟨s,Repairs.nil s,fromState⟩
  | next m _ ih =>
    rw [← fromState] at m
    obtain ⟨mid,r1,eq⟩ := step_lifts m
    obtain ⟨t,r2,last⟩ := ih eq
    exact ⟨t,Repairs.cons r1 r2,last⟩

theorem run_lifts {a : State V} (r : Run (machine g hc) n (view g input s) a) :
    ∃ t, Repairs g hc input n s t ∧ view g input t = a := lift_aux r rfl

/-- 不要求终止。任一合法前缀都满足统一三角界。 -/
theorem prefix_bound (r : Repairs g hc input n s t) :
    n ≤ g.vertices.length * (g.vertices.length + 1) / 2 :=
  triangular_bound (run_projects r)

/-- 具体编号内边运行没有无限合法步序列。 -/
theorem no_infinite (g : Graph V E) (hc : Connected g) (input : V → Bool)
    (f : Nat → Wires E) : ¬ ∀ n, Repair g hc input (f n) (f (n+1)) := by
  intro always
  exact no_infinite_run (machine g hc) (fun n => view g input (f n))
    (fun n => step_projects (always n))

/-- 具体图上存在终止运行，无须假设某次初始化已经处在合法终点。 -/
theorem can_finish (g : Graph V E) (hc : Connected g) (input : V → Bool) (s : Wires E) :
    ∃ n t, Repairs g hc input n s t ∧ ¬ ∃ u, Repair g hc input t u := by
  obtain ⟨n,a,r,stop⟩ := finish (machine g hc) (view g input s)
  obtain ⟨t,run,eq⟩ := run_lifts r
  exact ⟨n,t,run,stop_iff.mpr (by rw [eq]; exact stop)⟩

/-- 每一次实际停机都给出一样的单出口，内部各条线的最终取值可不同。 -/
theorem edge_endpoint (r : Repairs g hc input n s t) (stop : ¬ ∃ u, Repair g hc input t u) :
    n ≤ g.vertices.length * (g.vertices.length + 1) / 2 ∧
    t.output = parity g.vertices input := by
  have run := run_projects r
  rw [view_start g hc input s] at run
  exact ⟨prefix_bound r,
    (endpoint (machine g hc) input _ _ run (stop_iff.mp stop)).2⟩

end Dynamics

section Longest
variable [DecidableEq V]

/- 把高度最低的亮灯点作为下一处。它的任一下坡邻点都不亮。
   若降距边恰好降低一级，这一步既不合并两盏灯，也不会多消耗势能。 -/
private theorem drop_one (g : Network V)
    (unit : ∀ {v w}, g.route v w → g.height w + 1 = g.height v)
    (s : State V) (can : ∃ t, Move g s t) :
    ∃ t, Move g s t ∧ energy g t + 1 = energy g s := by
  have litHeight : ∃ n, ∃ v, s.bad v = true ∧ g.height v = n := by
    obtain ⟨_,m⟩ := can
    cases m with
    | along d b v w lit link => exact ⟨_,v,lit,rfl⟩
    | emit d b lit => exact ⟨_,g.port,lit,rfl⟩
  obtain ⟨n,⟨v,lit,hv⟩,smallest⟩ := least litHeight
  have old := (Endpoint.change _ g.height s.bad v g.unique (g.covers v)).2
  simp only [lit,if_true,Nat.add_zero] at old
  by_cases atPort : v = g.port
  · subst v
    exact ⟨_,Move.emit s.bad s.lamp lit, by
      rw [g.bottom] at old
      exact old⟩
  · obtain ⟨w,link⟩ := g.progress v atPort
    have lower := g.lower link
    have dark : s.bad w = false := Bool.eq_false_iff.mpr (by
      intro yes
      have := smallest _ ⟨w,yes,rfl⟩
      omega)
    have ne : w ≠ v := by intro e; rw [e] at lower; omega
    have still : Endpoint.flip v s.bad w = false := by simp [Endpoint.flip,ne,dark]
    have new := (Endpoint.change _ g.height (Endpoint.flip v s.bad) w
      g.unique (g.covers w)).2
    simp only [still,Bool.false_eq_true,if_false,Nat.add_zero] at new
    refine ⟨_, Move.along s.bad s.lamp v w lit link, ?_⟩
    simp only [energy]
    have := unit link
    omega

private theorem exhaust (g : Network V)
    (unit : ∀ {v w}, g.route v w → g.height w + 1 = g.height v) (s : State V) :
    ∃ t, Run g (energy g s) s t ∧ ¬ ∃ u, Move g t u := by
  by_cases can : ∃ t, Move g s t
  · obtain ⟨t,m,eq⟩ := drop_one g unit s can
    have dec := (step m).2
    obtain ⟨u,r,done⟩ := exhaust g unit t
    rw [← eq]
    exact ⟨u,Run.next m r,done⟩
  · have off := (halt_iff g s).mp can
    have z (xs : List V) : weight g.height xs s.bad = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [weight,off x,ih]
    rw [energy,z]
    exact ⟨s,Run.nil _,can⟩
termination_by energy g s

variable [DecidableEq E]

/-- 在任意具体图和任意指定初态上，初始势能恰好等于可能运行长度的最大值。
    这里取最短距离加一为标号。对任意下降标号只能保证它是上界。 -/
theorem worst_length (g : Graph V E) (hc : Connected g) (input : V → Bool) (s : Wires E) :
    let k := energy (machine g hc) (view g input s)
    (∀ n t, Repairs g hc input n s t → n ≤ k) ∧
    (∃ t, Repairs g hc input k s t ∧ ¬ ∃ u, Repair g hc input t u) := by
  constructor
  · intro n t r
    have := (Endpoint.bound (run_projects r)).2
    omega
  · obtain ⟨a,r,done⟩ := exhaust (machine g hc) (unit_drop g hc) (view g input s)
    obtain ⟨t,run,eq⟩ := run_lifts r
    exact ⟨t,run,stop_iff.mpr (by rw [eq]; exact done)⟩

theorem sharp_energy_bound (g : Graph V E) (hc : Connected g) (input : V → Bool) (s : Wires E) :
    energy (machine g hc) (view g input s) ≤
    g.vertices.length * (g.vertices.length + 1) / 2 := by
  obtain ⟨t,r,_⟩ := (worst_length g hc input s).2
  exact prefix_bound r

end Longest

section Tight

/- 三角界可达。取 n+1 个节点的链 0—1—…—n，出口在 0。
   每点放一个负入口，内边和出口初始全正，故所有节点都亮灯。 -/
private theorem map_succ_unique {n : Nat} (xs : List (Fin n)) (nd : xs.Nodup) :
    (xs.map Fin.succ).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih tail⟩
    intro mem
    obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
    exact fresh ((Fin.succ_inj.mp e) ▸ hy)

private theorem fin_unique (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_,map_succ_unique _ ih⟩
    intro mem
    obtain ⟨v,_,e⟩ := List.mem_map.mp mem
    have := congrArg Fin.val e
    simp at this

def chain (n : Nat) : Graph (Fin (n+1)) (Fin n) where
  vertices := List.finRange (n+1)
  vertices_once := fin_unique _
  vertices_all := List.mem_finRange
  edges := List.finRange n
  edges_once := fin_unique _
  edges_all := List.mem_finRange
  src := Fin.castSucc
  dst := Fin.succ
  distinct := by
    intro i eq
    have := congrArg Fin.val eq
    simp at this
  port := 0

theorem chain_walk (n : Nat) (v : Fin (n+1)) : ToPort (chain n) v v.val := by
  obtain ⟨i,inRange⟩ := v
  induction i with
  | zero => exact ToPort.done
  | succ i ih =>
    let e : Fin n := ⟨i,by omega⟩
    exact ToPort.step (e := e) (w := e.castSucc) (Or.inr ⟨rfl,rfl⟩)
      (ih (by omega))

theorem chain_connected (n : Nat) : Connected (chain n) :=
  fun v => ⟨v.val, chain_walk n v⟩

private theorem chain_lower {n k : Nat} {v : Fin (n+1)} (walk : ToPort (chain n) v k) :
    v.val ≤ k := by
  induction walk with
  | done => exact Nat.le_refl 0
  | @step v w e k join tail ih =>
    change (e.castSucc = v ∧ e.succ = w) ∨ (e.castSucc = w ∧ e.succ = v) at join
    rcases join with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢ <;> omega

theorem chain_distance (n : Nat) (v : Fin (n+1)) :
    distance (chain n) (chain_connected n) v = v.val := by
  have s := shortest (chain n) (chain_connected n) v
  exact Nat.le_antisymm (s.2 _ (chain_walk n v)) (chain_lower s.1)

private theorem sum_cast (n : Nat) (xs : List (Fin n)) :
    weight (fun v : Fin (n+1) => v.val + 1) (xs.map Fin.castSucc ++ [Fin.last n])
      (fun _ => true) = weight (fun v => v.val + 1) xs (fun _ => true) + (n+1) := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => simp [weight,ih,Nat.add_assoc]

private theorem chain_sum (k : Nat) :
    weight (fun v : Fin k => v.val + 1) (List.finRange k) (fun _ => true) * 2 =
      k * (k+1) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [List.finRange_succ_last, sum_cast, Nat.add_mul, ih,
        Nat.add_mul k 1 (k+1+1), Nat.mul_add k (k+1) 1, Nat.mul_one, Nat.one_mul]
    omega

def chain_start (n : Nat) : Wires (Fin n) := ⟨fun _ => false,false⟩

theorem chain_energy (n : Nat) :
    energy (machine (chain n) (chain_connected n))
      (view (chain n) (fun _ => true) (chain_start n)) =
    (n+1) * (n+2) / 2 := by
  have on : (view (chain n) (fun _ => true) (chain_start n)).bad = fun _ => true := by
    rw [view_start (chain n) (chain_connected n)]
    have off (xs : List (Fin n)) : xs.filter (fun _ => false) = [] := by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact ih
    simp [start,chain_start,negatives,off,wire]
  rw [energy,on]
  change weight (fun v => distance (chain n) (chain_connected n) v + 1)
    (List.finRange (n+1)) (fun _ => true) = _
  simp only [chain_distance]
  exact Nat.eq_div_of_mul_eq_left (by decide : 2 ≠ 0) (chain_sum (n+1))

/-- 所有正节点数均可取到上界，且不需要平行边。参数 n 表示内边数。 -/
theorem chain_attains (n : Nat) :
    ∃ t, Repairs (chain n) (chain_connected n) (fun _ => true)
            ((n+1) * (n+2) / 2) (chain_start n) t ∧
        ¬ ∃ u, Repair (chain n) (chain_connected n) (fun _ => true) t u := by
  rw [← chain_energy n]
  exact (worst_length _ _ _ _).2

end Tight

#print axioms triangular_bound
#print axioms step_projects
#print axioms step_lifts
#print axioms edge_endpoint
#print axioms no_infinite
#print axioms can_finish
#print axioms worst_length
#print axioms sharp_energy_bound
#print axioms chain_attains

end EdgeLift
