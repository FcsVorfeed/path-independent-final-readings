import Std

/- 一张有限网络的局部修正算法。false 表示 +，true 表示 −。
   节点上的位表示此处是否违反奇偶约束。只翻一条内边，恰好改变它的
   两个端点。只翻唯一出口，恰好改变出口节点和读数。 -/
set_option autoImplicit false
namespace Endpoint

variable {V : Type} [DecidableEq V]

structure Network (V : Type) where
  nodes : List V
  unique : nodes.Nodup
  covers : ∀ v, v ∈ nodes
  port : V
  height : V → Nat
  positive : ∀ v, 0 < height v
  bottom : height port = 1
  route : V → V → Prop
  lower : ∀ {v w}, route v w → height w < height v
  progress : ∀ v, v ≠ port → ∃ w, route v w

structure State (V : Type) where
  bad : V → Bool
  lamp : Bool

def flip (v : V) (d : V → Bool) : V → Bool :=
  fun w => if w = v then !(d w) else d w

def parity : List V → (V → Bool) → Bool
  | [], _ => false
  | v :: vs, d => d v ^^ parity vs d

def weight (h : V → Nat) : List V → (V → Bool) → Nat
  | [], _ => 0
  | v :: vs, d => (if d v then h v else 0) + weight h vs d

theorem outside (xs : List V) (h : V → Nat) (d : V → Bool) (v : V)
    (absent : v ∉ xs) :
    parity xs (flip v d) = parity xs d ∧ weight h xs (flip v d) = weight h xs d := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have xne : x ≠ v := by rintro rfl; exact absent (by simp)
    obtain ⟨p,w⟩ := ih (by intro e; exact absent (List.mem_cons_of_mem x e))
    simp only [parity, weight, p, w, flip, if_neg xne, and_self]

theorem change (xs : List V) (h : V → Nat) (d : V → Bool) (v : V)
    (nd : xs.Nodup) (mem : v ∈ xs) :
    parity xs (flip v d) = !(parity xs d) ∧
    weight h xs (flip v d) + (if d v then h v else 0) =
      weight h xs d + (if d v then 0 else h v) := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    by_cases same : x = v
    · subst x
      obtain ⟨p,w⟩ := outside xs h d v fresh
      simp only [parity, weight, p, w, flip, if_true]
      cases d v <;> cases parity xs d <;> simp [Nat.add_comm]
    · obtain ⟨p,w⟩ := ih nd' ((List.mem_cons.mp mem).resolve_left (Ne.symm same))
      have here : flip v d x = d x := if_neg same
      simp only [parity, weight, p, here]
      constructor
      · cases d x <;> cases parity xs d <;> rfl
      · omega

/- inputs v 是 v 处所有固定入口位的异或。edges 列出初值为 1 的内边。
   每条边贡献两次，与边的存储顺序及内边取值无关。 -/
def wire : List (V × V) → (V → Bool) → (V → Bool)
  | [], d => d
  | (u,v) :: es, d => flip u (flip v (wire es d))

def start (g : Network V) (inputs : V → Bool) (edges : List (V × V)) (lamp : Bool) :
    State V :=
  ⟨if lamp then flip g.port (wire edges inputs) else wire edges inputs, lamp⟩

def total (g : Network V) (s : State V) := parity g.nodes s.bad ^^ s.lamp
def energy (g : Network V) (s : State V) := weight g.height g.nodes s.bad

theorem at_node (g : Network V) (d : V → Bool) (v : V) :
    parity g.nodes (flip v d) = !(parity g.nodes d) :=
  (change _ g.height d v g.unique (g.covers v)).1

theorem input_total (g : Network V) (inputs : V → Bool) (edges : List (V × V))
    (lamp : Bool) : total g (start g inputs edges lamp) = parity g.nodes inputs := by
  have p : parity g.nodes (wire edges inputs) = parity g.nodes inputs := by
    induction edges with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨u,v⟩
      rw [wire, at_node g, at_node g, Bool.not_not, ih]
  cases lamp <;> simp [total, start, at_node g, p]

inductive Move (g : Network V) : State V → State V → Prop where
  | along (d : V → Bool) (b : Bool) (v w : V)
      (lit : d v = true) (link : g.route v w) :
      Move g ⟨d,b⟩ ⟨flip w (flip v d), b⟩
  | emit (d : V → Bool) (b : Bool) (lit : d g.port = true) :
      Move g ⟨d,b⟩ ⟨flip g.port d, !b⟩

theorem step {g : Network V} {s t : State V} (m : Move g s t) :
    total g t = total g s ∧ energy g t < energy g s := by
  cases m with
  | along d b v w lit link =>
    have dec := g.lower link
    have p := (change _ g.height d v g.unique (g.covers v)).2
    have q := (change _ g.height (flip v d) w g.unique (g.covers w)).2
    simp only [lit, if_true] at p
    constructor
    · simp [total, at_node g]
    · simp only [energy]
      cases e : flip v d w <;> simp [e] at q <;> omega
  | emit d b lit =>
    have p := (change _ g.height d g.port g.unique (g.covers g.port)).2
    simp [lit, g.bottom] at p
    constructor
    · simp only [total, at_node g]
      cases b <;> cases parity g.nodes d <;> rfl
    · simp only [energy]
      omega

theorem halt_iff (g : Network V) (s : State V) :
    (¬ ∃ t, Move g s t) ↔ ∀ v, s.bad v = false := by
  rcases s with ⟨d,b⟩
  constructor
  · intro stop v
    change d v = false
    cases e : d v with
    | false => rfl
    | true =>
      exfalso
      by_cases hv : v = g.port
      · subst v
        exact stop ⟨_, Move.emit d b e⟩
      · obtain ⟨w,hw⟩ := g.progress v hv
        exact stop ⟨_, Move.along d b v w e hw⟩
  · rintro clear ⟨_,m⟩
    cases m with
    | along d b v w lit link => exact Bool.false_ne_true ((clear v).symm.trans lit)
    | emit d b lit => exact Bool.false_ne_true ((clear g.port).symm.trans lit)

inductive Run (g : Network V) : Nat → State V → State V → Prop where
  | nil (s) : Run g 0 s s
  | next {s t u n} : Move g s t → Run g n t u → Run g (n+1) s u

theorem bound {g : Network V} {s t : State V} {n : Nat} (r : Run g n s t) :
    total g t = total g s ∧ n + energy g t ≤ energy g s := by
  induction r with
  | nil => simp
  | next m _ ih =>
    obtain ⟨p,q⟩ := step m
    exact ⟨ih.1.trans p, by omega⟩

theorem no_infinite_run (g : Network V) (f : Nat → State V) :
    ¬ ∀ i, Move g (f i) (f (i+1)) := by
  intro always
  have lim (n : Nat) : n + energy g (f n) ≤ energy g (f 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have drop := (step (always n)).2
      omega
  have := lim (energy g (f 0) + 1)
  omega

theorem finish (g : Network V) (s : State V) :
    ∃ n t, Run g n s t ∧ ¬ ∃ u, Move g t u := by
  by_cases can : ∃ t, Move g s t
  · obtain ⟨t,m⟩ := can
    have drop := (step m).2
    obtain ⟨n,u,r,done⟩ := finish g t
    exact ⟨n+1,u,Run.next m r,done⟩
  · exact ⟨0,s,Run.nil s,can⟩
termination_by energy g s

/-- 任意有限极大运行都在初始势能步以内结束，灯值只取决于输入。 -/
theorem endpoint (g : Network V) (inputs : V → Bool) (edges : List (V × V))
    (lamp : Bool) {s : State V} {n : Nat} (r : Run g n (start g inputs edges lamp) s)
    (stop : ¬ ∃ t, Move g s t) :
    n ≤ energy g (start g inputs edges lamp) ∧ s.lamp = parity g.nodes inputs := by
  obtain ⟨p,q⟩ := bound r
  have clear := (halt_iff g s).mp stop
  have zero (xs : List V) : parity xs s.bad = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [parity, clear x, ih]
  rw [input_total] at p
  exact ⟨by omega, by simpa [total, zero] using p⟩

/- 两个附带的布尔命题。只核验归约中的逻辑等价和 GHZ 的经典矛盾。 -/
theorem constant_iff_unsat {A : Type} (f : A → Bool) :
    (∀ (x y : A) (t u : Bool), (t && f x) = (u && f y)) ↔
      ¬ ∃ x, f x = true := by
  constructor
  · rintro all ⟨x,h⟩
    simpa [h] using all x x true false
  · intro none x y t u
    have off (z : A) : f z = false := Bool.eq_false_iff.mpr (fun h => none ⟨z,h⟩)
    simp [off]

theorem ghz_no_table :
    ¬ ∃ xa xb xc ya yb yc : Bool,
      (xa ^^ xb ^^ xc) = false ∧ (xa ^^ yb ^^ yc) = true ∧
      (ya ^^ xb ^^ yc) = true ∧ (ya ^^ yb ^^ xc) = true := by decide

/- 即使没有任何停机状态，也可要求一个读数最终稳定。
   下面只把有限可达状态列成表，表不要求无重复。
   回路由同一合法轨迹上两次访问同一状态给出。 -/
section Persistent
variable {X Y : Type}

def Path (R : X → X → Prop) (s : X) (f : Nat → X) : Prop :=
  f 0 = s ∧ ∀ n, R (f n) (f (n+1))

def rewind (i period n : Nat) : Nat :=
  if n < i then n else i + (n-i) % period

theorem repeat_segment {R : X → X → Prop} {s : X} {f : Nat → X} (ok : Path R s f)
    (i p : Nat) (hp : 0 < p) (back : f (i+p) = f i) :
    Path R s (fun n => f (rewind i p n)) := by
  constructor
  · have h0 : rewind i p 0 = 0 := by
      cases i <;> simp [rewind]
    exact (congrArg f h0).trans ok.1
  · intro n
    change R (f (rewind i p n)) (f (rewind i p (n+1)))
    by_cases early : n < i
    · have h1 : rewind i p (n+1) = n+1 := by
        by_cases lt : n+1 < i
        · simp [rewind, lt]
        · have same : n+1 = i := by omega
          rw [same]; simp [rewind]
      rw [h1, rewind, if_pos early]
      exact ok.2 n
    · have h : i ≤ n := by omega
      have later : ¬ n+1 < i := by omega
      simp only [rewind, if_neg early, if_neg later, Nat.sub_add_comm h]
      rw [← Nat.mod_add_mod (n-i) p 1]
      have small := Nat.mod_lt (n-i) hp
      by_cases last : (n-i) % p + 1 = p
      · rw [last, Nat.mod_self, Nat.add_zero, ← back]
        rw [← show i + (n-i)%p + 1 = i+p by omega]
        exact ok.2 _
      · rw [Nat.mod_eq_of_lt (show (n-i)%p+1 < p by omega), ← Nat.add_assoc]
        exact ok.2 _

theorem stable_iff (R : X → X → Prop) (s : X) (q : X → Y) (y : Y)
    (xs : List X) (finite : ∀ f, Path R s f → ∀ n, f n ∈ xs) :
    (∀ f, Path R s f → ∃ N, ∀ n, N ≤ n → q (f n) = y) ↔
    (∀ f, Path R s f → ∀ i j, i < j → f i = f j → q (f i) = y) := by
  constructor
  · intro settle f ok i j h eq
    let p := j-i
    have hp : 0 < p := by unfold p; omega
    have back : f (i+p) = f i := by rw [show i+p=j by unfold p; omega, eq]
    obtain ⟨N,after⟩ := settle _ (repeat_segment ok i p hp back)
    have large := Nat.le_mul_of_pos_right N hp
    have ret := after (i+N*p) (by omega)
    have here : rewind i p (i+N*p) = i := by
      rw [rewind, if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_mod_left, Nat.add_zero]
    simpa only [here] using ret
  · intro loop f ok
    have bound_on (vs : List X) : ∃ N, ∀ n, N ≤ n → f n ∈ vs → q (f n) = y := by
      induction vs with
      | nil => exact ⟨0, by simp⟩
      | cons v vs ih =>
        obtain ⟨N,stable⟩ := ih
        by_cases visited : ∃ i, f i = v
        · obtain ⟨i,e⟩ := visited
          refine ⟨N+i+1, ?_⟩
          intro n hn mem
          rcases List.mem_cons.mp mem with hv | hv
          · have same := e.trans hv.symm
            rw [← same]
            exact loop f ok i n (by omega) same
          · exact stable n (by omega) hv
        · refine ⟨N, ?_⟩
          intro n hn mem
          exact stable n hn ((List.mem_cons.mp mem).resolve_left (fun e => visited ⟨n,e⟩))
    obtain ⟨N,done⟩ := bound_on xs
    exact ⟨N,fun n hn => done n hn (finite f ok n)⟩

end Persistent

#print axioms endpoint
#print axioms finish
#print axioms no_infinite_run
#print axioms constant_iff_unsat
#print axioms ghz_no_table
#print axioms stable_iff

end Endpoint
