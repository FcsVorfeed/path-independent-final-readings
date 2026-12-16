import EdgeLift

/- 三维匹配的五层图。三元组取编号类型 T，两端 X、Y 各有一盏初始灯，
   每个 z 有两个私人中继。以下不把复杂度类的定义或三维匹配的 NP 完全性
   引入 Lean。只研究匹配的存在性和具体匹配器件的可达性。 -/
set_option autoImplicit false
namespace Matching
open EdgeLift Endpoint

variable {A B X Y Z T : Type}

structure Catalogue (A : Type) where
  items : List A
  unique : items.Nodup
  all : ∀ a, a ∈ items

structure Instance (X Y Z T : Type) where
  xs : Catalogue X
  ys : Catalogue Y
  zs : Catalogue Z
  ts : Catalogue T
  sameX : xs.items.length = zs.items.length
  sameY : ys.items.length = zs.items.length
  x : T → X
  y : T → Y
  z : T → Z
  coversX : ∀ a, ∃ t, x t = a
  coversY : ∀ a, ∃ t, y t = a

section Sums

def totalOn : List A → (A → Nat) → Nat
  | [], _ => 0
  | a :: as, f => f a + totalOn as f

private theorem sum_plus (xs : List A) (f g : A → Nat) :
    totalOn xs (fun a => f a + g a) = totalOn xs f + totalOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [totalOn,ih]; omega

private theorem sum_scale (xs : List A) (f : A → Nat) (k : Nat) :
    totalOn xs (fun a => k * f a) = k * totalOn xs f := by
  induction xs with
  | nil => simp [totalOn]
  | cons x xs ih => simp only [totalOn,ih,Nat.mul_add]

private theorem sum_zero (xs : List A) : totalOn xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [totalOn]

private theorem sum_one (xs : List A) : totalOn xs (fun _ => 1) = xs.length := by
  induction xs <;> simp_all [totalOn,Nat.add_comm]

private theorem sum_le (xs : List A) {f g : A → Nat} (le : ∀ x, f x ≤ g x) :
    totalOn xs f ≤ totalOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (le _) ih

private theorem sum_strict (xs : List A) {f g : A → Nat} (le : ∀ x, f x ≤ g x)
    (v : A) (mem : v ∈ xs) (lt : f v < g v) : totalOn xs f < totalOn xs g := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rw [totalOn,totalOn]
    rcases List.mem_cons.mp mem with rfl | tail
    · have := sum_le xs le; omega
    · have := ih tail; have := le x; omega

private theorem saturated (d : Catalogue A) {f g : A → Nat} (le : ∀ x, f x ≤ g x)
    (ge : totalOn d.items g ≤ totalOn d.items f) (v : A) : f v = g v := by
  have h := le v
  exact Nat.le_antisymm h (Nat.le_of_not_gt fun lt =>
    Nat.not_le_of_gt (sum_strict _ le v (d.all v) lt) ge)

private theorem term_le (d : Catalogue A) (f : A → Nat) (v : A) :
    f v ≤ totalOn d.items f := by
  have h (xs : List A) (mem : v ∈ xs) : f v ≤ totalOn xs f := by
    induction xs with
    | nil => simp at mem
    | cons x xs ih =>
      rw [totalOn]
      rcases List.mem_cons.mp mem with rfl | tail
      · omega
      · have := ih tail; omega
  exact h _ (d.all v)

private theorem single [DecidableEq A] (d : Catalogue A) (a : A) (k : Nat) :
    totalOn d.items (fun x => if a = x then k else 0) = k := by
  let p (x : A) := if a = x then k else 0
  have absent (xs : List A) (miss : a ∉ xs) : totalOn xs p = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have ne : a ≠ x := fun h => miss (List.mem_cons.mpr (Or.inl h))
      have rem : a ∉ xs := fun h => miss (List.mem_cons_of_mem x h)
      rw [totalOn,ih rem]
      simp [p,ne]
  have h (xs : List A) (nd : xs.Nodup) (mem : a ∈ xs) : totalOn xs p = k := by
    induction xs with
    | nil => simp at mem
    | cons x xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      rw [totalOn]
      by_cases e : a = x
      · rw [absent xs (by rw [e]; exact fresh)]
        simp [p,e]
      · rw [ih tail ((List.mem_cons.mp mem).resolve_left e)]
        simp [p,e]
  exact h _ d.unique (d.all a)

def bucket [DecidableEq A] (ts : List T) (pi : T → A) (f : T → Nat) (a : A) : Nat :=
  totalOn ts fun t => if pi t = a then f t else 0

private theorem grouped [DecidableEq A] (d : Catalogue A) (ts : List T)
    (pi : T → A) (f : T → Nat) :
    totalOn d.items (bucket ts pi f) = totalOn ts f := by
  induction ts with
  | nil => exact sum_zero _
  | cons t ts ih =>
    have e : bucket (t :: ts) pi f =
        fun a => (if pi t = a then f t else 0) + bucket ts pi f a := rfl
    rw [e,sum_plus,single,ih,totalOn]

private theorem bucket_le [DecidableEq A] (ts : List T) (pi : T → A)
    {f g : T → Nat} (le : ∀ t, f t ≤ g t) (a : A) :
    bucket ts pi f a ≤ bucket ts pi g a := by
  apply sum_le
  intro t
  dsimp
  split
  · exact le t
  · exact Nat.le_refl _

private theorem bucket_scale [DecidableEq A] (ts : List T) (pi : T → A)
    (f : T → Nat) (k : Nat) (a : A) :
    bucket ts pi (fun t => k * f t) a = k * bucket ts pi f a := by
  unfold bucket
  rw [← sum_scale]
  congr 1
  funext t
  split <;> simp

private theorem bucket_term [DecidableEq A] (d : Catalogue T) (pi : T → A)
    (f : T → Nat) (t : T) : f t ≤ bucket d.items pi f (pi t) := by
  have h := term_le d (fun u => if pi u = pi t then f u else 0) t
  simpa only [if_true] using h

def occurrences [DecidableEq A] (ts : List T) (pi : T → A) (a : A) :=
  ts.countP (fun t => decide (pi t = a))

private theorem filter_buckets [DecidableEq A] (ts : List T) (pi : T → A) (p : T → Bool)
    (a : A) :
    occurrences (ts.filter p) pi a = bucket ts pi (fun t => (p t).toNat) a := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have c : bucket (t::ts) pi (fun u => (p u).toNat) a =
      (if pi t = a then (p t).toNat else 0) + bucket ts pi (fun u => (p u).toNat) a := rfl
    rw [c,← ih]
    cases h : p t <;> by_cases eq : pi t = a <;>
      simp [occurrences,h,eq,Nat.add_comm]

end Sums

section Abstract
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- 历史中从每个 x、y、t、z 发出的内边使用总次数。这里保留重数。 -/
structure Counts (Z T : Type) where
  left : T → Nat
  right : T → Nat
  via : T → Nat
  fan : Z → Bool → Nat

structure Budget (I : Instance X Y Z T) (c : Counts Z T) : Prop where
  xLimit : ∀ x, bucket I.ts.items I.x c.left x ≤ 1
  yLimit : ∀ y, bucket I.ts.items I.y c.right y ≤ 1
  supply : ∀ t, c.via t ≤ c.left t + c.right t
  demand : ∀ z, c.fan z false + c.fan z true ≤ bucket I.ts.items I.z c.via z
  even : ∀ t, c.via t % 2 = 0
  odd : ∀ z b, c.fan z b % 2 = 1

/-- 子集以选择位表示。每个坐标值在所选三元组中恰好出现一次。 -/
def Perfect (I : Instance X Y Z T) (p : T → Bool) : Prop :=
  (∀ x, occurrences (I.ts.items.filter p) I.x x = 1) ∧
  (∀ y, occurrences (I.ts.items.filter p) I.y y = 1) ∧
  (∀ z, occurrences (I.ts.items.filter p) I.z z = 1)

def chosen (c : Counts Z T) (t : T) : Bool := decide (c.via t = 2)

/-- 每个被选三元组各用掉一枚 X 和 Y 令牌，每个 z 至少接收一对。
    三类分组的总数相等，由此所有组的上界与下界必须同时取到。 -/
theorem budget_matching (I : Instance X Y Z T) (c : Counts Z T) (h : Budget I c) :
    Perfect I (chosen c) := by
  let m : T → Nat := fun t => (chosen c t).toNat
  have pair (t : T) : m t ≤ c.left t ∧ m t ≤ c.right t ∧ c.via t = 2 * m t := by
    have l := Nat.le_trans (bucket_term I.ts I.x c.left t) (h.xLimit _)
    have r := Nat.le_trans (bucket_term I.ts I.y c.right t) (h.yLimit _)
    have a := h.supply t
    have e := h.even t
    by_cases sel : c.via t = 2 <;> simp [m,chosen,sel] <;> omega
  have upperX (x : X) : bucket I.ts.items I.x m x ≤ 1 :=
    Nat.le_trans (bucket_le _ _ (fun t => (pair t).1) x) (h.xLimit x)
  have upperY (y : Y) : bucket I.ts.items I.y m y ≤ 1 :=
    Nat.le_trans (bucket_le _ _ (fun t => (pair t).2.1) y) (h.yLimit y)
  have lowerZ (z : Z) : 1 ≤ bucket I.ts.items I.z m z := by
    have big := h.demand z
    have a := h.odd z false
    have b := h.odd z true
    have twice : c.via = fun t => 2 * m t := funext fun t => (pair t).2.2
    rw [twice,bucket_scale] at big
    omega
  have ux := sum_le I.xs.items upperX
  have lz := sum_le I.zs.items lowerZ
  rw [grouped,sum_one,I.sameX] at ux
  rw [grouped,sum_one] at lz
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [filter_buckets]
    exact saturated I.xs upperX (by rw [grouped,sum_one,I.sameX]; exact lz) x
  · intro y
    rw [filter_buckets]
    exact saturated I.ys upperY (by rw [grouped,sum_one,I.sameY]; exact lz) y
  · intro z
    rw [filter_buckets]
    exact (saturated I.zs lowerZ (by rw [grouped,sum_one]; exact ux) z).symm

def fromMatching (_I : Instance X Y Z T) (p : T → Bool) : Counts Z T :=
  ⟨fun t => (p t).toNat, fun t => (p t).toNat, fun t => 2 * (p t).toNat, fun _ _ => 1⟩

theorem matching_budget (I : Instance X Y Z T) (p : T → Bool) (h : Perfect I p) :
    Budget I (fromMatching I p) := by
  constructor
  · intro x; exact Nat.le_of_eq ((filter_buckets _ _ _ _).symm.trans (h.1 x))
  · intro y; exact Nat.le_of_eq ((filter_buckets _ _ _ _).symm.trans (h.2.1 y))
  · intro t; simp [fromMatching,Nat.two_mul]
  · intro z; simp only [fromMatching,bucket_scale,← filter_buckets,h.2.2 z]; decide
  · intro t; simp [fromMatching]
  · intro z b; rfl

end Abstract

/- 五层无向简单图。按到 D 的真实距离选方向，不把方向作为外部假设。
   编号 t 的两个入口分别接到 x(t)、y(t)。每个 z 自带私人中继 (z,0)、(z,1)。 -/
inductive Node (X Y Z T : Type) where
  | sx : X → Node X Y Z T
  | sy : Y → Node X Y Z T
  | triple : T → Node X Y Z T
  | collect : Z → Node X Y Z T
  | relay : Z → Bool → Node X Y Z T
  | sink : Node X Y Z T
  deriving DecidableEq

inductive Wire (Z T : Type) where
  | left : T → Wire Z T
  | right : T → Wire Z T
  | via : T → Wire Z T
  | fan : Z → Bool → Wire Z T
  | tail : Z → Bool → Wire Z T
  deriving DecidableEq

section Construction
variable (I : Instance X Y Z T)

def nodes : List (Node X Y Z T) :=
  I.xs.items.map Node.sx ++ I.ys.items.map Node.sy ++ I.ts.items.map Node.triple ++
  I.zs.items.map Node.collect ++ I.zs.items.map (fun z => Node.relay z false) ++
  I.zs.items.map (fun z => Node.relay z true) ++ [.sink]

def wires : List (Wire Z T) :=
  I.ts.items.map Wire.left ++ I.ts.items.map Wire.right ++ I.ts.items.map Wire.via ++
  I.zs.items.map (fun z => Wire.fan z false) ++ I.zs.items.map (fun z => Wire.fan z true) ++
  I.zs.items.map (fun z => Wire.tail z false) ++ I.zs.items.map (fun z => Wire.tail z true)

private theorem nodup_map (f : A → B) (inj : ∀ a b, f a = f b → a = b)
    {xs : List A} (nd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    intro mem
    obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
    exact absent ((inj y x e) ▸ hy)

private theorem nodes_once : (nodes I).Nodup := by
  simp only [nodes,List.nodup_append]
  repeat' first
    | constructor
    | exact nodup_map _ (by simp) I.xs.unique
    | exact nodup_map _ (by simp) I.ys.unique
    | exact nodup_map _ (by simp) I.zs.unique
    | exact nodup_map _ (by simp) I.ts.unique
    | solve | simp
  all_goals
    rintro a x _ y rfl
    cases a <;> simp at x y <;> grind

private theorem wires_once : (wires I).Nodup := by
  simp only [wires,List.nodup_append]
  repeat' first
    | constructor
    | exact nodup_map _ (by simp) I.zs.unique
    | exact nodup_map _ (by simp) I.ts.unique
    | solve | simp
  all_goals
    rintro a x _ y rfl
    cases a <;> simp at x y <;> grind

private theorem nodes_all (v : Node X Y Z T) : v ∈ nodes I := by
  cases v with
  | relay z b => cases b <;> simp [nodes,I.zs.all]
  | _ => simp [nodes,Catalogue.all]

private theorem wires_all (e : Wire Z T) : e ∈ wires I := by
  cases e with
  | fan z b | tail z b => cases b <;> simp [wires,I.zs.all]
  | _ => simp [wires,I.ts.all]

def source : Wire Z T → Node X Y Z T
  | .left t => .sx (I.x t)
  | .right t => .sy (I.y t)
  | .via t => .triple t
  | .fan z _ => .collect z
  | .tail z b => .relay z b

def dest : Wire Z T → Node X Y Z T
  | .left t | .right t => .triple t
  | .via t => .collect (I.z t)
  | .fan z b => .relay z b
  | .tail _ _ => .sink

def level : Node X Y Z T → Nat
  | .sx _ | .sy _ => 4
  | .triple _ => 3
  | .collect _ => 2
  | .relay _ _ => 1
  | .sink => 0

theorem descends (e : Wire Z T) : level (dest I e) + 1 = level (source I e) := by
  cases e <;> rfl

theorem no_parallel (e f : Wire Z T)
    (eq : source I e = source I f) (eq' : dest I e = dest I f) : e = f := by
  cases e <;> cases f <;> simp_all [source,dest]

def graph : Graph (Node X Y Z T) (Wire Z T) where
  vertices := nodes I
  vertices_once := nodes_once I
  vertices_all := nodes_all I
  edges := wires I
  edges_once := wires_once I
  edges_all := wires_all I
  src := source I
  dst := dest I
  distinct := by intro e; cases e <;> simp [source,dest]
  port := .sink

theorem sizes :
    (graph I).vertices.length = 5 * I.zs.items.length + I.ts.items.length + 1 ∧
    (graph I).edges.length = 4 * I.zs.items.length + 3 * I.ts.items.length := by
  change (nodes I).length = _ ∧ (wires I).length = _
  simp only [nodes,wires,List.length_append,List.length_map,List.length_cons,List.length_nil,
    I.sameX,I.sameY]
  omega

private theorem collected (z : Z) : ToPort (graph I) (.collect z) 2 :=
  ToPort.step (e:=.fan z false) (w:=.relay z false) (Or.inl ⟨rfl,rfl⟩)
    (ToPort.step (e:=.tail z false) (w:=.sink) (Or.inl ⟨rfl,rfl⟩) ToPort.done)

private theorem at_triple (t : T) : ToPort (graph I) (.triple t) 3 :=
  ToPort.step (e:=.via t) (w:=.collect (I.z t)) (Or.inl ⟨rfl,rfl⟩) (collected I _)

theorem walk (v : Node X Y Z T) : ToPort (graph I) v (level v) := by
  cases v with
  | sink => exact ToPort.done
  | relay z b =>
    exact ToPort.step (e:=.tail z b) (w:=.sink) (Or.inl ⟨rfl,rfl⟩) ToPort.done
  | collect z => exact collected I z
  | triple t => exact at_triple I t
  | sx x =>
    obtain ⟨t,rfl⟩ := I.coversX x
    exact ToPort.step (e:=.left t) (w:=.triple t) (Or.inl ⟨rfl,rfl⟩) (at_triple I t)
  | sy y =>
    obtain ⟨t,rfl⟩ := I.coversY y
    exact ToPort.step (e:=.right t) (w:=.triple t) (Or.inl ⟨rfl,rfl⟩) (at_triple I t)

theorem connected : Connected (graph I) := fun v => ⟨_, walk I v⟩

private theorem level_le {v : Node X Y Z T} {k : Nat} (h : ToPort (graph I) v k) :
    level v ≤ k := by
  induction h with
  | done => exact Nat.le_refl _
  | @step v w e n link _ ih =>
    have := descends I e
    change (source I e = v ∧ dest I e = w) ∨ (source I e = w ∧ dest I e = v) at link
    rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem exact_level (v : Node X Y Z T) : distance (graph I) (connected I) v = level v :=
  Nat.le_antisymm ((shortest _ _ _).2 _ (walk I v)) (level_le I (shortest _ _ _).1)

theorem orientation {v w : Node X Y Z T} {e : Wire Z T} (link : Joins (graph I) e v w)
    (lt : distance (graph I) (connected I) w < distance (graph I) (connected I) v) :
    source I e = v ∧ dest I e = w := by
  rcases link with yes | ⟨a,b⟩
  · exact yes
  · have h := descends I e
    change source I e = w at a
    change dest I e = v at b
    rw [a,b] at h
    rw [exact_level,exact_level] at lt
    omega

end Construction

def pin (s : Wires (Wire Z T)) : Prop :=
  (∀ t, s.bit (.via t) = false) ∧ (∀ z b, s.bit (.fan z b) = true)

def inputs : Node X Y Z T → Bool
  | .sx _ | .sy _ => true
  | _ => false

def initial : Wires (Wire Z T) := ⟨fun _ => false,false⟩

section Physical
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
variable (I : Instance X Y Z T)

abbrev Lights (s : Wires (Wire Z T)) := (view (graph I) inputs s).bad
abbrev One := Repair (graph I) (connected I) inputs
abbrev Run := Repairs (graph I) (connected I) inputs
abbrev Stop (s : Wires (Wire Z T)) := ¬ ∃ u, One I s u

theorem initial_lights : Lights I initial = inputs := by
  unfold Lights
  rw [view_start _ (connected I)]
  have off (xs : List (Wire Z T)) : xs.filter (fun _ => false) = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  simp [start,initial,negatives,off,wire]

theorem edge_lights (s : Wires (Wire Z T)) (e : Wire Z T) :
    Lights I (edgeFlip e s) =
      Endpoint.flip (dest I e) (Endpoint.flip (source I e) (Lights I s)) := by
  have joined : Joins (graph I) e (source I e) (dest I e) := Or.inl ⟨rfl,rfl⟩
  exact congrArg State.bad (view_edge _ inputs s joined)

theorem allowed {s : Wires (Wire Z T)} (e : Wire Z T)
    (lit : Lights I s (source I e) = true) : One I s (edgeFlip e s) := by
  have joined : Joins (graph I) e (source I e) (dest I e) := Or.inl ⟨rfl,rfl⟩
  refine Repair.inner lit joined ?_
  rw [exact_level,exact_level]
  have := descends I e
  omega

end Physical

section Ledger
variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
variable (I : Instance X Y Z T)

private def wireCatalogue : Catalogue (Wire Z T) := ⟨wires I,wires_once I,wires_all I⟩

private def inc [DecidableEq A] (f : A → Nat) (a : A) :=
  fun b => f b + if a = b then 1 else 0

private theorem increment [DecidableEq A] [DecidableEq B]
    (d : Catalogue A) (pi : A → B) (k : A → Nat) (a : A) (v : B) :
    bucket d.items pi (inc k a) v =
      bucket d.items pi k v + if pi a = v then 1 else 0 := by
  have eq : (fun b => if pi b = v then inc k a b else 0) =
      fun b => (if pi b = v then k b else 0) +
        (if a = b then (if pi a = v then 1 else 0) else 0) := by
    funext b
    by_cases same : a = b <;> simp [inc,same] <;> split <;> rfl
  unfold bucket
  rw [eq,sum_plus,single]

def outflow (k : Wire Z T → Nat) (v : Node X Y Z T) :=
  bucket (wireCatalogue I).items (source I) k v

def inflow (k : Wire Z T → Nat) (v : Node X Y Z T) :=
  bucket (wireCatalogue I).items (dest I) k v

/-- 实际运行的逐线计数。每个非出口节点发出的令牌数和仍亮的灯数
    不超过最初的灯数加收到的令牌数。相消只会造成损失。 -/
structure Ledger (s : Wires (Wire Z T)) (k : Wire Z T → Nat) : Prop where
  parity : ∀ e, (s.bit e).toNat = k e % 2
  le : ∀ v, v ≠ .sink →
    (Lights I s v).toNat + outflow I k v ≤ (inputs v).toNat + inflow I k v

omit [DecidableEq T] in
private theorem zero_bucket [DecidableEq A] (ts : List T) (pi : T → A) (a : A) :
    bucket ts pi (fun _ => 0) a = 0 := by simp [bucket,sum_zero]

private theorem ledger_initial : Ledger I initial (fun _ => 0) := by
  constructor
  · intro e; rfl
  · intro v _
    rw [initial_lights,outflow,inflow,zero_bucket,zero_bucket]
    exact Nat.le_refl _

private theorem ledger_edge {s : Wires (Wire Z T)} {k : Wire Z T → Nat}
    (h : Ledger I s k) (e : Wire Z T) (lit : Lights I s (source I e) = true) :
    Ledger I (edgeFlip e s) (inc k e) := by
  constructor
  · intro j
    have current := h.parity j
    by_cases same : e = j
    · subst j
      cases b : s.bit e <;> simp [b,edgeFlip,Endpoint.flip,inc] at current ⊢ <;> omega
    · simpa [edgeFlip,Endpoint.flip,inc,same,Ne.symm same] using current
  · intro v ne
    have current := h.le v ne
    unfold outflow inflow at current ⊢
    rw [increment,increment,edge_lights]
    by_cases fromHere : source I e = v
    · subst v
      have diff : source I e ≠ dest I e := (graph I).distinct e
      simp only [Endpoint.flip,if_true,if_neg diff,if_neg (Ne.symm diff),lit,
        Bool.not_true,Bool.toNat_true,Bool.toNat_false] at current ⊢
      omega
    · by_cases toHere : dest I e = v
      · subst v
        simp only [Endpoint.flip,if_true,if_neg fromHere,if_neg (Ne.symm fromHere)]
        cases val : Lights I s (dest I e) <;> simp [val] at current ⊢ <;> omega
      · simpa [Endpoint.flip,fromHere,toHere,Ne.symm fromHere,Ne.symm toHere] using current

private theorem ledger_step {s t : Wires (Wire Z T)} {k : Wire Z T → Nat}
    (h : Ledger I s k) (r : One I s t) : ∃ k', Ledger I t k' := by
  cases r with
  | @inner e v w lit joined toward =>
    have eq := (orientation I joined toward).1
    exact ⟨_,ledger_edge I h e (by rw [eq]; exact lit)⟩
  | emit _ =>
    refine ⟨k,h.parity,?_⟩
    intro v ne
    unfold Lights
    rw [view_output]
    change (Endpoint.flip Node.sink (Lights I s) v).toNat + _ ≤ _
    rw [Endpoint.flip,if_neg ne]
    exact h.le v ne

private theorem ledger_run {s t : Wires (Wire Z T)} {n : Nat}
    (r : Run I n s t) (h : ∃ k, Ledger I s k) : ∃ k, Ledger I t k := by
  induction r with
  | nil => exact h
  | cons m _ ih =>
    obtain ⟨k,record⟩ := h
    exact ih (ledger_step I record m)

theorem ledger {t : Wires (Wire Z T)} {n : Nat} (r : Run I n initial t) :
    ∃ k, Ledger I t k := ledger_run I r ⟨_,ledger_initial I⟩

end Ledger

section Forward

private theorem sum_append (xs ys : List A) (f : A → Nat) :
    totalOn (xs ++ ys) f = totalOn xs f + totalOn ys f := by
  induction xs with
  | nil => simp [totalOn]
  | cons x xs ih => simp [totalOn,ih,Nat.add_assoc]

private theorem sum_map (xs : List A) (f : A → B) (g : B → Nat) :
    totalOn (xs.map f) g = totalOn xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [totalOn,ih]

private theorem isolated [DecidableEq A] (d : Catalogue A) (f : A → Nat) (a : A) :
    totalOn d.items (fun v => if v = a then f v else 0) = f a := by
  have eq : (fun v => if v = a then f v else 0) =
      (fun v => if a = v then f a else 0) := by
    funext v
    by_cases same : v = a
    · simp [same]
    · simp [same,Ne.symm same]
  rw [eq,single]

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
variable (I : Instance X Y Z T)

def usage (k : Wire Z T → Nat) : Counts Z T :=
  ⟨fun t => k (.left t),fun t => k (.right t),fun t => k (.via t),
    fun z b => k (.fan z b)⟩

private theorem x_identity (k : Wire Z T → Nat) (x : X) :
    outflow I k (.sx x) = bucket I.ts.items I.x (usage k).left x ∧
    inflow I k (.sx x) = 0 := by
  simp [outflow,inflow,wireCatalogue,wires,bucket,sum_append,sum_map,source,dest,sum_zero,usage]

private theorem y_identity (k : Wire Z T → Nat) (y : Y) :
    outflow I k (.sy y) = bucket I.ts.items I.y (usage k).right y ∧
    inflow I k (.sy y) = 0 := by
  simp [outflow,inflow,wireCatalogue,wires,bucket,sum_append,sum_map,source,dest,sum_zero,usage]

private theorem trip_identity (k : Wire Z T → Nat) (t : T) :
    outflow I k (.triple t) = (usage k).via t ∧
    inflow I k (.triple t) = (usage k).left t + (usage k).right t := by
  simp [outflow,inflow,wireCatalogue,wires,bucket,sum_append,sum_map,source,dest,sum_zero,
    usage,isolated]

private theorem collect_identity (k : Wire Z T → Nat) (z : Z) :
    outflow I k (.collect z) = (usage k).fan z false + (usage k).fan z true ∧
    inflow I k (.collect z) = bucket I.ts.items I.z (usage k).via z := by
  simp [outflow,inflow,wireCatalogue,wires,bucket,sum_append,sum_map,source,dest,sum_zero,
    usage,isolated]

theorem pinned_budget {s : Wires (Wire Z T)} (k : Wire Z T → Nat)
    (h : Ledger I s k) (p : pin s) : Budget I (usage k) := by
  constructor
  · intro x
    have bound := h.le (.sx x) (by simp)
    rw [(x_identity I k x).1,(x_identity I k x).2] at bound
    simp only [inputs,Bool.toNat_true] at bound
    omega
  · intro y
    have bound := h.le (.sy y) (by simp)
    rw [(y_identity I k y).1,(y_identity I k y).2] at bound
    simp only [inputs,Bool.toNat_true] at bound
    omega
  · intro t
    have bound := h.le (.triple t) (by simp)
    rw [(trip_identity I k t).1,(trip_identity I k t).2] at bound
    simp only [inputs,Bool.toNat_false] at bound
    omega
  · intro z
    have bound := h.le (.collect z) (by simp)
    rw [(collect_identity I k z).1,(collect_identity I k z).2] at bound
    simp only [inputs,Bool.toNat_false] at bound
    omega
  · intro t
    have eq := h.parity (.via t)
    rw [p.1 t,Bool.toNat_false] at eq
    exact eq.symm
  · intro z b
    have eq := h.parity (.fan z b)
    rw [p.2 z b,Bool.toNat_true] at eq
    exact eq.symm

/-- 即使只是在某一中间时刻满足这些钉住的符号，也已经能提取匹配。 -/
theorem necessary {s : Wires (Wire Z T)} {n : Nat}
    (r : Run I n initial s) (h : pin s) : ∃ p, Perfect I p := by
  obtain ⟨k,status⟩ := ledger I r
  exact ⟨_,budget_matching I _ (pinned_budget I k status h)⟩

end Forward

/- 充分方向直接构造一条实际的 8q 步轨迹。每选中一个 t，先让 x 端沿
   t、z 和私人中继 0 把灯送到 D，再让 y 端沿中继 1 送到 D 相消。 -/
section Pair

private theorem cancel_flips [DecidableEq A] (a : A) (d : A → Bool) :
    Endpoint.flip a (Endpoint.flip a d) = d := by
  funext x
  by_cases same : x = a <;> simp [Endpoint.flip,same]

private theorem commute_flips [DecidableEq A] (a b : A) (d : A → Bool) :
    Endpoint.flip a (Endpoint.flip b d) = Endpoint.flip b (Endpoint.flip a d) := by
  funext x
  simp only [Endpoint.flip]
  split <;> split <;> rfl

def entry (t : T) : Bool → Wire Z T
  | false => .left t
  | true => .right t

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
variable (I : Instance X Y Z T)

private theorem append {s u w : Wires (Wire Z T)} {a b : Nat}
    (r : Run I a s u) (h : Run I b u w) : Run I (b+a) s w := by
  induction r with
  | nil => exact h
  | cons m _ ih => exact Repairs.cons m (ih h)

def pulse (s : Wires (Wire Z T)) (t : T) (b : Bool) :=
  edgeFlip (.tail (I.z t) b)
    (edgeFlip (.fan (I.z t) b) (edgeFlip (.via t) (edgeFlip (entry t b) s)))

def pair (s : Wires (Wire Z T)) (t : T) := pulse I (pulse I s t false) t true

private theorem pulse_run (s : Wires (Wire Z T)) (t : T) (b : Bool)
    (lit : Lights I s (source I (entry t b)) = true)
    (d1 : Lights I s (.triple t) = false)
    (d2 : Lights I s (.collect (I.z t)) = false)
    (d3 : Lights I s (.relay (I.z t) b) = false) :
    Run I 4 s (pulse I s t b) := by
  let s1 := edgeFlip (entry t b) s
  let s2 := edgeFlip (Wire.via t) s1
  let s3 := edgeFlip (Wire.fan (I.z t) b) s2
  have a := allowed I (entry t b) lit
  have b1 : Lights I s1 (source I (.via t)) = true := by
    unfold s1
    rw [edge_lights]
    cases b <;> simp [Endpoint.flip,entry,dest,source,d1]
  have b2 : Lights I s2 (source I (.fan (I.z t) b)) = true := by
    unfold s2 s1
    rw [edge_lights,edge_lights]
    cases b <;> simp [Endpoint.flip,entry,dest,source,d2]
  have b3 : Lights I s3 (source I (.tail (I.z t) b)) = true := by
    unfold s3 s2 s1
    rw [edge_lights,edge_lights,edge_lights]
    cases b <;> simp [Endpoint.flip,entry,dest,source,d3]
  exact Repairs.cons a (Repairs.cons (allowed I _ b1)
    (Repairs.cons (allowed I _ b2) (Repairs.cons (allowed I _ b3) (Repairs.nil _))))

private theorem pulse_lights (s : Wires (Wire Z T)) (t : T) (b : Bool) :
    Lights I (pulse I s t b) =
      Endpoint.flip .sink (Endpoint.flip (source I (entry t b)) (Lights I s)) := by
  unfold pulse
  rw [edge_lights,edge_lights,edge_lights,edge_lights]
  cases b <;> simp only [entry,source,dest,cancel_flips]

theorem pair_lights (s : Wires (Wire Z T)) (t : T) :
    Lights I (pair I s t) =
      Endpoint.flip (.sy (I.y t)) (Endpoint.flip (.sx (I.x t)) (Lights I s)) := by
  rw [pair,pulse_lights,pulse_lights]
  rw [commute_flips Node.sink,cancel_flips]
  rfl

theorem pair_run (s : Wires (Wire Z T)) (t : T)
    (x : Lights I s (.sx (I.x t)) = true)
    (y : Lights I s (.sy (I.y t)) = true)
    (d1 : Lights I s (.triple t) = false)
    (d2 : Lights I s (.collect (I.z t)) = false)
    (d3 : ∀ b, Lights I s (.relay (I.z t) b) = false) :
    Run I 8 s (pair I s t) := by
  have a := pulse_run I s t false x d1 d2 (d3 _)
  have b : Run I 4 (pulse I s t false) (pair I s t) := by
    apply pulse_run <;> rw [pulse_lights] <;>
      simp [Endpoint.flip,entry,source,y,d1,d2,d3]
  exact append I a b

omit [DecidableEq X] [DecidableEq Y] in
theorem pair_via (s : Wires (Wire Z T)) (t u : T) :
    (pair I s t).bit (.via u) = s.bit (.via u) := by
  by_cases same : u = t <;> simp [pair,pulse,entry,edgeFlip,Endpoint.flip,same]

omit [DecidableEq X] [DecidableEq Y] in
theorem pair_fan (s : Wires (Wire Z T)) (t : T) (z : Z) (b : Bool) :
    (pair I s t).bit (.fan z b) =
      if I.z t = z then !(s.bit (.fan z b)) else s.bit (.fan z b) := by
  cases b <;> by_cases same : z = I.z t
  all_goals first
    | subst z; simp [pair,pulse,entry,edgeFlip,Endpoint.flip]
    | simp [pair,pulse,entry,edgeFlip,Endpoint.flip,same,Ne.symm same]

end Pair

section Sufficiency

private theorem occurrence_cons [DecidableEq A] (ts : List T) (pi : T → A) (a : A) (t : T) :
    occurrences (t::ts) pi a = occurrences ts pi a + (if pi t = a then 1 else 0) := by
  simp [occurrences,List.countP_cons]

private theorem occurrence_bucket [DecidableEq A] (ts : List T) (pi : T → A) :
    occurrences ts pi = bucket ts pi (fun _ => 1) := by
  funext a
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [occurrence_cons,ih,Nat.add_comm]
    rfl

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
variable (I : Instance X Y Z T)

theorem perfect_size (p : T → Bool) (h : Perfect I p) :
    (I.ts.items.filter p).length = I.zs.items.length := by
  have eq := grouped I.zs (I.ts.items.filter p) I.z (fun _ => 1)
  have ones : occurrences (I.ts.items.filter p) I.z = fun _ => 1 := funext h.2.2
  rw [← occurrence_bucket,ones,sum_one,sum_one] at eq
  exact eq.symm

variable [DecidableEq T]

/-- 剩余工作用尚未处理的三元组列表表示。
    x、y 处的灯与待处理次数一致；z 处的两条指定线记录是否已处理。
    其余顶点无灯，D 的出口从未翻动。 -/
private structure Pending (s : Wires (Wire Z T)) (ts : List T) : Prop where
  x : ∀ x, (Lights I s (.sx x)).toNat = occurrences ts I.x x
  y : ∀ y, (Lights I s (.sy y)).toNat = occurrences ts I.y y
  z : ∀ z b, (s.bit (.fan z b)).toNat + occurrences ts I.z z = 1
  quietT : ∀ t, Lights I s (.triple t) = false
  quietZ : ∀ z, Lights I s (.collect z) = false
  quietR : ∀ z b, Lights I s (.relay z b) = false
  quietD : Lights I s .sink = false
  via : ∀ t, s.bit (.via t) = false
  output : s.output = false

private theorem begin_pairs (p : T → Bool) (h : Perfect I p) :
    Pending I initial (I.ts.items.filter p) := by
  constructor
  · intro x; rw [initial_lights,h.1]; rfl
  · intro y; rw [initial_lights,h.2.1]; rfl
  · intro z b; rw [h.2.2]; rfl
  · intro t; rw [initial_lights]; rfl
  · intro z; rw [initial_lights]; rfl
  · intro z b; rw [initial_lights]; rfl
  · rw [initial_lights]; rfl
  · intro t; rfl
  · rfl

private theorem advance {s : Wires (Wire Z T)} {t : T} {ts : List T}
    (h : Pending I s (t::ts)) :
    Run I 8 s (pair I s t) ∧ Pending I (pair I s t) ts := by
  have lx : Lights I s (.sx (I.x t)) = true := by
    have old := h.x (I.x t)
    rw [occurrence_cons,if_pos rfl] at old
    cases val : Lights I s (.sx (I.x t)) <;> simp [val] at old ⊢
  have ly : Lights I s (.sy (I.y t)) = true := by
    have old := h.y (I.y t)
    rw [occurrence_cons,if_pos rfl] at old
    cases val : Lights I s (.sy (I.y t)) <;> simp [val] at old ⊢
  refine ⟨pair_run I s t lx ly (h.quietT _) (h.quietZ _) (h.quietR _),?_⟩
  constructor
  · intro x
    have old := h.x x
    rw [occurrence_cons] at old
    rw [pair_lights]
    by_cases same : I.x t = x
    · subst x; simp [lx] at old; simp [Endpoint.flip,lx,old]
    · rw [if_neg same,Nat.add_zero] at old
      simpa [Endpoint.flip,Ne.symm same] using old
  · intro y
    have old := h.y y
    rw [occurrence_cons] at old
    rw [pair_lights]
    by_cases same : I.y t = y
    · subst y; simp [ly] at old; simp [Endpoint.flip,ly,old]
    · rw [if_neg same,Nat.add_zero] at old
      simpa [Endpoint.flip,Ne.symm same] using old
  · intro z b
    have old := h.z z b
    rw [occurrence_cons] at old
    rw [pair_fan]
    by_cases same : I.z t = z
    · rw [if_pos same] at old ⊢
      cases val : s.bit (.fan z b) <;> simp [val] at old ⊢ <;> omega
    · simpa [same] using old
  · intro u; rw [pair_lights]; simp [Endpoint.flip,h.quietT]
  · intro z; rw [pair_lights]; simp [Endpoint.flip,h.quietZ]
  · intro z b; rw [pair_lights]; simp [Endpoint.flip,h.quietR]
  · rw [pair_lights]; simp [Endpoint.flip,h.quietD]
  · intro u; rw [pair_via,h.via]
  · exact h.output

private theorem all_pairs (ts : List T) (s : Wires (Wire Z T)) (h : Pending I s ts) :
    ∃ f, Run I (8*ts.length) s f ∧ Stop I f ∧ pin f ∧ f.output = false := by
  induction ts generalizing s with
  | nil =>
    have off : ∀ v, Lights I s v = false := by
      intro v
      cases v with
      | sx x => simpa [occurrences] using h.x x
      | sy y => simpa [occurrences] using h.y y
      | triple t => exact h.quietT t
      | collect z => exact h.quietZ z
      | relay z b => exact h.quietR z b
      | sink => exact h.quietD
    have stop : Stop I s := stop_iff.mpr ((halt_iff _ _).mpr off)
    refine ⟨s,Repairs.nil _,stop,⟨h.via,?_⟩,h.output⟩
    intro z b
    simpa [occurrences] using h.z z b
  | cons t ts ih =>
    obtain ⟨first,next⟩ := advance I h
    obtain ⟨f,rest,done,pinned,out⟩ := ih _ next
    rw [List.length_cons,Nat.mul_add,Nat.mul_one]
    exact ⟨f,append I first rest,done,pinned,out⟩

/-- 有完美匹配时，存在恰好 8q 步的停机轨迹，满足全部钉线且出口为正。 -/
theorem sufficient {p : T → Bool} (h : Perfect I p) :
    ∃ f, Run I (8*I.zs.items.length) initial f ∧ Stop I f ∧ pin f ∧ f.output = false := by
  rw [← perfect_size I p h]
  exact all_pairs I _ initial (begin_pairs I p h)

theorem partial_prefix_iff :
    (∃ n f, Run I n initial f ∧ pin f) ↔ ∃ p, Perfect I p := by
  constructor
  · rintro ⟨_,_,r,yes⟩
    exact necessary I r yes
  · rintro ⟨p,h⟩
    obtain ⟨f,r,_,yes,_⟩ := sufficient I h
    exact ⟨_,f,r,yes⟩

theorem partial_terminal_iff :
    (∃ n f, Run I n initial f ∧ Stop I f ∧ pin f) ↔ ∃ p, Perfect I p := by
  constructor
  · rintro ⟨_,_,r,_,yes⟩
    exact necessary I r yes
  · rintro ⟨p,h⟩
    obtain ⟨f,r,done,yes,_⟩ := sufficient I h
    exact ⟨_,f,r,done,yes⟩

end Sufficiency

#print axioms budget_matching
#print axioms matching_budget
#print axioms sizes
#print axioms exact_level
#print axioms necessary
#print axioms sufficient
#print axioms partial_prefix_iff
#print axioms partial_terminal_iff

end Matching
