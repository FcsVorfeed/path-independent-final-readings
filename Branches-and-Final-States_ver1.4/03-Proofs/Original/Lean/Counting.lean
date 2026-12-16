import EdgeLift

/- 固定边界时内边配置的精确计数。使用 Lean 4.27.0 标准库。
   这里给出分组计数法。临时增加一条出口，所有要求的节点奇偶向量
   均可实现。按向量分类，异或平移使各类等大。最后将临时出口固定为正。
   计数对象是所有静态合法配置，并不声称从指定初态能修正到其中任意一个。 -/
set_option autoImplicit false
namespace Counting
open EdgeLift Endpoint

variable {V E X Y : Type}

section Enumeration

private theorem nodup_map (f : X → Y) (inj : ∀ a b, f a = f b → a = b)
    {xs : List X} (nd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    intro mem
    obtain ⟨y,hy,e⟩ := List.mem_map.mp mem
    exact absent ((inj y x e) ▸ hy)

private theorem perm_by_membership {xs ys : List X} (dx : xs.Nodup) (dy : ys.Nodup)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.refl _
    | cons y ys => have := same y; simp at this
  | cons x xs ih =>
    have mem := (same x).mp (List.mem_cons_self ..)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp dx
    have rest : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := by
      intro a
      rw [dy.mem_erase_iff, ← same a, List.mem_cons]
      by_cases eq : a = x
      · subst a; simp [fresh]
      · simp [eq]
    exact (List.Perm.cons x (ih tail (dy.erase x) rest)).trans
      (List.perm_cons_erase mem).symm

def assignments [DecidableEq X] : List X → List (X → Bool)
  | [] => [fun _ => false]
  | x :: xs => assignments xs ++ (assignments xs).map (Endpoint.flip x)

theorem assignments_length [DecidableEq X] (xs : List X) :
    (assignments xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [assignments]
  | cons x xs ih =>
    rw [assignments, List.length_append, List.length_map, ih, List.length_cons, Nat.pow_succ]
    omega

private theorem flip_flip [DecidableEq X] (x : X) (b : X → Bool) :
    Endpoint.flip x (Endpoint.flip x b) = b := by
  funext y
  by_cases yes : y = x <;> simp [Endpoint.flip,yes]

private theorem supported [DecidableEq X] (xs : List X) (b : X → Bool) :
    b ∈ assignments xs ↔ ∀ x, x ∉ xs → b x = false := by
  induction xs generalizing b with
  | nil =>
    simp only [assignments,List.mem_singleton,List.not_mem_nil,not_false_eq_true,true_implies]
    exact ⟨fun h x => congrFun h x, fun h => funext h⟩
  | cons x xs ih =>
    rw [assignments,List.mem_append,List.mem_map]
    constructor
    · intro mem y hy
      have missing : y ∉ xs := fun hh => hy (List.mem_cons_of_mem x hh)
      have ne : y ≠ x := fun hh => hy (List.mem_cons.mpr (Or.inl hh))
      rcases mem with h | ⟨a,ha,rfl⟩
      · exact (ih b).mp h y missing
      · simp [Endpoint.flip,ne,(ih a).mp ha y missing]
    · intro off
      by_cases yes : b x = true
      · right
        refine ⟨Endpoint.flip x b,(ih _).mpr ?_,flip_flip x b⟩
        intro y hy
        by_cases same : y = x
        · simp [Endpoint.flip,same,yes]
        · simpa [Endpoint.flip,same] using off y (by simp [hy,same])
      · left
        apply (ih _).mpr
        intro y hy
        by_cases same : y = x
        · subst y; exact Bool.eq_false_iff.mpr yes
        · exact off y (by simp [hy,same])

theorem assignments_cover [DecidableEq X] {xs : List X} (covers : ∀ x, x ∈ xs) (b : X → Bool) :
    b ∈ assignments xs :=
  (supported xs b).mpr fun x absent => False.elim (absent (covers x))

theorem assignments_unique [DecidableEq X] {xs : List X} (nd : xs.Nodup) :
    (assignments xs).Nodup := by
  induction xs with
  | nil => simp [assignments]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have inj : ∀ a b, Endpoint.flip x a = Endpoint.flip x b → a = b := by
      intro a b eq
      simpa only [flip_flip] using congrArg (Endpoint.flip x) eq
    rw [assignments,List.nodup_append]
    refine ⟨ih tail,nodup_map _ inj (ih tail),?_⟩
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    intro eq
    have p := (supported xs a).mp ha x fresh
    have q := (supported xs c).mp hc x fresh
    rw [eq] at p
    simp [Endpoint.flip,q] at p

def allWires [DecidableEq E] (g : Graph V E) : List (Wires E) :=
  (assignments g.edges).map (fun b => ⟨b,false⟩) ++
    (assignments g.edges).map (fun b => ⟨b,true⟩)

theorem allWires_length [DecidableEq E] (g : Graph V E) :
    (allWires g).length = 2 ^ (g.edges.length + 1) := by
  simp only [allWires,List.length_append,List.length_map,assignments_length,Nat.pow_succ]
  omega

theorem allWires_cover [DecidableEq E] (g : Graph V E) (s : Wires E) :
    s ∈ allWires g := by
  rcases s with ⟨b,o⟩
  have mem := assignments_cover g.edges_all b
  cases o <;> simp [allWires,mem]

theorem allWires_unique [DecidableEq E] (g : Graph V E) : (allWires g).Nodup := by
  have nd := assignments_unique g.edges_once
  rw [allWires,List.nodup_append]
  refine ⟨nodup_map _ ?_ nd,nodup_map _ ?_ nd,?_⟩
  · intro a b e; exact congrArg Wires.bit e
  · intro a b e; exact congrArg Wires.bit e
  · intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    simp

end Enumeration

/- 计数引理。按 f 的值划分 xs，若每个值恰好出现 k 次，
   则总配置数 = 值的个数 × k。全体配置上的对合可证两个类等大。 -/
section Partition

def multiplicity [DecidableEq Y] (xs : List X) (f : X → Y) (y : Y) : Nat :=
  xs.countP fun x => decide (y = f x)

private def totalOn : List Y → (Y → Nat) → Nat
  | [],_ => 0
  | y :: ys,k => k y + totalOn ys k

private theorem bump [DecidableEq Y] (ys : List Y) (t : Y) (k : Y → Nat) :
    totalOn ys (fun y => k y + (if y = t then 1 else 0)) = totalOn ys k + ys.count t := by
  induction ys with
  | nil => simp [totalOn]
  | cons y ys ih =>
    simp only [totalOn,ih,List.count_cons,beq_iff_eq]
    omega

private theorem partition [DecidableEq Y]
    (xs : List X) {ys : List Y} (nd : ys.Nodup) (all : ∀ y, y ∈ ys) (f : X → Y) :
    totalOn ys (multiplicity xs f) = xs.length := by
  induction xs with
  | nil =>
    have z (zs : List Y) : totalOn zs (multiplicity ([] : List X) f) = 0 := by
      induction zs with
      | nil => rfl
      | cons y zs ih => rw [totalOn,ih]; rfl
    exact z ys
  | cons x xs ih =>
    have h : multiplicity (x :: xs) f =
        fun y => multiplicity xs f y + (if y = f x then 1 else 0) := by
      funext y
      simp [multiplicity,List.countP_cons]
    rw [h,bump,ih,nd.count,if_pos (all _)]
    rfl

theorem uniform_partition [DecidableEq Y]
    (xs : List X) {ys : List Y} (nd : ys.Nodup) (all : ∀ y, y ∈ ys)
    (f : X → Y) (k : Nat) (equal : ∀ y, multiplicity xs f y = k) :
    xs.length = ys.length * k := by
  have h (zs : List Y) : totalOn zs (multiplicity xs f) = zs.length * k := by
    induction zs with
    | nil => simp [totalOn]
    | cons z zs ih => rw [totalOn,equal,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  exact (partition xs nd all f).symm.trans (h ys)

theorem equal_via [DecidableEq Y] {xs : List X} (nd : xs.Nodup) (all : ∀ z, z ∈ xs)
    (f : X → Y) (x y : Y) (move : X → X) (twice : ∀ a, move (move a) = a)
    (swap : ∀ a, y = f (move a) ↔ x = f a) :
    multiplicity xs f x = multiplicity xs f y := by
  have inj : ∀ a b, move a = move b → a = b := by
    intro a b h
    simpa only [twice] using congrArg move h
  have perm : (xs.map move).Perm xs := by
    refine perm_by_membership (nodup_map _ inj nd) nd ?_
    intro z
    exact ⟨fun _ => all z,fun _ => List.mem_map.mpr ⟨move z,all _,twice z⟩⟩
  unfold multiplicity
  rw [← List.Perm.countP_eq (fun a => decide (y = f a)) perm,List.countP_map]
  exact List.countP_congr fun a _ => by simp [swap a]

end Partition

/- 数学模型。syndrome 包括每条编号内边贡献两端、出口贡献一端。
   输入只是指定要实现的向量。平移由逐边异或实现。 -/
section Linear

variable [DecidableEq V] (g : Graph V E)

def syndrome (s : Wires E) (v : V) : Bool :=
  parity g.edges (term g s.bit v) ^^ (if v = g.port then s.output else false)

private theorem cancel (x y : Bool) : (x ^^ y) = false ↔ y = x := by
  cases x <;> cases y <;> decide

theorem balanced_iff (input : V → Bool) (s : Wires E) :
    (∀ v, (view g input s).bad v = false) ↔ syndrome g s = input := by
  simp only [view,Bool.xor_assoc,cancel,funext_iff,syndrome]

def translate (a b : Wires E) : Wires E :=
  ⟨fun e => a.bit e ^^ b.bit e, a.output ^^ b.output⟩

theorem twice (a b : Wires E) : translate a (translate a b) = b := by
  rcases b with ⟨bb,o⟩
  simp [translate]

private theorem exchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  rw [Bool.xor_assoc,Bool.xor_left_comm b c,Bool.xor_assoc]

private theorem add_parity (es : List E) (a b : Wires E) (v : V) :
    parity es (term g (translate a b).bit v) =
      (parity es (term g a.bit v) ^^ parity es (term g b.bit v)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have t : term g (translate a b).bit v e = (term g a.bit v e ^^ term g b.bit v e) := by
      by_cases hit : v = g.src e ∨ v = g.dst e
      · simp only [term,if_pos hit,translate]
      · simp only [term,if_neg hit,Bool.xor_false]
    simp only [parity,t,ih]
    exact exchange _ _ _ _

theorem add_syndrome (a b : Wires E) (v : V) :
    syndrome g (translate a b) v = (syndrome g a v ^^ syndrome g b v) := by
  unfold syndrome
  rw [add_parity]
  by_cases hit : v = g.port
  · simp only [if_pos hit,translate]
    exact exchange _ _ _ _
  · simp [hit]

variable [DecidableEq E]

/-- 连通性在这里保证每个向量均能实现。也可由生成树构造一个代表。 -/
theorem realizable (hc : Connected g) (b : V → Bool) : ∃ s, syndrome g s = b := by
  obtain ⟨_,s,_,stop⟩ := can_finish g hc b ⟨fun _ => false,false⟩
  exact ⟨s,(balanced_iff g b s).mp ((halt_iff _ _).mp (stop_iff.mp stop))⟩

theorem same_size [DecidableEq (V → Bool)] (hc : Connected g) (x y : V → Bool) :
    multiplicity (allWires g) (syndrome g) x = multiplicity (allWires g) (syndrome g) y := by
  obtain ⟨a,h⟩ := realizable g hc (fun v => x v ^^ y v)
  apply equal_via (allWires_unique g) (allWires_cover g) _ _ _ (translate a) (twice a)
  intro s
  have pointwise (v : V) : y v = syndrome g (translate a s) v ↔ x v = syndrome g s v := by
    simp only [add_syndrome,h]
    cases x v <;> cases y v <;> cases syndrome g s v <;> decide
  simp only [funext_iff,pointwise]

end Linear

section Count

private theorem power_factor {n d k : Nat} (eq : 2^d = 2^n * k) :
    n ≤ d ∧ k = 2^(d-n) := by
  have hk : k ≠ 0 := by
    intro z
    rw [z,Nat.mul_zero] at eq
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) eq
  have smaller : n ≤ d := by
    have p := Nat.mul_le_mul_left (2^n) (Nat.pos_of_ne_zero hk)
    rw [Nat.mul_one,← eq] at p
    exact Nat.le_of_not_gt fun bigger =>
      (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) bigger)) p
  refine ⟨smaller,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n:=n)) ?_⟩
  rw [← eq, ← Nat.pow_add, Nat.add_sub_of_le smaller]

variable [DecidableEq V] [DecidableEq E] (g : Graph V E)

theorem fiber_size [DecidableEq (V → Bool)] (hc : Connected g) (b : V → Bool) :
    g.vertices.length ≤ g.edges.length + 1 ∧
    multiplicity (allWires g) (syndrome g) b = 2^(g.edges.length + 1 - g.vertices.length) := by
  have eq := uniform_partition (allWires g) (assignments_unique g.vertices_once)
    (assignments_cover g.vertices_all) (syndrome g) (multiplicity (allWires g) (syndrome g) b)
    (fun y => same_size g hc y b)
  rw [allWires_length,assignments_length] at eq
  exact power_factor eq

def fits (b : V → Bool) (s : Wires E) : Bool :=
  g.vertices.all fun v => !(view g b s).bad v

omit [DecidableEq E] in
theorem fits_iff (b : V → Bool) (s : Wires E) :
    fits g b s = true ↔ syndrome g s = b := by
  rw [← balanced_iff, fits, List.all_eq_true]
  simp [g.vertices_all]

theorem fits_output (hc : Connected g) (b : V → Bool) (s : Wires E)
    (yes : fits g b s = true) : s.output = parity g.vertices b := by
  have dark := (balanced_iff g b s).mpr ((fits_iff g b s).mp yes)
  have stop := (halt_iff (machine g hc) (view g b s)).mpr dark
  exact (edge_endpoint (Repairs.nil s) (stop_iff.mpr stop)).2

def constrained (b : V → Bool) (out : Bool) : Nat :=
  (assignments g.edges).countP (fun f => fits g b ⟨f,out⟩)

theorem incompatible (hc : Connected g) (b : V → Bool) (out : Bool)
    (wrong : out ≠ parity g.vertices b) : constrained g b out = 0 := by
  apply List.countP_eq_zero.mpr
  intro f _ yes
  exact wrong (fits_output g hc b ⟨f,out⟩ yes)

theorem both_outputs (hc : Connected g) (b : V → Bool) :
    constrained g b false + constrained g b true = 2^(g.edges.length + 1 - g.vertices.length) := by
  classical
  have size := (fiber_size g hc b).2
  rw [← size,multiplicity,allWires,List.countP_append,List.countP_map,List.countP_map]
  unfold constrained
  congr 1 <;> apply List.countP_congr <;> intro f _ <;>
    simp only [Function.comp_apply,decide_eq_true_eq,fits_iff] <;> exact eq_comm

/-- 把某一根单独的出口线固定后，其余边的配置数。 -/
theorem fixed_output_count (hc : Connected g) (b : V → Bool) (out : Bool) :
    constrained g b out =
    if out = parity g.vertices b then 2^(g.edges.length + 1 - g.vertices.length) else 0 := by
  split
  · rename_i right
    have h := both_outputs g hc b
    cases out with
    | false =>
      rw [incompatible g hc b true (by rw [← right]; decide),Nat.add_zero] at h
      exact h
    | true =>
      rw [incompatible g hc b false (by rw [← right]; decide),Nat.zero_add] at h
      exact h
  · rename_i wrong
    exact incompatible g hc b out wrong

/-- b v 是 v 处所有外部线的固定符号异或。无需指定任何外部线是入口还是出口。
    暴力计数只用来定义待计数对象，证明对任意大小的有限图成立。 -/
def interior (b : V → Bool) : Nat :=
  (assignments g.edges).countP fun f =>
    g.vertices.all fun v => parity g.edges (term g f v) == b v

/-- 端口在此仅用于表明连通性。结论中的条件是全部外部符号乘积为正。
    自然数指数用 m + 1 - n，避免先做 m - n 时在树上被截成零。 -/
theorem interior_count (hc : Connected g) (b : V → Bool) :
    interior g b =
    if parity g.vertices b = false then 2^(g.edges.length + 1 - g.vertices.length) else 0 := by
  have eq : interior g b = constrained g b false := by
    apply List.countP_congr
    intro f _
    rw [fits_iff, List.all_eq_true]
    simp [syndrome,g.vertices_all,funext_iff]
  rw [eq, fixed_output_count g hc b]
  cases parity g.vertices b <;> rfl

end Count

#print axioms assignments_unique
#print axioms assignments_cover
#print axioms realizable
#print axioms same_size
#print axioms fiber_size
#print axioms fixed_output_count
#print axioms interior_count

end Counting
