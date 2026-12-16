import Counting

/- 独立的极小实例与反例，直接导入公开定义。有限真值表只使用内核归约。
   每一例都说明缺少哪一项前提会使更强的说法失效。 -/
set_option autoImplicit false
namespace Examples
open Endpoint EdgeLift Counting

-- 不补自环的死端上，关于所有无限轨迹的命题对任意答案都空真。
def dead (_ _ : Unit) : Prop := False
def anyOutput (R : Unit → Unit → Prop) (y : Bool) : Prop :=
  ∀ f, Path R () f → ∃ N, ∀ n, N ≤ n → (fun _ : Unit => false) (f n) = y

theorem dead_any (y : Bool) : anyOutput dead y := by
  intro f p
  exact False.elim (p.2 0)

theorem completed_dead : ¬ anyOutput (fun _ _ => True) true := by
  intro h
  obtain ⟨N,p⟩ := h (fun _ => ()) ⟨rfl,fun _ => trivial⟩
  exact Bool.false_ne_true (p N (Nat.le_refl N))

-- 两个顶点由三条不同编号的平行边相连。兼容边界给四解，非兼容无解。
def parallel : Graph Bool (Fin 3) where
  vertices := [false,true]
  vertices_once := by decide
  vertices_all := by decide
  edges := [0,1,2]
  edges_once := by decide
  edges_all := by decide
  src := fun _ => false
  dst := fun _ => true
  distinct := fun _ => Bool.false_ne_true
  port := false

theorem parallel_connected : Connected parallel := by
  intro v
  cases v with
  | false => exact ⟨0,ToPort.done⟩
  | true =>
    exact ⟨1,ToPort.step (e:=0) (w:=false) (Or.inr ⟨rfl,rfl⟩) ToPort.done⟩

theorem parallel_counts :
    interior parallel (fun _ => false) = 4 ∧
    interior parallel (fun _ => true) = 4 ∧
    interior parallel (fun b => b) = 0 ∧
    constrained parallel (fun b => b) false = 0 ∧
    constrained parallel (fun b => b) true = 4 := by decide +kernel

theorem chain_counts :
    interior (chain 0) (fun _ => false) = 1 ∧
    interior (chain 0) (fun _ => true) = 0 ∧
    interior (chain 3) (fun _ => true) = 1 ∧
    interior (chain 2) (fun _ => true) = 0 := by decide +kernel

-- 每个孤立点各有一个负入口。总奇偶虽为正，仍无任何内部配置能够补全。
def disconnected : Graph Bool (Fin 0) where
  vertices := [false,true]
  vertices_once := by decide
  vertices_all := by decide
  edges := []
  edges_once := by decide
  edges_all := by decide
  src := fun _ => false
  dst := fun _ => true
  distinct := fun _ => Bool.false_ne_true
  port := false

theorem disconnected_parity_insufficient :
    parity disconnected.vertices (fun _ => true) = false ∧
    interior disconnected (fun _ => true) = 0 := by decide +kernel

-- 一个独立定义的抽象路由表，含有链 0—1—2 上并不存在的下坡捷径 2→0。
-- 两条负内边产生的初始灯与读数完全相同，抽象表允许一步全灭，真实链至少两步。
def ghost : Network (Fin 3) where
  nodes := [0,1,2]
  unique := by decide
  covers := by decide
  port := 0
  height := fun v => v.val + 1
  positive := fun _ => Nat.zero_lt_succ _
  bottom := by decide
  route := fun v w => v ≠ 0 ∧ w = 0
  lower := by
    intro v w link
    obtain ⟨ne,eq⟩ := link
    subst w
    have h : v.val ≠ 0 := fun e => ne (Fin.ext e)
    change 0 + 1 < v.val + 1
    omega
  progress := fun v nv => ⟨0,nv,rfl⟩

def s : Wires (Fin 2) := ⟨fun _ => true,false⟩
def req : Fin 3 → Bool := fun _ => false
def initial : State (Fin 3) := view (chain 2) req s

theorem same_initial : initial = start ghost req [(0,1),(1,2)] false := by
  have h : initial.bad = (start ghost req [(0,1),(1,2)] false).bad := by
    funext v; revert v; decide +kernel
  exact congrArg (fun b : Fin 3 → Bool => State.mk b false) h

theorem ghost_one : Move ghost initial ⟨fun _ => false,false⟩ := by
  have moved := Move.along (g:=ghost) initial.bad false 2 0 (by decide +kernel)
    ⟨by decide,rfl⟩
  have flipped : Endpoint.flip 0 (Endpoint.flip 2 initial.bad) = fun _ => false := by
    funext v; revert v; decide +kernel
  rw [flipped] at moved
  exact moved

theorem ghost_absent : ¬ ∃ e, Joins (chain 2) e 2 0 := by
  intro h
  obtain ⟨e,h⟩ := h
  change (e.castSucc = 2 ∧ e.succ = 0) ∨ (e.castSucc = 0 ∧ e.succ = 2) at h
  have none : ∀ j : Fin 2,
    ¬ ((j.castSucc = 2 ∧ j.succ = 0) ∨ (j.castSucc = 0 ∧ j.succ = 2)) := by decide
  exact none e h

theorem real_one_leaves_defect (t : Wires (Fin 2))
    (m : Repair (chain 2) (chain_connected 2) req s t) :
    ∃ v, (view (chain 2) req t).bad v = true := by
  cases m with
  | @inner e v w lit j h =>
    have every : ∀ k : Fin 2, ∃ v, (view (chain 2) req (edgeFlip k s)).bad v = true := by
      decide +kernel
    exact every e
  | emit lit => decide +kernel

theorem real_two : ∃ t, Repairs (chain 2) (chain_connected 2) req 2 s t ∧
    ¬ ∃ u, Repair (chain 2) (chain_connected 2) req t u := by
  have a := Repair.inner (hc := chain_connected 2) (input := req) (s := s)
    (e:=1) (v:=2) (w:=1) (by decide +kernel) (Or.inr ⟨rfl,rfl⟩)
    (by rw [chain_distance,chain_distance]; decide)
  have b := Repair.inner (hc := chain_connected 2) (input := req) (s := edgeFlip 1 s)
    (e:=0) (v:=1) (w:=0) (by decide +kernel) (Or.inr ⟨rfl,rfl⟩)
    (by rw [chain_distance,chain_distance]; decide)
  exact ⟨_,Repairs.cons a (Repairs.cons b (Repairs.nil _)),
    stop_iff.mpr ((halt_iff _ _).mpr (by decide +kernel))⟩

#print axioms dead_any
#print axioms completed_dead
#print axioms parallel_counts
#print axioms chain_counts
#print axioms disconnected_parity_insufficient
#print axioms same_initial
#print axioms ghost_one
#print axioms ghost_absent
#print axioms real_one_leaves_defect
#print axioms real_two

end Examples
