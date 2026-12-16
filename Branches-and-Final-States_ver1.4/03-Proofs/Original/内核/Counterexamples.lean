import Questions

import Branches
import Blocks
import Diamond
import FinalAndVisible
import SingleShot

/- 独立的边界测试。直接调用原定义。匿名 example 不计入公开定理数。 -/
namespace StatementTests
open Facts Durable Endpoint
set_option autoImplicit false
set_option maxHeartbeats 2500000

-- 0 可留在 0，也可到死端 1。已经存在无限轨迹，不补环仍然漏看一整条路。
def endAtOne (x _ : Bool) : Prop := x = false

example : (∃ f, Path endAtOne false f) ∧
    Safe endAtOne id false false ∧
    Deadline endAtOne false id false 0 ∧
    ¬ Fixed endAtOne id false ∧
    ¬ Safe (closed endAtOne) id false false := by
  have s : Safe endAtOne id false false := fun _ p k => p.2 k
  have n : ¬ Fixed endAtOne id false := by
    intro f
    exact Bool.false_ne_true (f true (.next .here rfl)).symm
  exact ⟨⟨fun _ => false,rfl,fun _ => rfl⟩,s,fun _ p k _ => s _ p k,n,
    fun h => n ((LogicBridge.safe_iff_fixed ..).mp h).1⟩

-- 在 A 原地转任意久，仍可能去 B。逐路稳定不能推出统一期限。
example : ¬ (Eventual arrows Place.A Durable.read false →
      ∃ n, Deadline arrows Place.A Durable.read false n) :=
  fun imp => three_states.2.2 (imp three_states.1)

-- 根本没有延续的前缀，全称等式真空成立，却没有一个能交出的答案。
example : (∀ p : Unit, False → (fun _ : Unit => false) p = true) ∧
    ¬ FinalAndVisible.answers (fun _ : Unit => False) (fun _ => false) true :=
  ⟨fun _ h => h.elim,fun h => h.elim (fun _ h => h.1.elim)⟩

-- 传递性漏掉后，常值标签满足等变，仍不可能覆盖两个标签。
example : Branches.Covariant (fun _ : Unit => id) (fun _ : Unit => id)
      (fun _ : Unit => false) ∧
      ¬ Function.Surjective (fun _ : Unit => false) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro all
  obtain ⟨_,h⟩ := all true
  exact Bool.false_ne_true h

-- 单标签同时满足作用传递和有共同固定点。
example : Branches.Transitive (fun _ : Unit => @id Unit) ∧
    ∃ x : Unit, ∀ g : Unit, (fun _ : Unit => @id Unit) g x = x := by
  constructor
  · intro x y; cases x; cases y; exact ⟨(),rfl⟩
  · exact ⟨(),fun _ => rfl⟩

-- 只有同一时刻的记录不同，仍不足以使同一个问题永久区分。
example : ¬ ∃ q : Bool → Bool, Fixed LogicBridge.toggle q false ∧
    Fixed LogicBridge.toggle q true ∧ q false ≠ q true :=
  LogicBridge.asynchronous_meeting.2

-- 第一步后 D 已亮，原模型仍然允许紧接着翻 SR。
open Diamond Diamond.Node Diamond.Line in
example :
    (EdgeLift.view net req (EdgeLift.edgeFlip RD initial)).bad D = true ∧
    trace [flipLine RD,flipLine SR,flipLine RD] first :=
  ⟨by decide +kernel,route_two⟩

-- 同一批动作换一个顺序，先翻 SR 后已不能再翻 RD。动作总效果却相同。
open Diamond Diamond.Node Diamond.Line in
example :
    Plan.Effect initial [flipLine SR,flipLine RD,flipLine RD] = first ∧
    ¬ Plan.InOrder net connected req initial [flipLine SR,flipLine RD,flipLine RD] := by
  constructor
  · unfold Plan.Effect
    change EdgeLift.Wires.mk _ _ = EdgeLift.Wires.mk _ _
    congr 1
    funext e
    cases e <;> rfl
  · intro run
    cases run with
    | next va lit rest =>
      cases rest with
      | next _ l _ =>
        have dark : (EdgeLift.view net req
            (Plan.applyArc initial (flipLine SR))).bad (Plan.source (flipLine RD)) = false := by
          decide +kernel
        exact Bool.false_ne_true (dark.symm.trans l)

-- 不能在一步内承诺失败概率减半。4 表示下一步整数分母的倍率。
example : ¬ (∀ a x, 2 * Blocks.mass (Blocks.update a x) ≤ 4 * Blocks.mass x) := by
  intro h
  have bad := h false (1,0)
  revert bad
  decide +kernel

-- 矩阵恒等式只断言有限下标。把索引 8 误加进定理会失败。
open QuantumAudit in
example : mul (big 1) (big 1) 8 8 ≠ 2 * big 1 8 8 := by decide +kernel

-- 一次读数可排除甲，但也存在两者都可能的读数。
open SingleShot in
example : (∃ i : Fin 8, massA i.val = 0 ∧ massB i.val > 0) ∧
    (∃ i : Fin 8, massA i.val > 0 ∧ massB i.val > 0) :=
  ⟨⟨1, by decide +kernel⟩,⟨0, by decide +kernel⟩⟩

-- 单次只准加 1 的三循环，两步可以从 0 到 2，却不满足给定动作的传递性。
def nextTag (_ : Unit) (x : Fin 3) : Fin 3 := Branches.shift 2 1 x

example : Branches.Reach nextTag 0 2 ∧ ¬ Branches.Transitive nextTag := by
  constructor
  · exact .step (.step (.start 0) ()) ()
  · intro tr
    obtain ⟨g,h⟩ := tr 0 2
    have notTwo : nextTag () 0 ≠ 2 := by decide +kernel
    exact notTwo h

-- 无损失指存在一个合适的起点。同一个动作从另一个起点会丢掉一半。
example : Blocks.NoLoss [true] ∧
    2 * Blocks.mass (Blocks.evolve [true] (0,1)) = 4 ∧
    Blocks.mass (Blocks.evolve [true] (0,1)) < 4 := by
  exact ⟨(Blocks.no_loss_iff _).mpr (by decide),by decide +kernel⟩

-- 能提出一个新固定的问题，仍推不出原读数已固定或两个状态永久可分。
def succOnly (x y : Nat) : Prop := y = x+1

example : (∃ q : Nat → Bool, ¬ Fixed succOnly q 0 ∧ Fixed succOnly q 1) ∧
    ¬ Fixed succOnly id 1 ∧
    ¬ ∃ q : Nat → Bool, Fixed succOnly q 0 ∧ Fixed succOnly q 1 ∧ q 0 ≠ q 1 := by
  have step : Reach succOnly 0 1 := .next .here rfl
  have back : ¬ Reach succOnly 1 0 := by
    intro h
    have inc : ∀ u, Reach succOnly 1 u → 1 ≤ u := by
      intro u h'
      induction h' with
      | here => exact Nat.le_refl 1
      | next _ e ih => unfold succOnly at e; omega
    exact Nat.not_succ_le_zero 0 (inc 0 h)
  refine ⟨(Facts.no_return_iff step).mpr back, ?_, ?_⟩
  · intro fixed
    exact (by decide : (2 : Nat) ≠ 1) (fixed 2 (.next .here rfl))
  · intro sep
    exact (Records.full_state_iff.mp sep) ⟨1,step,.here⟩

-- 只有一个可能的读数时，牌面仍可不同。
example : ¬ ∃ decode : Nat → Nat, decode (2 % 2) = 2 ∧ decode (6 % 2) = 6 :=
  Questions.cannot_decode (fun k : Nat => k % 2) (x:=2) (y:=6) rfl (by decide)

-- 两条闭路的终点标签不同。若仅存一个记忆值，就不能保证答对两次。
example (mem : Bool → Unit) (read : Unit → Bool) : ¬ ∀ h, read (mem h) = h := by
  intro ok
  have le := Questions.endpoint_memory id mem read ok [true,false] (by decide)
    (fun c _ => ⟨c,rfl⟩) [()] (fun _ => List.mem_cons_self ..)
  exact (by decide : ¬ [true,false].length ≤ [()].length) le

-- 清单不全时，能在某一候选处通过也不能保证“试完清单”答对。
example : ([false].any id = false) ∧ (∃ b : Bool, id b = true) :=
  ⟨rfl, true, rfl⟩

-- 不加非空条件，全称命题可以真而单元素答案集不成立。
example : (∀ _ : Bool, False → (0 : Nat) = 1) ∧ ¬ ∃ _ : Bool, False ∧ (0 : Nat) = 1 :=
  ⟨fun _ h => h.elim,fun ⟨_,h,_⟩ => h⟩
end StatementTests
