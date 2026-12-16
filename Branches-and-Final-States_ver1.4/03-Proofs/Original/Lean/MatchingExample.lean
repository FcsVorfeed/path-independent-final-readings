import Matching
open Matching
/- q=2 的两个对照。原四组为 000、011、101、110。
   既可以将 110 改为 111，也可以保留 110 再新增 111。
   此处 0/1 指坐标标签。线的正负号另以 false/true 表示。 -/
set_option autoImplicit false
namespace MatchingExample

def two : Catalogue Bool where
  items := [false,true]
  unique := by decide
  all := by decide

def four : Catalogue (Bool × Bool) where
  items := [(false,false),(false,true),(true,false),(true,true)]
  unique := by decide
  all := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide

def game (z : (Bool × Bool) → Bool) : Instance Bool Bool Bool (Bool × Bool) where
  xs := two
  ys := two
  zs := two
  ts := four
  sameX := rfl
  sameY := rfl
  x := Prod.fst
  y := Prod.snd
  z := z
  coversX := fun x => ⟨(x,false),rfl⟩
  coversY := fun y => ⟨(false,y),rfl⟩

def impossible := game (fun t => t.1 ^^ t.2)
def possible := game (fun t => (t.1 || t.2))

def table (a b c d : Bool) : (Bool × Bool) → Bool
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

theorem noTable : ∀ a b c d, ¬ Perfect impossible (table a b c d) := by
  unfold Perfect
  decide +kernel

theorem no : ¬ ∃ n s, Run impossible n initial s ∧ pin s := by
  rw [partial_prefix_iff]
  rintro ⟨p,h⟩
  have eq : p = table (p (false,false)) (p (false,true)) (p (true,false)) (p (true,true)) := by
    funext t
    rcases t with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  exact noTable _ _ _ _ (eq ▸ h)

theorem yes : ∃ s, Run possible 16 initial s ∧ Stop possible s ∧ pin s ∧ s.output = false := by
  apply sufficient (p:=fun t => t.1 == t.2)
  unfold Perfect
  decide +kernel

theorem size_check :
    (graph impossible).edges.length = 20 ∧
    (graph impossible).vertices.length = 15 := by decide +kernel

-- 静态赋值令 000、110 两对来源边为负，所有扇出和中继边为负。
-- 两个被选三元组都对应 z=0，因此这些符号无法由初态合法生成。
def fakeBit : Wire Bool (Bool × Bool) → Bool
  | .left t | .right t => t.1 == t.2
  | .via _ => false
  | .fan _ _ | .tail _ _ => true

def fake : EdgeLift.Wires (Wire Bool (Bool × Bool)) := ⟨fakeBit,false⟩

theorem static : Stop impossible fake ∧ pin fake := by
  have ok : (graph impossible).vertices.all (fun v => !(Lights impossible fake v)) = true := by
    decide +kernel
  have dark (v) : Lights impossible fake v = false := by
    simpa only [Bool.not_eq_true'] using (List.all_eq_true.mp ok) v ((graph impossible).vertices_all v)
  exact ⟨EdgeLift.stop_iff.mpr ((Endpoint.halt_iff _ _).mpr dark),fun _ => rfl,fun _ _ => rfl⟩

theorem fake_unreachable : ¬ ∃ n, Run impossible n initial fake := by
  rintro ⟨n,r⟩
  exact no ⟨n,fake,r,static.2⟩

-- 保留四个原三元组，以 none 编号新增的 111。
def five : Catalogue (Option (Bool × Bool)) where
  items := [some (false,false),some (false,true),some (true,false),some (true,true),none]
  unique := by decide
  all := by
    rintro (_ | ⟨a,b⟩)
    · decide
    · cases a <;> cases b <;> decide

def added : Instance Bool Bool Bool (Option (Bool × Bool)) where
  xs := two
  ys := two
  zs := two
  ts := five
  sameX := rfl
  sameY := rfl
  x := fun t => match t with | none => true | some p => p.1
  y := fun t => match t with | none => true | some p => p.2
  z := fun t => match t with | none => true | some p => p.1 ^^ p.2
  coversX := fun x => ⟨some (x,false),rfl⟩
  coversY := fun y => ⟨some (false,y),rfl⟩

theorem yes_added : ∃ s, Run added 16 initial s ∧ Stop added s ∧ pin s ∧ s.output = false := by
  apply sufficient (p:=fun t => t == some (false,false) || t == none)
  unfold Perfect
  decide +kernel

theorem size_added :
    (graph added).edges.length = 23 ∧
    (graph added).vertices.length = 16 := by decide +kernel

#print axioms noTable
#print axioms no
#print axioms yes
#print axioms size_check
#print axioms static
#print axioms fake_unreachable
#print axioms yes_added
#print axioms size_added
end MatchingExample
