import Lengths
import Plan

/- 菱形网络。两个固定负入口接在 S 和 R，内线和出口初始全正。
   使用原模型证明表中四个指定顺序合法，且只有两个完整停机终局。
   分别求出这两个终局可由哪些步数到达，步数指逐次翻线。 -/
set_option autoImplicit false
namespace Diamond
open EdgeLift Endpoint

inductive Node where | S | L | R | D
deriving DecidableEq
inductive Line where | SL | SR | LD | RD
deriving DecidableEq
open Node Line

def src : Line → Node
  | SL | SR => S
  | LD => L
  | RD => R

def dst : Line → Node
  | SL => L
  | SR => R
  | LD | RD => D

def net : Graph Node Line where
  vertices := [S,L,R,D]
  vertices_once := by decide
  vertices_all := by intro v; cases v <;> decide
  edges := [SL,SR,LD,RD]
  edges_once := by decide
  edges_all := by intro e; cases e <;> decide
  src := src
  dst := dst
  distinct := by intro e; cases e <;> decide
  port := D

def dist : Node → Nat
  | D => 0
  | L | R => 1
  | S => 2

private theorem walk (v : Node) : ToPort net v (dist v) := by
  have left : ToPort net L 1 :=
    .step (e:=LD) (w:=D) (Or.inl ⟨rfl,rfl⟩) .done
  cases v with
  | D => exact .done
  | L => exact left
  | R => exact .step (e:=RD) (w:=D) (Or.inl ⟨rfl,rfl⟩) .done
  | S => exact .step (e:=SL) (w:=L) (Or.inl ⟨rfl,rfl⟩) left

theorem connected : Connected net := fun v => ⟨_,walk v⟩

private theorem bound {v : Node} {n : Nat} (p : ToPort net v n) : dist v ≤ n := by
  induction p with
  | done => exact Nat.le_refl 0
  | @step v w e k h _ ih =>
    have near : dist v ≤ dist w + 1 := by
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases e <;> decide +kernel
    omega

theorem distances (v : Node) : distance net connected v = dist v :=
  Nat.le_antisymm ((shortest net connected v).2 _ (walk v))
    (bound (shortest net connected v).1)

def req : Node → Bool
  | S | R => true
  | L | D => false

def initial : Wires Line := ⟨fun _ => false,false⟩
def wires (a b c d o : Bool) : Wires Line :=
  ⟨(fun | SL => a | SR => b | LD => c | RD => d),o⟩

/- true 表示负号。左起依次是 SL、SR、LD、RD、出口。 -/
def first : Wires Line := wires false true false false false
def second : Wires Line := wires true false true true false
def flipLine (e : Line) : Plan.Arc Node Line := .inner (src e) (dst e) e
def out : Plan.Arc Node Line := .out D

private theorem valid (e : Line) : Plan.Valid net connected (flipLine e) := by
  refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
  rw [distances, distances]
  cases e <;> decide

def trace (xs : List (Plan.Arc Node Line)) (goal : Wires Line) : Prop :=
  Plan.InOrder net connected req initial xs ∧ Plan.Effect initial xs = goal

theorem route_one : trace [flipLine SR] first := by
  refine ⟨.next (valid SR) (by decide +kernel) (.done _),?_⟩
  unfold Plan.Effect
  change EdgeLift.Wires.mk _ _ = EdgeLift.Wires.mk _ _
  congr 1
  funext e
  cases e <;> rfl

theorem route_two : trace [flipLine RD,flipLine SR,flipLine RD] first := by
  refine ⟨.next (valid RD) (by decide +kernel)
            (.next (valid SR) (by decide +kernel)
              (.next (valid RD) (by decide +kernel) (.done _))),?_⟩
  unfold Plan.Effect
  change EdgeLift.Wires.mk _ _ = EdgeLift.Wires.mk _ _
  congr 1
  funext e
  cases e <;> rfl

theorem route_three : trace [flipLine RD,out,flipLine SR,flipLine RD,out] first := by
  refine ⟨.next (valid RD) (by decide +kernel)
            (.next (a:=out) rfl (by decide +kernel)
              (.next (valid SR) (by decide +kernel)
                (.next (valid RD) (by decide +kernel)
                  (.next (a:=out) rfl (by decide +kernel) (.done _))))),?_⟩
  unfold Plan.Effect
  change EdgeLift.Wires.mk _ _ = EdgeLift.Wires.mk _ _
  congr 1
  funext e
  cases e <;> rfl

theorem route_four : trace [flipLine SL,flipLine LD,flipLine RD] second := by
  refine ⟨.next (valid SL) (by decide +kernel)
            (.next (valid LD) (by decide +kernel)
              (.next (valid RD) (by decide +kernel) (.done _))),?_⟩
  unfold Plan.Effect
  change EdgeLift.Wires.mk _ _ = EdgeLift.Wires.mk _ _
  congr 1
  funext e
  cases e <;> rfl

theorem signs : first.output = false ∧ second.output = false ∧
    ∀ e, first.bit e = !(second.bit e) := by
  refine ⟨rfl,rfl,?_⟩
  intro e
  cases e <;> rfl

def stopped (t : Wires Line) := ¬ ∃ u, Repair net connected req t u

def reachable (k : Nat) (t : Wires Line) := Repairs net connected req k initial t

private theorem run {xs : List (Plan.Arc Node Line)} {t : Wires Line} (h : trace xs t) :
    reachable xs.length t := by
  rw [← h.2]
  exact Plan.executes h.1

theorem initial_energy : Lengths.potential net connected req initial = 5 := by
  have h : (machine net connected).height = fun v => dist v + 1 := by
    funext v
    exact congrArg Nat.succ (distances v)
  unfold Lengths.potential energy
  rw [h]
  decide +kernel

private theorem dark_bits : ∀ a b c d o : Bool,
    (view net req (wires a b c d o)).bad S = false →
    (view net req (wires a b c d o)).bad L = false →
    (view net req (wires a b c d o)).bad R = false →
    (view net req (wires a b c d o)).bad D = false →
    b = !a ∧ c = a ∧ d = a ∧ o = false := by
  decide +kernel

theorem stopped_iff (t : Wires Line) :
    stopped t ↔ t = first ∨ t = second := by
  constructor
  · intro stop
    have off := (halt_iff _ _).mp (stop_iff.mp stop)
    obtain ⟨f,o⟩ := t
    have eq : Wires.mk f o = wires (f SL) (f SR) (f LD) (f RD) o := by
      unfold wires
      congr 1
      funext e
      cases e <;> rfl
    rw [eq] at off ⊢
    obtain ⟨r,l,d,b⟩ := dark_bits _ _ _ _ _ (off S) (off L) (off R) (off D)
    rw [r,l,d,b]
    cases f SL
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> apply stop_iff.mpr <;> apply (halt_iff _ _).mpr <;>
      intro v <;> cases v <;> decide +kernel

private theorem one_flips_at_most_one {t : Wires Line} (r : reachable 1 t) :
    t.bit SL = false ∨ t.bit LD = false := by
  cases r with
  | cons h tail =>
    cases tail
    cases h with
    | emit => decide +kernel
    | @inner e _ _ _ _ _ => cases e <;> decide +kernel

theorem lengths_first (k : Nat) : reachable k first ↔ k = 1 ∨ k = 3 ∨ k = 5 := by
  have one : reachable 1 first := run route_one
  have stop := (stopped_iff first).mpr (Or.inl rfl)
  obtain ⟨lo,_,iv⟩ := Lengths.terminal_interval one stop
  rw [initial_energy] at iv
  have start := (iv 1).mp one
  unfold reachable
  rw [iv]
  omega

theorem lengths_second (k : Nat) : reachable k second ↔ k = 3 ∨ k = 5 := by
  have three : reachable 3 second := run route_four
  have stop := (stopped_iff second).mpr (Or.inr rfl)
  obtain ⟨lo,_,iv⟩ := Lengths.terminal_interval three stop
  rw [initial_energy] at iv
  have start := (iv 3).mp three
  have impossible : ¬ reachable 1 second := by
    intro h
    have contra := one_flips_at_most_one h
    exact (by decide +kernel : ¬ (second.bit SL = false ∨ second.bit LD = false)) contra
  unfold reachable at impossible ⊢
  rw [iv] at impossible ⊢
  omega

/-- 对每种步数和完整线值给出充要条件。 -/
theorem all_terminals (k : Nat) (t : Wires Line) :
    reachable k t ∧ stopped t ↔
    (t = first ∧ (k = 1 ∨ k = 3 ∨ k = 5)) ∨ (t = second ∧ (k = 3 ∨ k = 5)) := by
  constructor
  · rintro ⟨r,stop⟩
    rcases (stopped_iff t).mp stop with rfl | rfl
    · exact Or.inl ⟨rfl,(lengths_first _).mp r⟩
    · exact Or.inr ⟨rfl,(lengths_second _).mp r⟩
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact ⟨(lengths_first _).mpr h,(stopped_iff _).mpr (Or.inl rfl)⟩
    · exact ⟨(lengths_second _).mpr h,(stopped_iff _).mpr (Or.inr rfl)⟩

#print axioms route_one
#print axioms route_two
#print axioms route_three
#print axioms route_four
#print axioms signs
#print axioms all_terminals
end Diamond
