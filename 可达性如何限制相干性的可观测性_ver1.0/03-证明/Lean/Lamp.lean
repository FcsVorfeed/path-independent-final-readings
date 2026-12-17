import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
set_option autoImplicit false
namespace Observable.Lamp
/-- 六项按负支路数 0 到 5 排列。w 表示每一张表的权重，不是整个等重类的总和。 -/
structure ByWeight where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  deriving DecidableEq

def plus : ByWeight := ⟨1/5,1/6,1/4,1/4,1/4,0⟩
def minus : ByWeight := ⟨0,1/3,1/8,1/6,3/16,1/5⟩
def allOne : ByWeight := ⟨1,1,1,1,1,1⟩
def init : ByWeight := ⟨1,0,0,0,0,0⟩

def outgoingUp (p : ByWeight) : ByWeight :=
  ⟨5*p.a,4*p.b,3*p.c,2*p.d,p.e,0⟩
def outgoingDown (n : ByWeight) : ByWeight :=
  ⟨0,n.b,2*n.c,3*n.d,4*n.e,5*n.f⟩

theorem normalize :
    outgoingUp plus = ⟨1,2/3,3/4,1/2,1/4,0⟩ ∧
    outgoingDown minus = ⟨0,1/3,1/4,1/2,3/4,1⟩ := by norm_num [outgoingUp,outgoingDown,plus,minus]

def step (p n w : ByWeight) : ByWeight :=
  ⟨5*n.b*w.b, p.a*w.a+4*n.c*w.c, 2*p.b*w.b+3*n.d*w.d,
   3*p.c*w.c+2*n.e*w.e,4*p.d*w.d+n.f*w.f, 5*p.e*w.e⟩

def after (p n : ByWeight) : ℕ → ByWeight
  | 0 => init
  | k+1 => step p n (after p n k)

theorem one : after plus minus 1 = ⟨0,1/5,0,0,0,0⟩ := by norm_num [after,step,init,plus,minus,allOne]

set_option maxHeartbeats 1800000 in
theorem five : after plus minus 5 = ⟨0,1/16,0,1/16,0,1/16⟩ := by norm_num [after,step,init,plus,minus,allOne]

set_option maxHeartbeats 1800000 in
theorem counts : after allOne allOne 5 = ⟨0,241,0,180,0,120⟩ := by norm_num [after,step,init,plus,minus,allOne]

theorem total : 5*241 + 10*180 + 120 = 5^5 ∧ (2:ℕ)^7 < 241 ∧ 241 ≤ (2:ℕ)^8 := by
  decide
end Observable.Lamp