import Std
/- 解数与最优判别率 ver1.0。简称 out 用于每个测试点在固定赋值下的唯一后继。
   连通可逆着箭头行走；直达只许顺向。两个出口必须不同且都无后继。 -/
set_option autoImplicit false
namespace CountRate
variable {V : Type}

inductive Walk (out : V → Option V) : V → V → Prop where
  | stay (x) : Walk out x x
  | fw {x y z} : out x = some y → Walk out y z → Walk out x z
  | bw {x y z} : out y = some x → Walk out y z → Walk out x z

inductive Goes (out : V → Option V) : V → V → Prop where
  | stay (x) : Goes out x x
  | step {x y z} : out x = some y → Goes out y z → Goes out x z

variable {out : V → Option V} {x y z t f : V}

theorem cat (p : Goes out x y) (q : Goes out y z) : Goes out x z := by
  induction p with
  | stay => exact q
  | step a _ ih => exact .step a (ih q)

theorem edge_to_sink (h : out t = none) (e : out x = some y) :
    Goes out x t ↔ Goes out y t := by
  constructor
  · intro p
    cases p with
    | stay => simp [h] at e
    | step a w =>
      have := Option.some.inj (e.symm.trans a)
      exact this.symm ▸ w
  · exact fun w => .step e w

theorem connected_sink (h : out t = none) : Walk out x t ↔ Goes out x t := by
  have carry {a b : V} (p : Walk out a b) : Goes out b t → Goes out a t := by
    induction p with
    | stay => exact id
    | fw e _ ih => exact fun r => (edge_to_sink h e).mpr (ih r)
    | bw e _ ih => exact fun r => (edge_to_sink h e).mp (ih r)
  constructor
  · exact fun p => carry p (.stay _)
  · intro p
    clear h carry
    induction p with
    | stay => exact .stay _
    | step e _ ih => exact .fw e ih

inductive Formula where
  | bit (i : Nat)
  | neg (a : Formula)
  | both (a b : Formula)
  | either (a b : Formula)

def eval (b : Nat → Bool) : Formula → Bool
  | .bit i => b i
  | .neg u => !(eval b u)
  | .both u v => eval b u && eval b v
  | .either u v => eval b u || eval b v

/- net 的三个 V 参数依次是起点、真目的地、假目的地。
   同一拓扑允许重复读取同一 b i。leaf 使用的是单个位。 -/
inductive Net (b : Nat → Bool) (out : V → Option V) : Formula → V → V → V → Prop where
  | leaf {i s a c} : out s = some (if b i then a else c) → Net b out (.bit i) s a c
  | neg {u s a c} : Net b out u s c a → Net b out (.neg u) s a c
  | both {u v s a c m} : Net b out u s m c → Net b out v m a c → Net b out (.both u v) s a c
  | either {u v s a c m} : Net b out u s a m → Net b out v m a c → Net b out (.either u v) s a c

variable {b : Nat → Bool} {u : Formula}

theorem route (p : Net b out u x t f) :
    Goes out x (if eval b u then t else f) := by
  induction p with
  | leaf e => exact .step e (.stay _)
  | @neg u s a c _ ih =>
    cases h : eval b u <;> simp [eval,h] at ih ⊢ <;> exact ih
  | @both u v s a c m _ _ ih jh =>
    cases h : eval b u <;> simp [eval,h] at ih ⊢
    · exact ih
    · exact cat ih jh
  | @either u v s a c m _ _ ih jh =>
    cases h : eval b u <;> simp [eval,h] at ih ⊢
    · exact cat ih jh
    · exact ih

theorem link_iff (p : Net b out u x t f) (nt : out t = none)
    (nf : out f = none) (ne : f ≠ t) : Walk out x t ↔ eval b u = true := by
  have w := route p
  rw [connected_sink nt]
  cases h : eval b u <;> simp [h] at w ⊢
  · intro a
    have rev {i j : V} (r : Goes out i j) : Goes out i t → Goes out j t := by
      induction r with
      | stay => exact id
      | step e _ ih => exact fun d => ih ((edge_to_sink nt e).mp d)
    have stop {i j : V} (r : Goes out i j) (dead : out i = none) : i = j := by
      cases r with
      | stay => rfl
      | step e _ => simp [dead] at e
    exact ne (stop (rev w a) nf)
  · exact w

/- 删除“真出口无后继”会允许逆着箭头穿过错误的出口。 -/
def badOut (i : Nat) : Option Nat := if i = 2 then none else some 2

theorem bad_sink :
    Net (fun _ => false) badOut (.bit 0) 0 1 2 ∧ Walk badOut 0 1 ∧
    eval (fun _ => false) (.bit 0) = false :=
  ⟨.leaf rfl, .fw (y:=2) rfl (.bw (y:=1) rfl (.stay 1)), rfl⟩

/- 2H = 2^L，s 是公式解数，a 是比较器接通数。
   用 8H 作为公共分母，直接相加“无圈”和“有圈”的成功权重。 -/
def score (H s a : Nat) := 2 * (2*H - (s+a)) + 3 * (s+a)

theorem center (H s T : Nat) (hs : s ≤ H) (ht : T ≤ H) :
    score H s (H-T) + T = 5*H + s := by unfold score; omega

theorem center_gt (H s T : Nat) (hs : s ≤ H) (ht : T ≤ H) :
    score H s (H-T) > 5*H ↔ s > T := by
  have := center H s T hs ht
  omega

theorem center_eq (H s T : Nat) (hs : s ≤ H) (ht : T ≤ H) :
    score H s (H-T) = 5*H ↔ s = T := by
  have := center H s T hs ht
  omega

/- 反例，省略阈值范围时 Nat 截断减法会制造伪相等。 -/
theorem bad_cut : score 4 4 (4-5) = 5*4 ∧ (4:Nat) ≠ 5 := by decide

/- 端口接通等效增加一条 A-B 边。固定 A-C 之后，第一位决定
   增加 A-C 或 A-B，第二位决定增加 C-B 或 C-D。 -/
def rankAt (on dup cross : Bool) : Nat :=
  (if dup then 1 else 0) +
  ((if dup then 0 else 1) + (if cross then 1 else 0) + (if on then 1 else 0) - 1)

def mass (on : Bool) := (2:Nat)^(2-rankAt on false false) +
  2^(2-rankAt on false true) + 2^(2-rankAt on true false) + 2^(2-rankAt on true true)

theorem bridge : mass false = 10 ∧ mass true = 6 := by decide

theorem bridge_center (H s a : Nat) (h : s+a ≤ 2*H) :
    mass false * (2*H-(s+a)) + mass true * (s+a) + 4*(s+a) = 20*H := by
  rw [bridge.1,bridge.2]
  omega

/- n 次同源试验。若无圈时补一个独立公平正负号，有圈时读真实圈符号，
   再删去是否有圈的标记，则单份总变差不变；
   两份时细读比粗读的成功率多 u(v-u)/(4v²)，0<=u<=v。
   下面用 8v² 清分母，细读分子 8v²-(2v-u)^2，
   粗读分子 4v²+2uv+u²。 -/
theorem two_copies (u v : Int) :
    8*v*v - (2*v-u)*(2*v-u) - (4*v*v+2*u*v+u*u) = 2*u*(v-u) := by
  grind

/- 分母 2v。细读的三类为无圈、正圈、负圈。无圈补公平符号以后
   只读正号。若无圈恒补正号，负号则仍是混合态的单向证据。 -/
theorem binary_ports (u v : Nat) (h : u ≤ v) :
    (2*u + (v-u) = v+u) ∧ (u+(v-u) = v) ∧
    (2*u + 2*(v-u) = 2*v) ∧ (u+2*(v-u) = 2*v-u) := by omega

end CountRate
