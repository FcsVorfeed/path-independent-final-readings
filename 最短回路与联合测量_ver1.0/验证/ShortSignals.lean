import Std
/- 最短差上的行计数，以及两份态的对称积本征向量排除。 -/
set_option autoImplicit false
namespace ShortSignals

structure Table (V H : Type) where
  records : List H
  unique : records.Nodup
  complete : ∀ h, h ∈ records
  live : V → H → Bool
  dist : V → V → Nat

variable {V H : Type} (T : Table V H)
def weight (u : V) := T.records.countP (T.live u)
def shared (u v : V) := T.records.countP (fun h => T.live u h && T.live v h)
def layer (g : Nat) (u v : V) := if T.dist u v = g then shared T u v else 0
def shortest (g : Nat) := g > 0 ∧
  (∃ u v, T.dist u v = g ∧ shared T u v > 0) ∧
  ∀ u v, 0 < T.dist u v → shared T u v > 0 → g ≤ T.dist u v
def balanced (g : Nat) := ∀ u v, T.dist u v = g → shared T u v > 0 →
  weight T u = weight T v

theorem witness (u v : V) : shared T u v > 0 ↔
    ∃ h, T.live u h = true ∧ T.live v h = true := by
  simp [shared, List.countP_pos_iff, T.complete]

theorem shared_le (u v : V) : shared T u v ≤ weight T u := by
  unfold shared weight
  generalize T.records = xs
  induction xs with
  | nil => simp
  | cons h xs ih =>
    cases eu : T.live u h <;> cases ev : T.live v h <;>
      simp [eu,ev] <;> omega

theorem reliability_bound (u v : V) : 2 * shared T u v ≤ weight T u + weight T v := by
  have e : shared T u v = shared T v u := by simp [shared, Bool.and_comm]
  have h := shared_le T u v
  have k := shared_le T v u
  omega

/-- 分母 N 清除之后，比较对角计数阵乘首层与首层乘对角计数阵。适用于任一距离层。 -/
theorem commute_iff (g : Nat) :
    (∀ u v, weight T u * layer T g u v = layer T g u v * weight T v) ↔
    balanced T g := by
  constructor
  · intro h u v hd hm
    have e := h u v
    rw [layer, if_pos hd, Nat.mul_comm (shared T u v)] at e
    exact Nat.mul_right_cancel hm e
  · intro h u v
    by_cases hd : T.dist u v = g
    · by_cases hm : 0 < shared T u v
      · rw [h u v hd hm, Nat.mul_comm]
      · have z : shared T u v = 0 := by omega
        simp [layer,z]
    · simp [layer,hd]

theorem gap_witness (g : Nat) (hg : shortest T g) (hb : ¬ balanced T g) :
    ∃ u v h, T.dist u v = g ∧ T.live u h = true ∧ T.live v h = true ∧
      weight T u ≠ weight T v ∧ 0 < g ∧ 2 * shared T u v < weight T u + weight T v := by
  apply Classical.byContradiction
  intro hn
  apply hb
  intro u v hd hm
  apply Classical.byContradiction
  intro ne
  obtain ⟨h,x,y⟩ := (witness T u v).mp hm
  have a := shared_le T u v
  have b := shared_le T v u
  have e : shared T u v = shared T v u := by simp [shared, Bool.and_comm]
  exact hn ⟨u,v,h,hd,x,y,ne,hg.1,by omega⟩

/-- 每个峰至少收到一份。总数只多一份时恰有一个峰收到两份。 -/
theorem one_double (xs : List Nat) (hp : ∀ x ∈ xs, 0 < x)
    (hs : xs.sum = xs.length + 1) :
    xs.countP (fun x => x == 2) = 1 ∧ (∀ x ∈ xs, x = 1 ∨ x = 2) := by
  have lower (ys : List Nat) (p : ∀ y ∈ ys, 0 < y) :
      ys.length ≤ ys.sum ∧ (ys.sum = ys.length → ∀ y ∈ ys, y = 1) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.forall_mem_cons, List.length_cons, List.sum_cons] at *
      obtain ⟨a,b⟩ := ih p.2
      exact ⟨by omega,fun e => ⟨by omega,b (by omega)⟩⟩
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    simp only [List.forall_mem_cons, List.length_cons, List.sum_cons] at hp hs
    obtain ⟨a,b⟩ := lower xs hp.2
    by_cases hx : x = 1
    · obtain ⟨m,n⟩ := ih hp.2 (by omega)
      simp [hx,m]
      exact n
    · have ht := b (by omega)
      have z : xs.countP (fun i => i == 2) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy
        simp [ht y hy]
      have hx' : x = 2 := by omega
      simp only [List.countP_cons, List.forall_mem_cons]
      exact ⟨by simp [hx',z],Or.inr hx',fun y hy => Or.inl (ht y hy)⟩

open Lean
section Two
variable {R : Type} [Grind.Field R]
/-- 把两个以相同列向量作输入的二阶矩阵张量平方之差，写成三个独立坐标。 -/
def squareEigen (a b m x y r : R) :=
  (a*x+m*y)^2-(a*x)^2 = r*x^2 ∧
  (a*x+m*y)*(m*x+b*y)-(a*x)*(b*y) = r*x*y ∧
  (m*x+b*y)^2-(b*y)^2 = r*y^2

theorem det_collapse (a b m x y r : R) (eig : squareEigen a b m x y r) :
    (m*(a*x^2-b*y^2))^2 = 0 := by
  have e : (m*(a*x^2-b*y^2))^2 =
      ((a*x+m*y)*(m*x+b*y)-(a*x)*(b*y))^2 -
      ((a*x+m*y)^2-(a*x)^2)*((m*x+b*y)^2-(b*y)^2) := by grind
  rw [e,eig.1,eig.2.1,eig.2.2]
  grind

theorem no_square (a b m x y r : R)
    (ne : a ≠ b) (m0 : m ≠ 0) (r0 : r ≠ 0) (nz : x ≠ 0 ∨ y ≠ 0) :
    ¬ squareEigen a b m x y r := by
  intro eig
  have d := det_collapse a b m x y r eig
  have h : a*x^2-b*y^2 = 0 := by grind
  obtain ⟨h1,h2,h3⟩ := eig
  have x0 : x ≠ 0 := by
    intro e
    rw [e] at h1
    grind
  have diff : y^2-x^2 ≠ 0 := by
    intro ye
    have e : (a-b)*(x*x) = 0 := by grind
    grind
  have t : m*(y^2-x^2)*(2*a*x+m*y) = 0 := by
    have eq : m*(y^2-x^2)*(2*a*x+m*y) =
        y*((a*x+m*y)^2-(a*x)^2) - x*((a*x+m*y)*(m*x+b*y)-(a*x)*(b*y)) -
        m*x*(a*x^2-b*y^2) := by grind
    rw [eq,h1,h2,h]
    grind
  have f : 2*a*x+m*y = 0 := by grind
  have e : r*(x*x) = m*y*(2*a*x+m*y) := by grind
  grind

/-- 边界对照。对角权数相等时，(1,1) 确实是同向积的因子。 -/
theorem equal_example (a m : R) :
    squareEigen a a m 1 1 ((a+m)^2-a^2) := by
  unfold squareEigen
  constructor
  · grind
  · constructor <;> grind
end Two

end ShortSignals
