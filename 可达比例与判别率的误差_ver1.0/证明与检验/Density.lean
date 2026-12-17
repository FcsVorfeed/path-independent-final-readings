import Std

/- 每个内部列表对应一条可能的静态隐藏记录，含 G 个带编号的静态补全位置。
   true 表示相应表可达。保留全部为 false 的行。这里验证计数，不把量子力学当公理。 -/
set_option autoImplicit false
namespace Density

abbrev Rows := List (List Bool)
def widths (T : Rows) : List Nat := T.map (fun r => r.count true)
def occupied (d : List Nat) : Int := (d.map Int.ofNat).sum
def boxes (d : List Nat) : Int := d.length
def squares (d : List Nat) : Int := (d.map fun (x : Nat) => (x:Int)*(x:Int)).sum
def ordered (T : Rows) : Nat :=
  (T.map fun r => ((r.flatMap fun a => r.map fun b => a && b).count true)).sum

private theorem oneRow (l r : List Bool) :
    (l.flatMap fun a => r.map fun b => a && b).count true = l.count true * r.count true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a
    · have e : (r.map (fun _ => false)).count true = 0 := by
        rw [List.count_eq_zero]; simp
      simp [List.count_append, ih,e]
    · simp [List.count_append, ih, Nat.add_mul,Nat.add_comm]

/-- 含自身配对的有序同记录对数。重复补全位置须由调用方预先排除。 -/
theorem count_pairs (T : Rows) : (ordered T : Int) = squares (widths T) := by
  induction T with
  | nil => rfl
  | cons r T ih =>
    have e := oneRow r r
    simp only [ordered,widths,squares,List.map_cons,List.sum_cons,Int.natCast_add,e,
      Int.natCast_mul] at *
    exact congrArg (_ + ·) ih

theorem count_true (T : Rows) : occupied (widths T) = ((T.flatten.count true):Int) := by
  induction T with
  | nil => rfl
  | cons r T ih =>
    simp only [occupied,widths,List.map_cons,List.sum_cons,List.flatten_cons,
      List.count_append, Int.natCast_add] at *
    exact congrArg (_ + ·) ih

theorem width_bound {G : Nat} {T : Rows} (h : ∀ r ∈ T, r.length = G) :
    ∀ n ∈ widths T, n ≤ G := by
  intro n hn
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  rw [← h r hr]
  exact List.count_le_length

def dispersion (a b : Int) (d : List Nat) : Int :=
  (d.map fun (x : Nat) => (a*(x:Int)-b)*(a*(x:Int)-b)).sum

theorem dispersion_expand (a b : Int) (d : List Nat) :
    dispersion a b d = a*a*squares d - 2*a*b*occupied d + boxes d*b*b := by
  induction d with
  | nil => simp [dispersion,boxes,squares,occupied]
  | cons x d ih =>
    simp only [dispersion,squares,occupied,boxes,List.map_cons,List.sum_cons,
      List.length_cons,Int.natCast_add,Int.natCast_one] at *
    grind

private theorem self_ge (z : Int) : 0 ≤ z*z := by
  by_cases hz : z ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos hz hz
  · exact Int.mul_nonneg (by omega) (by omega)

theorem dispersion_nonneg (a b : Int) (d : List Nat) : 0 ≤ dispersion a b d := by
  induction d with
  | nil => exact Int.le_refl 0
  | cons x d ih =>
    change 0 ≤ (a*(x:Int)-b)*(a*(x:Int)-b) + dispersion a b d
    exact Int.add_nonneg (self_ge _) ih

theorem dispersion_zero (a b : Int) (d : List Nat) :
    dispersion a b d = 0 ↔ ∀ x ∈ d, a*(x:Int)=b := by
  induction d with
  | nil => simp [dispersion]
  | cons x d ih =>
    change (a*(x:Int)-b)*(a*(x:Int)-b) + dispersion a b d = 0 ↔ _
    have hp := dispersion_nonneg a b d
    have hq := self_ge (a*(x:Int)-b)
    have eq : (a*(x:Int)-b)*(a*(x:Int)-b)=0 ↔ a*(x:Int)=b := by
      rw [Int.mul_eq_zero]; omega
    rw [List.forall_mem_cons,← ih,← eq]
    omega

/-- H 倍的 QH-N² 就是所有记录的 (H d_h-N)² 之和。 -/
theorem variance_identity (d : List Nat) :
    dispersion (boxes d) (occupied d) d =
    boxes d * (boxes d * squares d - occupied d * occupied d) := by
  rw [dispersion_expand]
  grind

theorem cauchy (d : List Nat) (h : 0 < boxes d) :
    occupied d * occupied d ≤ boxes d * squares d := by
  have hs := dispersion_nonneg (boxes d) (occupied d) d
  rw [variance_identity] at hs
  by_cases hh : boxes d * squares d < occupied d * occupied d
  · have bad := Int.mul_neg_of_pos_of_neg h (Int.sub_neg_of_lt hh)
    omega
  · omega

/-- 只有完整清单上的每行一样大，平方和的界才取等号。 -/
theorem cauchy_eq (d : List Nat) (h : 0 < boxes d) :
    boxes d * squares d = occupied d * occupied d ↔
      ∀ x ∈ d, boxes d * (x:Int) = occupied d := by
  rw [← dispersion_zero,variance_identity,Int.mul_eq_zero]
  omega

def extra (a : Int) (d : List Nat) : Int :=
  (d.map fun (x : Nat) => ((x:Int)-a)*((x:Int)-a-1)).sum

private theorem twoNear (z : Int) : 0 ≤ z*(z-1) := by
  by_cases hz : z ≤ 0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos hz (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)

theorem extra_nonneg (a : Int) (d : List Nat) : 0 ≤ extra a d := by
  induction d with
  | nil => exact Int.le_refl 0
  | cons x d ih => exact Int.add_nonneg (twoNear ((x:Int)-a)) ih

theorem extra_zero (a : Int) (d : List Nat) :
    extra a d = 0 ↔ ∀ x ∈ d, (x:Int) = a ∨ (x:Int) = a+1 := by
  induction d with
  | nil => simp [extra]
  | cons x d ih =>
    change ((x:Int)-a)*((x:Int)-a-1) + extra a d = 0 ↔ _
    have hp := extra_nonneg a d
    have hq := twoNear ((x:Int)-a)
    have eq : ((x:Int)-a)*((x:Int)-a-1)=0 ↔ (x:Int)=a ∨ (x:Int)=a+1 := by
      rw [Int.mul_eq_zero]; omega
    rw [List.forall_mem_cons,← ih,← eq]
    omega

theorem extra_expand (a : Int) (d : List Nat) :
    extra a d = squares d - (2*a+1)*occupied d + boxes d*a*(a+1) := by
  induction d with
  | nil => simp [extra,boxes,squares,occupied]
  | cons x d ih =>
    simp only [extra,squares,occupied,boxes,List.map_cons,List.sum_cons,
      List.length_cons,Int.natCast_add,Int.natCast_one] at *
    grind

/-- 整数改进。应用时 a 是 N 除以 H 的商。 -/
theorem discrete_floor (a r : Int) (d : List Nat) (h : occupied d = boxes d*a+r) :
    boxes d*a*a + (2*a+1)*r ≤ squares d := by
  have aux := extra_nonneg a d
  rw [extra_expand,h] at aux
  have e : squares d - (2*a+1)*(boxes d*a+r) + boxes d*a*(a+1) =
      squares d - (boxes d*a*a + (2*a+1)*r) := by grind
  omega

/-- 以 G−1 为割点。左边是 N G 倍的全正判决损失的两倍。 -/
theorem fixed_dimension (G : Int) (d : List Nat) :
    G*occupied d - squares d ≤ (G-1)*(boxes d*G-occupied d) := by
  have aux := extra_nonneg (G-1) d
  rw [extra_expand] at aux
  have e : squares d - (2*(G-1)+1)*occupied d + boxes d*(G-1)*(G-1+1) =
      (G-1)*(boxes d*G-occupied d) - (G*occupied d - squares d) := by grind
  omega

/-- 给出测量频率的整分子和分母关系，推出不含除法的反演公式。 -/
theorem invert (d : List Nat) (G x y z w : Int) (hn : 0 < occupied d)
    (hx : x*(occupied d*G)=y*squares d)
    (hz : z*(occupied d*occupied d)=w*squares d) :
    x*w*G = z*y*occupied d := by
  apply Int.eq_of_mul_eq_mul_left (a := occupied d) (by omega)
  calc
    _ = w * (x*(occupied d*G)) := by grind
    _ = y * (z*(occupied d*occupied d)) := by rw [hx,hz];grind
    _ = _ := by grind

/-- 忽略空行会让计数平方和达到错误的均匀条件。 -/
theorem empty_row_matters :
    boxes [2,2,2] * squares [2,2,2] = occupied [2,2,2] * occupied [2,2,2] ∧
    boxes [2,2,2,0] * squares [2,2,2,0] ≠ occupied [2,2,2,0] * occupied [2,2,2,0] := by decide

private theorem cap (G : Nat) (d : List Nat) (h : ∀ x ∈ d, x ≤ G) :
    occupied d ≤ boxes d * G := by
  induction d with
  | nil => simp [occupied,boxes]
  | cons x d ih =>
    rw [List.forall_mem_cons] at h
    specialize ih h.2
    have he : occupied (x::d) = (x:Int) + occupied d := by
      simp [occupied]
    have hb : boxes (x::d) = boxes d + 1 := by simp [boxes]
    rw [he,hb,Int.add_mul,Int.one_mul]
    omega

/-- 若共缺的表少于一行，则没有空行。 -/
theorem no_empty (G : Nat) (d : List Nat) (h : ∀ x ∈ d, x ≤ G)
    (few : boxes d * G - occupied d < G) : 0 ∉ d := by
  induction d with
  | nil => simp
  | cons x d ih =>
    rw [List.forall_mem_cons] at h
    have he : occupied (x::d) = (x:Int) + occupied d := by simp [occupied]
    have hb : boxes (x::d) = boxes d + 1 := by simp [boxes]
    rw [he,hb,Int.add_mul,Int.one_mul] at few
    have hcap := cap G d h.2
    have i := ih h.2 (by omega)
    intro bad
    rcases List.mem_cons.mp bad with hx|hm
    · subst x; omega
    · exact i hm

/-- 只缺一表时，根降幅 b 满足 b(LG-b)=(G-1)(2L-1)。这里在任意交换环
    检查带残差的无条件恒等式，允许应用时 b 为无理数。不负责正根的选择与极限。 -/
theorem defect_remainder {R : Type} [Lean.Grind.CommRing R] (G L b : R) :
    (2*(G-1)-G*b) * (L*G*G-2*(G-1)-G*b) =
    (G-1)*(G-2)*(G-2) + G*G*((G-1)*(2*L-1)-b*(L*G-b)) := by
  grind

/-- 单缺表相位噪声上界的算术步骤。s,t 是两组字符的个数，d/C 为静态迹距离，
    e/C 为两迹距离之差乘 G−1。给定两种投影测试的不等式，结论为 2e ≤ C。 -/
theorem phase_cap (s t d e C : Nat) (hs : 0 < s) (ht : 0 < t)
    (mass : (s+t)*d ≤ t*C) (pos : s*e ≤ t*d) (neg : t*e ≤ s*d) :
    2*e ≤ C := by
  have hplus : 0 < s+t := by omega
  have h : (s+t)*e ≤ d*(s+t) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm d s,Nat.mul_comm d t];omega
  by_cases hst : t ≤ s
  · have a : e ≤ d := by
      rw [Nat.mul_comm d (s+t)] at h
      exact Nat.le_of_mul_le_mul_left h hplus
    have b := Nat.mul_le_mul_left C hst
    rw [Nat.mul_comm C t,Nat.mul_comm C s] at b
    have h2 : (s+t)*(2*e) ≤ (s+t)*C := by
      have h1 := Nat.mul_le_mul_left (s+t) a
      rw [Nat.add_mul s t C]
      rw [Nat.mul_left_comm]
      omega
    exact Nat.le_of_mul_le_mul_left h2 hplus
  · have h1 := Nat.mul_le_mul_left (s+t) neg
    rw [Nat.mul_left_comm (s+t) t e,Nat.mul_left_comm (s+t) s d] at h1
    have h2 := Nat.mul_le_mul_left s mass
    rw [Nat.mul_left_comm s t C] at h2
    have h3 := Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) ht
    have h4 := Nat.mul_le_mul_right C (Nat.le_of_lt (Nat.lt_of_not_le hst))
    have h5 : (s+t)*(2*e) ≤ (s+t)*C := by
      rw [Nat.mul_left_comm,Nat.add_mul s t C]
      omega
    exact Nat.le_of_mul_le_mul_left h5 hplus

end Density
