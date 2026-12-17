import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
set_option autoImplicit false
namespace Observable.Certificate

/-- Rust 的整倍平移除法，s 为二元约束是否不满足。 -/
def rounded (x y s : ℕ) : ℕ :=
  x + (y*6561 + 14641*(600000000000000 - s*x) + 159999) / 160000
    - 14641*(600000000000000/160000)

theorem arithmetic (x y s : ℕ) (hx : x ≤ 2^49) (hy : y ≤ 2^49)
    (bit : s=0 ∨ s=1) :
    let num := y*6561 + 14641*(600000000000000 - s*x) + 159999
    let value := (160000-14641*s)*x + 6561*y
    s*x ≤ 600000000000000 ∧ num < 2^64 ∧
    x + num / 160000 < 2^64 ∧
    14641*(600000000000000/160000) ≤ x + num / 160000 ∧
    value ≤ 160000 * rounded x y s ∧
    160000 * rounded x y s < value + 160000 := by
  dsimp [rounded]
  rcases bit with rfl | rfl <;> simp only [zero_mul,one_mul,mul_zero,mul_one,Nat.sub_zero] <;> omega

noncomputable section
def mark (d : ℕ) : ℝ := if d=0 then 1 else 0
def P (d : ℕ) : ℝ := 1 - 1 / (2*(2:ℝ)^d)
def good (k major : ℕ) : ℝ := if k=0 ∧ 16≤major then 1 else 0
def bad (major : ℕ) : ℝ := if major≤15 then 1 else 0

theorem cost (d k : ℕ) (le : d≤k) :
    mark d - ((2:ℝ)^k - 2^d) ≤ mark k ∧
    P k ≤ P d + ((2:ℝ)^k - 2^d)/4 := by
  have hp : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have pp : (0:ℝ) < 2^d := by positivity
  have hi : (2:ℝ)^d ≤ 2^k := pow_le_pow_right₀ (by norm_num) le
  by_cases eq : d=k
  · simp [eq]
  have hk : (2:ℝ) ≤ 2^k := by
    calc
      _ = (2:ℝ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · have nz : k ≠ 0 := by omega
    simp only [mark,if_neg nz]
    split
    · subst d; norm_num; linarith
    · linarith
  · have A : 2 ≤ (2:ℝ)^k*2^d := by nlinarith
    have B := mul_nonneg (sub_nonneg.mpr A) (sub_nonneg.mpr hi)
    have kp : (0:ℝ)<2^k := by positivity
    unfold P
    field_simp
    nlinarith

theorem union (d k major : ℕ) (le : d≤k) :
    mark d - ((2:ℝ)^k - 2^d) - bad major ≤ good k major := by
  refine le_trans (sub_le_sub (cost d k le).1 (le_refl (bad major))) ?_
  have same : major ≤ 15 ↔ ¬ 16 ≤ major := by omega
  unfold mark bad good
  by_cases a : k=0 <;> by_cases b : 16≤major <;> norm_num [a,b,same]

variable {I : Type} [Fintype I]

/-- w 是任意非负权重。两个区域可以相关，甚至不必在相同概率下产生。
    不等式只用标出的单点阶关系和四个有限和界。 -/
theorem nested (w : I → ℝ) (pos : ∀ i, 0≤w i) (d k major : I → ℕ)
    (le : ∀ i, d i ≤ k i)
    (e : ∑ i, w i * 2^(d i) ≥ 10090686881028/10000000000000)
    (z : ∑ i, w i * mark (d i) ≥ 9999390532278/10000000000000)
    (first : ∑ i, w i * 2^(k i) ≤ 284809388020818/281474976710656)
    (second : ∑ i, w i * bad (major i) ≤ 9731850855/10000000000000) :
    996188347572/1000000000000 < ∑ i, w i * good (k i) (major i) := by
  have a := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (union (d i) (k i) (major i) (le i)) (pos i))
  simp only [mul_sub, Finset.sum_sub_distrib] at a
  linarith

theorem mean_upper (w : I → ℝ) (pos : ∀ i, 0≤w i) (d k : I → ℕ)
    (le : ∀ i, d i ≤ k i)
    (e : ∑ i, w i * 2^(d i) ≥ 10090686881028/10000000000000)
    (first : ∑ i, w i * 2^(k i) ≤ 284809388020818/281474976710656)
    (base : ∑ i, w i * P (d i) ≤ 5000197590506/10000000000000) :
    ∑ i, w i * P (k i) < 500714139193/1000000000000 := by
  have a := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (cost (d i) (k i) (le i)).2 (pos i))
  simp only [mul_add, mul_div_assoc', mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_div] at a
  linarith

theorem high_score (major : ℕ) (ok : 16≤major) :
    1-(1:ℝ)/131072 ≤ P major := by
  have h : (131072:ℝ) ≤ 2*2^major := by
    have a : (2:ℝ)^16 ≤ 2^major := pow_le_pow_right₀ (by norm_num) ok
    norm_num at a
    linarith
  exact sub_le_sub_left (one_div_le_one_div_of_le (by norm_num) h) _
end
end Observable.Certificate