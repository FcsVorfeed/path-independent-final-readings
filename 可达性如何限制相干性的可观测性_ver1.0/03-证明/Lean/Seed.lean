import HistoryTest
import Mathlib.Tactic.Linarith
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace Observable.Seed
variable {A H : Type} [Fintype A] [Fintype H] [DecidableEq H]

/-- 使用一个可见位的两个读数，z 是它们的逐种子相位比。
    要求对所有隐藏读数的比值，按程序概率加权后标准正交。 -/
def ratios (p : A → ℝ) (z : A → H → ℂ) : Prop :=
  ∀ i j, ∑ a, (p a : ℂ) * (conj (z a i) * z a j) = if i = j then 1 else 0

theorem square {p : A → ℝ} {z : A → H → ℂ} (bal : ratios p z)
    (u : H → ℂ) :
    ∑ a, p a * ‖∑ i, z a i * u i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
    map_sum, map_mul, Finset.sum_mul_sum,Complex.ofReal_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm, Fintype.sum_eq_single i]
  · have t : ∀ a, (p a : ℂ) * (conj (z a i) * conj (u i) * (z a i * u i)) =
         ((p a : ℂ) * (conj (z a i) * z a i)) * (conj (u i) * u i) := by intro a; ac_rfl
    simp only [t,← Finset.sum_mul,bal i i,if_true,one_mul]
  · intro j ne
    have t : ∀ a, (p a : ℂ) * (conj (z a i) * conj (u i) * (z a j * u j)) =
         ((p a : ℂ) * (conj (z a i) * z a j)) * (conj (u i) * u j) := by intro a; ac_rfl
    simp only [t,← Finset.sum_mul,bal i j,if_neg ne.symm,zero_mul]

theorem mass [Nonempty H] {p : A → ℝ} {z : A → H → ℂ} (bal : ratios p z)
    (pos : ∀ a, 0 ≤ p a) (modulus : ∀ a i, ‖z a i‖ = 1) (a : A) :
    (Fintype.card H : ℝ) * p a ≤ 1 := by
  have h : p a * ‖∑ i, z a i * conj (z a i)‖ ^ 2 ≤ ∑ i, ‖conj (z a i)‖ ^ 2 := by
    rw [← square bal (fun i => conj (z a i))]
    exact Finset.single_le_sum (f := fun b => p b * ‖∑ i, z b i * conj (z a i)‖ ^ 2)
      (fun b _ => mul_nonneg (pos b) (sq_nonneg _)) (Finset.mem_univ a)
  have e : ∀ i, z a i * conj (z a i) = 1 := by
    intro i
    rw [mul_comm,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,modulus]
    norm_num
  simp [e,modulus] at h
  have card : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_left₀ card).mp
  nlinarith

theorem first_bit (m : ℕ) {p : A → ℝ} (χ : A → Bool → (Fin m → Bool) → ℂ)
    (pos : ∀ a, 0 ≤ p a) (modulus : ∀ a b i, ‖χ a b i‖ = 1)
    (bal : ratios p (fun a i => χ a false i * conj (χ a true i))) (a : A) :
    (2:ℝ)^m * p a ≤ 1 := by
  have norm : ∀ a i, ‖χ a false i * conj (χ a true i)‖ = 1 := by
    intro b i
    simp [modulus]
  have bound := mass bal pos norm a
  simpa [Fintype.card_fun] using bound

end Observable.Seed
