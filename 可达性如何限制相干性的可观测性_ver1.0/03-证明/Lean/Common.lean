import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open Module
namespace Observable.Common

variable {A B C : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ C]

/-- 列向量是旧列。以乙区的共轭正交族作投影，落入时猜相干。
    此量是该投影的概率差乘旧列数。 -/
def oldGain (X : B →ₗ[ℂ] A) {n : ℕ} (b : Fin n → B) : ℝ :=
  (∑ j, ‖X (b j)‖ ^ 2) - n

/-- Xs 与 Ys 分别是旧列和新增列矩阵的伴随。新一轮测量甲区的正交族，
    落入时猜对角来源。c 是总列数除以甲区维数。返回概率差乘总列数。 -/
def fullGain (Xs : A →ₗ[ℂ] B) (Ys : A →ₗ[ℂ] C) (c : ℝ) {n : ℕ} (a : Fin n → A) : ℝ :=
  c * n - ∑ i, (‖Xs (a i)‖ ^ 2 + ‖Ys (a i)‖ ^ 2)

def adjointPair (X : B →ₗ[ℂ] A) (Xs : A →ₗ[ℂ] B) : Prop :=
  ∀ (a : A) (b : B), ⟪Xs a, b⟫_ℂ = ⟪a, X b⟫_ℂ

/-- 在新增列伴随的核里取正交基，其在旧列伴随下的像空间足够容纳第一轮投影。 -/
theorem joint_tests (X : B →ₗ[ℂ] A) (Xs : A →ₗ[ℂ] B) (Ys : A →ₗ[ℂ] C)
    (hX : adjointPair X Xs) (c : ℝ) (hc : 1 ≤ c) :
    ∃ (n t : ℕ) (a : Fin n → A) (b : Fin t → B),
      Orthonormal ℂ a ∧ Orthonormal ℂ b ∧ t ≤ n ∧
      (↑(finrank ℂ A - finrank ℂ C) : ℝ) * (c - 1) ≤
        oldGain X b + fullGain Xs Ys c a := by
  let K := LinearMap.ker Ys
  let L := Submodule.map Xs K
  let e := stdOrthonormalBasis ℂ K
  let f := stdOrthonormalBasis ℂ L
  let a := fun i => (e i : A)
  let b := fun j => (f j : B)
  have h₁ : Orthonormal ℂ a := e.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have h₂ : Orthonormal ℂ b := f.orthonormal.comp_linearIsometry L.subtypeₗᵢ
  have hdim : finrank ℂ L ≤ finrank ℂ K := K.finrank_map_le Xs
  refine ⟨finrank ℂ K, finrank ℂ L, a, b, h₁, h₂, hdim, ?_⟩
  have hK : finrank ℂ A - finrank ℂ C ≤ finrank ℂ K := by
    have eq := Ys.finrank_range_add_finrank_ker
    have le := (LinearMap.range Ys).finrank_le
    dsimp [K]
    omega
  have zero : ∀ i, Ys (a i) = 0 := fun i => (e i).property
  have row : ∀ i, ‖Xs (a i)‖ ^ 2 = ∑ j, ‖⟪a i, X (b j)⟫_ℂ‖ ^ 2 := by
    intro i
    let r : L := ⟨Xs (a i), a i, (e i).property, rfl⟩
    have z := f.sum_sq_norm_inner_left r
    simp_rw [← hX (a i)]
    exact z.symm
  have bound : (∑ i, ‖Xs (a i)‖ ^ 2) ≤ ∑ j, ‖X (b j)‖ ^ 2 := by
    simp_rw [row]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun j _ => h₁.sum_inner_products_le (X (b j)))
  have u : (finrank ℂ L : ℝ) ≤ finrank ℂ K := by exact_mod_cast hdim
  have v := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hK) (sub_nonneg.mpr hc)
  simp only [oldGain, fullGain, zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  linarith


def oldRate (X : B →ₗ[ℂ] A) {n : ℕ} (b : Fin n → B) : ℝ :=
  1/2 + oldGain X b / (2 * finrank ℂ B)

def newRate (Xs : A →ₗ[ℂ] B) (Ys : A →ₗ[ℂ] C) {n : ℕ} (a : Fin n → A) : ℝ :=
  let M : ℝ := (finrank ℂ B : ℝ) + finrank ℂ C
  1/2 + fullGain Xs Ys (M / finrank ℂ A) a / (2 * M)

/-- 第一轮取相干投影，第二轮取对角投影，两轮用的是同一个 X 和它的伴随。
    不需要先证明一般测量的最优式，就能给出加权下界。 -/
theorem weighted (X : B →ₗ[ℂ] A) (Xs : A →ₗ[ℂ] B) (Ys : A →ₗ[ℂ] C)
    (hX : adjointPair X Xs) (k : ℕ) (pos : 0 < k)
    (hd : finrank ℂ A = 3*k) (hm : finrank ℂ B = 2*k) (hr : finrank ℂ C = 2*k) :
    ∃ (n t : ℕ) (a : Fin n → A) (b : Fin t → B),
      Orthonormal ℂ a ∧ Orthonormal ℂ b ∧
      19/36 ≤ oldRate X b / 3 + 2 * newRate Xs Ys a / 3 := by
  obtain ⟨n,t,a,b,ha,hb,_,h⟩ := joint_tests X Xs Ys hX (4/3) (by norm_num)
  refine ⟨n,t,a,b,ha,hb,?_⟩
  have pp : (0:ℝ) < k := by exact_mod_cast pos
  have sub : finrank ℂ A - finrank ℂ C = k := by omega
  rw [sub] at h
  have ratio : ((finrank ℂ B : ℝ) + finrank ℂ C) / finrank ℂ A = 4/3 := by
    rw [hm,hr,hd]
    push_cast
    field_simp
    ring
  simp only [oldRate, newRate, ratio]
  rw [hm,hr]
  push_cast
  field_simp
  linarith

theorem worst_of_two {p q : ℝ} (bound : 19/36 ≤ p/3 + 2*q/3) :
    19/36 ≤ max p q ∧ (max p q = 19/36 ↔ p = 19/36 ∧ q = 19/36) := by
  have a := le_max_left p q
  have b := le_max_right p q
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact max_self _

theorem unavoidable (X : B →ₗ[ℂ] A) (Xs : A →ₗ[ℂ] B) (Ys : A →ₗ[ℂ] C)
    (hX : adjointPair X Xs) (k : ℕ) (pos : 0 < k)
    (hd : finrank ℂ A = 3*k) (hm : finrank ℂ B = 2*k) (hr : finrank ℂ C = 2*k)
    {p q : ℝ} (old : ∀ (n : ℕ) (b : Fin n → B), Orthonormal ℂ b → oldRate X b ≤ p)
    (new : ∀ (n : ℕ) (a : Fin n → A), Orthonormal ℂ a → newRate Xs Ys a ≤ q) :
    1/12 ≤ (p-1/2) + 2*(q-1/2) ∧ 19/36 ≤ max p q ∧
    (max p q = 19/36 ↔ p = 19/36 ∧ q = 19/36) := by
  obtain ⟨n,t,a,b,ha,hb,h⟩ := weighted X Xs Ys hX k pos hd hm hr
  have h' : 19/36 ≤ p/3 + 2*q/3 := by linarith [old t b hb, new n a ha]
  exact ⟨by linarith, worst_of_two h'⟩

end Observable.Common
