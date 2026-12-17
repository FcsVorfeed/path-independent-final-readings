import HistoryTest
import Mathlib.Tactic.Linarith
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace Observable.Triangle
variable {V H J A : Type} [Fintype V] [Fintype H] [Fintype J]

def OrthCols [DecidableEq J] (B : V → H → J → ℂ) (R : H → J → ℝ) : Prop :=
  ∀ h i j, ∑ v, conj (B v h i) * B v h j = if i = j then (R h i : ℂ) else 0

omit [Fintype H] in
theorem column_square [DecidableEq J] {B : V → H → J → ℂ} {R : H → J → ℝ}
    (o : OrthCols B R) (h : H) (z : J → ℂ) :
    ∑ v, ‖∑ j, B v h j * z j‖ ^ 2 = ∑ j, R h j * ‖z j‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    map_sum, map_mul, Finset.sum_mul_sum, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Fintype.sum_eq_single i]
  · have eq : ∀ v, conj (B v h i) * conj (z i) * (B v h i * z i) =
        (conj (B v h i) * B v h i) * (conj (z i) * z i) := by intro v; ac_rfl
    simp only [eq, ← Finset.sum_mul, o h i i, if_true]
  · intro j ne
    have eq : ∀ v, conj (B v h i) * conj (z i) * (B v h j * z j) =
        (conj (B v h i) * B v h j) * (conj (z i) * z j) := by intro v; ac_rfl
    simp only [eq, ← Finset.sum_mul, o h i j, if_neg ne.symm, zero_mul]

def keep (B : V → H → J → ℂ) (R : H → J → ℝ) (P : V → ℝ) (δ : ℝ)
    (w : V) (h : H) (j : J) : ℂ :=
  if R h j ≤ δ * P w then B w h j else 0

def partialGram (B C : V → H → J → ℂ) (v w : V) (h : H) : ℂ :=
  ∑ j, B v h j * conj (C w h j)

def sumSigned (z : A → H → ℂ) (B C : V → H → J → ℂ) (v w : V) (a : A) : ℂ :=
  ∑ h, z a h * partialGram B C v w h

omit [Fintype V] in
/-- v 在上三角的左边。概率有序，右侧被删去就迫使左侧也被删去。 -/
theorem split {P : V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (B : V → H → J → ℂ) (R : H → J → ℝ)
    (v w : V) (ord : P v ≤ P w) (z : A → H → ℂ) (a : A) :
    let G := keep B R P δ
    sumSigned z B B v w a =
      sumSigned z (B-G) (B-G) v w a + sumSigned z B G v w a := by
  dsimp only [sumSigned, partialGram]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hw : R h j ≤ δ * P w
  · simp [keep,hw]
  · have hv : ¬ R h j ≤ δ * P v := fun h => hw (h.trans (mul_le_mul_of_nonneg_left ord hδ))
    simp [keep,hw,hv]

omit [Fintype H] in
/-- 不求任何跨 h 的正交性。列范数和截断条件一起控制每个 h 的上界。 -/
theorem one_hidden [DecidableEq J] {B : V → H → J → ℂ} {R : H → J → ℝ} (o : OrthCols B R)
    (P : V → ℝ) (δ : ℝ) (w : V) (h : H) (hp : 0 ≤ δ * P w) :
    ∑ v, ‖partialGram B (keep B R P δ) v w h‖ ^ 2 ≤
    (δ * P w) * ∑ j, ‖B w h j‖ ^ 2 := by
  unfold partialGram
  rw [column_square o h (fun j => conj (keep B R P δ w h j)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hr : R h j ≤ δ * P w
  · simp only [keep,if_pos hr, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  · simp only [keep,if_neg hr,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    exact mul_nonneg hp (sq_nonneg _)

variable [Fintype A] [DecidableEq H] [DecidableEq J] [LinearOrder V]

def relative (χ : A → V → H → ℂ) (v w : V) (a : A) (h : H) : ℂ :=
  χ a v h * conj (χ a w h)

def rectangle (χ : A → V → H → ℂ) : Prop :=
  ∀ v w, v < w → Balanced (relative χ v w)

/-- 庚九分母是右行概率。只对严格上三角计费。 -/
def cost (χ : A → V → H → ℂ) (B : V → H → J → ℂ) (R : H → J → ℝ)
    (P : V → ℝ) (δ : ℝ) (a : A) (w : V) : ℝ :=
  (∑ v ∈ Finset.univ.filter (· < w),
    ‖sumSigned (relative χ v w) B (keep B R P δ) v w a‖ ^ 2) / P w

theorem price_of_column {B : V → H → J → ℂ} {R : H → J → ℝ}
    {P : V → ℝ} {δ : ℝ} {χ : A → V → H → ℂ}
    (o : OrthCols B R) (hχ : rectangle χ) (hδ : 0 ≤ δ) (w : V) (hp : 0 < P w)
    (mass : ∑ h, ∑ j, ‖B w h j‖ ^ 2 = P w) :
    ∑ a, cost χ B R P δ a w ≤ (Fintype.card A : ℝ) * δ * P w := by
  let G := keep B R P δ
  let T := Finset.univ.filter (· < w)
  have h₁ : ∀ h, ∑ v ∈ T, ‖partialGram B G v w h‖ ^ 2 ≤
      δ * P w * ∑ j, ‖B w h j‖ ^ 2 := by
    intro h
    refine le_trans ?_ (one_hidden o P δ w h (mul_nonneg hδ hp.le))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun _ _ _ => sq_nonneg _)
  have h₂ : (∑ v ∈ T, ∑ h, ‖partialGram B G v w h‖ ^ 2) ≤ δ * P w * P w := by
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum (fun h _ => h₁ h)) ?_
    rw [← Finset.mul_sum,mass]
  have each : ∀ v ∈ T, (∑ a, ‖sumSigned (relative χ v w) B G v w a‖ ^ 2) =
      (Fintype.card A : ℝ) * ∑ h, ‖partialGram B G v w h‖ ^ 2 := by
    intro v hv
    exact transform_norm (hχ v w (Finset.mem_filter.mp hv).2) (partialGram B G v w)
  unfold cost
  rw [← Finset.sum_div, div_le_iff₀ hp, Finset.sum_comm]
  rw [Finset.sum_congr (s₁ := T) rfl each, ← Finset.mul_sum]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₂
    (Nat.cast_nonneg (α := ℝ) (Fintype.card A))

theorem total_weight {B : V → H → J → ℂ} {R : H → J → ℝ}
    {P : V → ℝ} {δ : ℝ} {χ : A → V → H → ℂ}
    (o : OrthCols B R) (hχ : rectangle χ) (hδ : 0 ≤ δ) (hp : ∀ w, 0 < P w)
    (mass : ∀ w, ∑ h, ∑ j, ‖B w h j‖ ^ 2 = P w) (total : ∑ w, P w = 1) :
    ∑ a, ∑ w, cost χ B R P δ a w ≤ (Fintype.card A : ℝ) * δ := by
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (fun w _ =>
    price_of_column o hχ hδ w (hp w) (mass w))) ?_
  rw [← Finset.mul_sum,total,mul_one]

end Observable.Triangle
