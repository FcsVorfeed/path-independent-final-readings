import Mathlib.Analysis.InnerProductSpace.PiL2
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace Observable

variable {I A H : Type} [Fintype I] [Fintype A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- 每条完整历史的未归一化向量包括终局线位和装置的所有隐形自由度。
    此处允许任意有限向量族，归一化和是否同一终局交由应用端处理。 -/
def energy (v : I → H) : ℝ := ∑ i, ∑ j, ‖⟪v i,v j⟫_ℂ‖ ^ 2
def collision (v : I → H) : ℝ := ∑ i, ‖v i‖ ^ 4

theorem diag_fourth (u : H) : ‖⟪u,u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 4 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, ← pow_mul]

theorem gap (v : I → H) [DecidableEq I] :
    energy v = collision v +
    ∑ i, ∑ j ∈ Finset.univ.erase i, ‖⟪v i,v j⟫_ℂ‖ ^ 2 := by
  unfold energy collision
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), diag_fourth]

theorem collision_le (v : I → H) : collision v ≤ energy v := by
  classical
  rw [gap]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem zero_gap_iff (v : I → H) :
    energy v = collision v ↔ Pairwise fun i j => ⟪v i,v j⟫_ℂ = 0 := by
  classical
  rw [gap, add_eq_left]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  constructor
  · intro h i j ne
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp (h i (Finset.mem_univ _))
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero
      (hk j (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)))
  · intro h i _
    refine Finset.sum_eq_zero ?_
    intro j hj
    have eq := h (Finset.mem_erase.mp hj).1.symm
    simp [eq]

/-- 正交相位码的条件，不要求 I 占满全部编码空间。 -/
def Balanced [DecidableEq I] (z : A → I → ℂ) : Prop :=
  ∀ i j, ∑ a, conj (z a i) * z a j =
    if i = j then (Fintype.card A : ℂ) else 0

def marked (z : A → I → ℂ) (v : I → H) (a : A) : H :=
  ∑ i, z a i • v i

theorem transform_norm [DecidableEq I] {z : A → I → ℂ} (balanced : Balanced z)
    (u : I → ℂ) :
    ∑ a, ‖∑ i, z a i * u i‖ ^ 2 = (Fintype.card A : ℝ) * ∑ i, ‖u i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
    map_sum, map_mul, Finset.sum_mul_sum,Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm, Fintype.sum_eq_single i]
  · have t : ∀ a, conj (z a i) * conj (u i) * (z a i * u i) =
         (conj (z a i) * z a i) * (conj (u i) * u i) := by intro a; ac_rfl
    simp only [t,← Finset.sum_mul,balanced i i,if_true]
  · intro j ne
    have t : ∀ a, conj (z a i) * conj (u i) * (z a j * u j) =
         (conj (z a i) * z a j) * (conj (u i) * u j) := by intro a; ac_rfl
    simp only [t,← Finset.sum_mul,balanced i j,if_neg ne.symm,zero_mul]

theorem probe_sum [DecidableEq I] {z : A → I → ℂ} (balanced : Balanced z) (v : I → H)
    (w : H) : ∑ a, ‖⟪w,marked z v a⟫_ℂ‖ ^ 2 =
      (Fintype.card A : ℝ) * ∑ i, ‖⟪w,v i⟫_ℂ‖ ^ 2 := by
  simpa only [marked,inner_sum,inner_smul_right] using
    transform_norm balanced (fun i => ⟪w,v i⟫_ℂ)

/-- 两个独立相位标记所得末向量的内积模方之和。除以标记数平方即为期望。 -/
theorem two_probe [DecidableEq I] {z : A → I → ℂ} (balanced : Balanced z) (v : I → H) :
    energy (marked z v) = (Fintype.card A : ℝ) ^ 2 * energy v := by
  unfold energy
  simp only [probe_sum balanced v]
  rw [← Finset.mul_sum, Finset.sum_comm, pow_two, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [norm_inner_symm (marked z v _) (v i)]
  exact probe_sum balanced v _

end Observable