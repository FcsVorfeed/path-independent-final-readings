import HistoryTest
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace Observable
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def rows (a : I → J → ℂ) (i : I) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (a i)

theorem energy_expand (a : I → J → ℂ) :
    (energy (rows a) : ℂ) =
    ∑ i, ∑ j, ∑ k, ∑ l, (conj (a j k) * a i k) * (a j l * conj (a i l)) := by
  simp only [energy, Complex.ofReal_sum, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, PiLp.inner_apply, rows,
    RCLike.inner_apply, map_sum, map_mul, starRingEnd_apply,
    star_star, Finset.sum_mul_sum]

theorem swap_groups {G : Type} [AddCommMonoid G] (f : I → I → J → J → G) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm (f := fun l i => ∑ j, f i j k l)]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- 同一振幅表按行或列求格拉姆矩阵，两者的平方和相等。 -/
theorem energy_transpose (a : I → J → ℂ) :
    energy (rows a) = energy (rows (fun j i => a i j)) := by
  apply Complex.ofReal_injective
  rw [energy_expand, energy_expand, swap_groups]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ac_rfl

theorem mass_transpose (a : I → J → ℂ) :
    ∑ i, ‖rows a i‖ ^ 2 = ∑ j, ‖rows (fun j i => a i j) j‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq,rows]
  exact Finset.sum_comm

/-- 维数界用未归一化向量，允许某几条历史的权重为零。 -/
theorem frame_bound (v : I → EuclideanSpace ℂ J) :
    (∑ i, ‖v i‖ ^ 2) ^ 2 ≤ (Fintype.card J : ℝ) * energy v := by
  let a := fun i j => v i j
  let w := rows (fun j i => a i j)
  change (∑ i, ‖rows a i‖ ^ 2) ^ 2 ≤ (Fintype.card J : ℝ) * energy (rows a)
  rw [mass_transpose a, energy_transpose a]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1:ℝ))
    (fun j => ‖w j‖ ^ 2)
  have h : (∑ j, ‖w j‖ ^ 2) ^ 2 ≤ (Fintype.card J : ℝ) * collision w := by
    simpa [collision,←pow_mul] using cs
  exact le_trans h (mul_le_mul_of_nonneg_left (collision_le w) (Nat.cast_nonneg _))

theorem grouped_bound (v : K → I → EuclideanSpace ℂ J) :
    ∑ t, (∑ i, ‖v t i‖ ^ 2) ^ 2 ≤ (Fintype.card J : ℝ) * ∑ t, energy (v t) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => frame_bound (v t)

end Observable