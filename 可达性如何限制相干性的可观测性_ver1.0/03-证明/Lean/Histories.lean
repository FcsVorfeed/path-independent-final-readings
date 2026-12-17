import Incoming
import HistoryTest
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace Observable
variable {X : Type} [Fintype X] {R : X → X → Prop}
    {M : X → Type} [∀ x, NormedAddCommGroup (M x)]
    [∀ x, InnerProductSpace ℂ (M x)] {F : Forward R M} {p : X → X → ℝ}

/-- 只假设各分支上模长平方按正概率缩放，归一化后推出保内积。 -/
theorem same_parent {x y : X} (law : FixedChances F p) (e : R x y)
    {u v : M x} (orth : ⟪u,v⟫_ℂ = 0) : ⟪F.B x y u,F.B x y v⟫_ℂ = 0 := by
  obtain ⟨pos,h⟩ := law x y e
  let c : ℂ := ↑(Real.sqrt (p x y))
  have cn : ‖c‖ = Real.sqrt (p x y) := by
    rw [show c = ((Real.sqrt (p x y)) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have c0 : ‖c‖ ≠ 0 := by rw [cn]; exact ne_of_gt (Real.sqrt_pos.mpr pos)
  have isIso : ∀ w : M x, ‖(c⁻¹ • F.B x y) w‖ = ‖w‖ := by
    intro w
    have q : ‖F.B x y w‖ = ‖c‖ * ‖w‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      rw [h, mul_pow, cn,Real.sq_sqrt (le_of_lt pos)]
    rw [LinearMap.smul_apply, norm_smul,norm_inv,q,inv_mul_cancel_left₀ c0]
  let G : M x →ₗᵢ[ℂ] M y := ⟨c⁻¹ • F.B x y, isIso⟩
  have eq := (G.inner_map_map u v).trans orth
  change ⟪c⁻¹ • F.B x y u, c⁻¹ • F.B x y v⟫_ℂ = 0 at eq
  have a : c⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mp c0)
  rw [inner_smul_left,inner_smul_right] at eq
  exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr a))).resolve_left a

/-- 依次投影到每步的基表时得到的未归一化记忆向量。
    过去结点按最近一步在最前的顺序记录。 -/
inductive Branch (F : Forward R M) {root : X} (u0 : M root) :
    ∀ x, List X → M x → Prop where
  | start : Branch F u0 root [] u0
  | step {x y : X} {r : List X} {u : M x} :
      Branch F u0 x r u → R x y → Branch F u0 y (x::r) (F.B x y u)

variable {root : X} {u0 : M root}

theorem branch_nonzero (loss : NoKernel F) (start : u0 ≠ 0)
    {x : X} {r : List X} {u : M x} (hu : Branch F u0 x r u) : u ≠ 0 := by
  induction hu with
  | start => exact start
  | step _ e ih =>
    intro h
    exact ih (loss _ _ e (h.trans (map_zero _).symm))

theorem distinct_histories (single : SparseOverlap R) (law : FixedChances F p)
    {x : X} {r : List X} {u : M x} (hu : Branch F u0 x r u)
    {s : List X} {v : M x} (hv : Branch F u0 x s v)
    (len : r.length = s.length) (different : r ≠ s) :
    ⟪u,v⟫_ℂ = 0 := by
  induction hu generalizing s with
  | start =>
    cases hv with
    | start => exact False.elim (different rfl)
    | step => simp at len
  | @step x y r u hu xy ih =>
    cases hv with
    | start => simp at len
    | @step z _ s v hv zy =>
      by_cases eq : x = z
      · subst z
        apply same_parent law xy
        exact ih hv (Nat.succ.inj len) (fun h => different (congrArg (List.cons x) h))
      · exact one_output_orthogonal F eq (fun _ a b => single eq a b xy zy) u v

theorem branch_zero_gap (single : SparseOverlap R) (law : FixedChances F p)
    {I : Type} [Fintype I] {x : X} {r : I → List X} {v : I → M x}
    (all : ∀ i, Branch F u0 x (r i) (v i)) (lengths : ∀ i j, (r i).length = (r j).length)
    (unique : Function.Injective r) : energy v = collision v := by
  rw [zero_gap_iff]
  intro i j ne
  exact distinct_histories single law (all i) (all j) (lengths i j) (fun h => ne (unique h))

end Observable