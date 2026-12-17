import Mathlib.Analysis.InnerProductSpace.PiL2

/- 证明对象是分层有向图上一步的复线性分块和任意长度的历史计数。
   结点包含时刻。一个块可以只在到达该线态的有效记忆空间上定义。 -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Module

namespace Observable

variable {X : Type} [Fintype X] (R : X → X → Prop)

def SparseOverlap : Prop :=
  ∀ ⦃x z y w : X⦄, x ≠ z → R x y → R z y → R x w → R z w → y = w

variable (M : X → Type) [∀ x, NormedAddCommGroup (M x)]
    [∀ x, InnerProductSpace ℂ (M x)]

/-- U 在各有效记忆空间上的分块。到无边处为零。
不同前态对应正交输入，整个输出的内积也为零。
下界只用这两项和每根允许边上的单射性，不预设记忆中的路线已经正交。 -/
structure Forward where
  B : ∀ x y, M x →ₗ[ℂ] M y
  legal : ∀ x y, ¬R x y → B x y = 0
  separate : ∀ (x z : X), x ≠ z → ∀ (u : M x) (v : M z),
    ∑ y, ⟪B x y u, B z y v⟫_ℂ = 0

variable {R M}

def NoKernel (F : Forward R M) : Prop :=
  ∀ x y, R x y → Function.Injective (F.B x y)

def FixedChances (F : Forward R M) (p : X → X → ℝ) : Prop :=
  ∀ x y, R x y → 0 < p x y ∧
    ∀ u : M x, ‖F.B x y u‖ ^ 2 = p x y * ‖u‖ ^ 2

theorem chances_noKernel {F : Forward R M} {p : X → X → ℝ}
    (law : FixedChances F p) : NoKernel F := by
  intro x y e
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  obtain ⟨pos, h⟩ := law x y e
  specialize h u
  rw [hu, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt pos)
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz)

/-- 两个不同输入只共享一个输出时，内积和里恰好只剩这一项。 -/
theorem one_output_orthogonal (F : Forward R M) {x z y : X}
    (ne : x ≠ z) (only : ∀ w, R x w → R z w → w = y) (u : M x) (v : M z) :
    ⟪F.B x y u, F.B z y v⟫_ℂ = 0 := by
  have a := F.separate x z ne u v
  rw [Fintype.sum_eq_single y] at a
  · exact a
  · intro w nw
    by_cases l : R x w
    · have r : ¬ R z w := fun r => nw (only w l r)
      simp [F.legal z w r]
    · simp [F.legal x w l]

variable [DecidableRel R]

def collect (F : Forward R M) (y : X) :
    ((x : {x // R x y}) → M x.1) →ₗ[ℂ] M y where
  toFun u := ∑ x : {x // R x y}, F.B x.1 y (u x)
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum]

theorem incoming_injective (F : Forward R M) (single : SparseOverlap R)
    (loss : NoKernel F) (y : X) : Function.Injective (collect F y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u zero
  change ∑ x : {x // R x y}, F.B x.1 y (u x) = 0 at zero
  funext x
  have h : ⟪F.B x.1 y (u x), ∑ i : {i // R i y}, F.B i.1 y (u i)⟫_ℂ = 0 := by
    rw [zero, inner_zero_right]
  rw [inner_sum, Fintype.sum_eq_single x] at h
  · apply loss x.1 y x.2
    rw [inner_self_eq_zero.mp h]
    simp
  · intro i ine
    have ne : x.1 ≠ i.1 := fun e => ine (Subtype.ext e.symm)
    exact one_output_orthogonal F ne (fun _ a b => single ne a b x.2 i.2) (u x) (u i)

variable [∀ x, FiniteDimensional ℂ (M x)]

theorem incoming_bound (F : Forward R M) (single : SparseOverlap R)
    (loss : NoKernel F) (y : X) :
    ∑ x : {x // R x y}, finrank ℂ (M x.1) ≤ finrank ℂ (M y) := by
  rw [← Module.finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_injective (incoming_injective F single loss y)

variable (R) [DecidableEq X]

/-- 根到 y 恰 n 步的全部历史条数。把不同前一态的历史分开计数。 -/
def paths (root : X) : ℕ → X → ℕ
  | 0, y => if root = y then 1 else 0
  | n + 1, y => ∑ x : {x // R x y}, paths root n x.1

variable {R}

theorem history_lower (F : Forward R M) (single : SparseOverlap R)
    (loss : NoKernel F) (root : X) (initial : 1 ≤ finrank ℂ (M root))
    (n : ℕ) (y : X) : paths R root n y ≤ finrank ℂ (M y) := by
  induction n generalizing y with
  | zero =>
    simp only [paths]
    split
    · subst y; exact initial
    · exact Nat.zero_le _
  | succ n ih =>
    rw [paths]
    exact le_trans (Finset.sum_le_sum (fun i _ => ih i.1)) (incoming_bound F single loss y)

theorem memory_lower (F : Forward R M) (single : SparseOverlap R)
    {p : X → X → ℝ} (law : FixedChances F p)
    (root : X) (initial : 1 ≤ finrank ℂ (M root)) {m : ℕ}
    (capacity : ∀ x, finrank ℂ (M x) ≤ m) (n : ℕ) (y : X) : paths R root n y ≤ m :=
  le_trans (history_lower F single (chances_noKernel law) root initial n y) (capacity y)

end Observable