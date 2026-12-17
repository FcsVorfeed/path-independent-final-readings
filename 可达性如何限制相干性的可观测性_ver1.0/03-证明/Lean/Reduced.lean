import Masks
import Mathlib.Tactic.Linarith
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Observable.Readout

variable {I J H A B : Type}

/-- 删除仅依赖可见读数的相位，固定各经典块以后，
    静态实验的可见-隐藏振幅（不除以共同的归一化因子）。 -/
def wave [Fintype H] (tag : I → H → Bool) (x : I) (h : H → Bool) : ℂ :=
  signs id h (tag x)

theorem gram [Fintype H] [DecidableEq H] (tag : I → H → Bool) (x y : I) :
    ∑ h, conj (wave tag x h) * wave tag y h =
      if tag x = tag y then (Fintype.card (H → Bool) : ℂ) else 0 := by
  exact signs_balanced (Function.injective_id (α := H → Bool)) (tag x) (tag y)

/-- 判断原基去相干后偏迹是否相同，对应全部非对角项为零。 -/
def invisible [Fintype H] [DecidableEq H] (tag : I → H → Bool) : Prop :=
  ∀ x y, x ≠ y → ∑ h, conj (wave tag x h) * wave tag y h = 0

theorem invisible_iff [Fintype H] [DecidableEq H] (tag : I → H → Bool) :
    invisible tag ↔ Function.Injective tag := by
  constructor
  · intro h x y e
    by_contra ne
    have z := h x y ne
    rw [gram, if_pos e] at z
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) z
  · intro h x y ne
    rw [gram, if_neg (fun e => ne (h e))]

def both (f : A → I → Bool) (g : B → J → Bool) (v : A × B) : I ⊕ J → Bool :=
  Sum.elim (f v.1) (g v.2)

theorem both_iff [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty A] [Nonempty B] (f : A → I → Bool) (g : B → J → Bool) :
    invisible (both f g) ↔ Function.Injective f ∧ Function.Injective g := by
  rw [invisible_iff]
  constructor
  · intro h
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    constructor
    · intro x y e
      have z : (x,b) = (y,b) := h (by simp [both, e])
      exact congrArg Prod.fst z
    · intro x y e
      have z : (a,x) = (a,y) := h (by simp [both,e])
      exact congrArg Prod.snd z
  · rintro ⟨u,v⟩ ⟨x,y⟩ ⟨z,w⟩ eq
    exact Prod.ext (u (funext fun i => congrFun eq (.inl i)))
      (v (funext fun j => congrFun eq (.inr j)))

/-- 实际终局在甲区留下的混合，J 是末段的真实列号。
    不同列可以给出完全相同的可见字符。 -/
def reduced [Fintype I] [Fintype J] (col : J → I → Bool)
    (x y : I → Bool) : ℂ :=
  ∑ j, signs id x (col j) * conj (signs id y (col j))

theorem diagonalize [Fintype I] [DecidableEq I] [Fintype J]
    (col : J → I → Bool) (x w : I → Bool) :
    ∑ y, reduced col x y * signs id y w =
    (∑ j, if col j = w then (Fintype.card (I → Bool) : ℂ) else 0) * signs id x w := by
  simp only [reduced,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,signs_balanced (Function.injective_id (α := I → Bool)) (col j) w]
  by_cases h : col j = w
  · rw [h,if_pos rfl,mul_comm]
  · rw [if_neg h,mul_zero,zero_mul]

/-- 读到的字符若在列的像中则猜相干。
    第一项来自逐列计数。第二项是对角来源误报率的补。 -/
def columnTest [Fintype I] [DecidableEq I] [Fintype J] (col : J → I → Bool) : ℝ :=
  let hit := Finset.univ.image col
  ((∑ j, if col j ∈ hit then (1 : ℝ) else 0) / Fintype.card J +
    (1 - (hit.card:ℝ) / Fintype.card (I → Bool))) / 2

theorem column_bound [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (col : J → I → Bool) :
    1 - (Fintype.card J : ℝ) / (2 * 2 ^ Fintype.card I) ≤ columnTest col := by
  have row : ∀ j, col j ∈ Finset.univ.image col :=
    fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ _,rfl⟩
  have cap : ((Finset.univ.image col).card:ℝ) ≤ Fintype.card J := by
    exact_mod_cast (Finset.card_image_le (f := col) (s := Finset.univ))
  have h : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [columnTest,row,h]
  field_simp
  linarith

theorem eighty_wires (col : Fin 4096 → Fin 20 → Bool) :
    511 / 512 ≤ columnTest col := by
  have h := column_bound col
  norm_num at h
  linarith

end Observable.Readout
