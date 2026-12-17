import Switch
import Mathlib.Tactic.Linarith
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Observable.Switch

def oneSet : Finset Bits := Finset.univ.image (fun j => z (unit j))

theorem one_size : oneSet.card = 5 := by
  unfold oneSet
  rw [Finset.card_image_of_injective _ separate_units]
  simp

/-- 甲区在无归一化 Walsh 向量上的作用。对角相干项在这里已求和。 -/
theorem gram_A_one (x a : Bits) :
    ∑ y : Bits, (∑ j : Fin 5, amp x (unit j) * conj (amp y (unit j))) * signs id y a =
      if a ∈ oneSet then (8:ℂ) * signs id x a else 0 := by
  simp only [Finset.sum_mul,amp,mul_assoc]
  rw [Finset.sum_comm]
  have col : ∀ b : Bits, ∑ y : Bits, conj (signs id y b) * signs id y a =
      if b = a then (8:ℂ) else 0 := by
    intro b
    simpa using signs_balanced (Function.injective_id (α := Bits)) b a
  simp_rw [← Finset.mul_sum, col]
  by_cases h : a ∈ oneSet
  · rw [if_pos h]
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    rw [Fintype.sum_eq_single j]
    · simp [mul_comm]
    · intro k ne
      have diff : z (unit k) ≠ z (unit j) := fun e => ne (separate_units e)
      simp [diff]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have diff : z (unit j) ≠ a := fun e => h (Finset.mem_image.mpr ⟨j,hj,e⟩)
    simp [diff]

theorem gram_B_pair (y : Odd) (f : Odd → ℂ) :
    ∑ w : Odd, (∑ x : Bits, conj (amp x y) * amp x w) * f w =
      8 * (f y + f (partner y)) := by
  have ne : partner y ≠ y := fun e => (partner_differs y).2 (congrArg Prod.snd e)
  have split : ∀ w, (if w = y ∨ w = partner y then (8:ℂ) else 0) * f w =
      (if w = y then 8 * f y else 0) + (if w = partner y then 8 * f (partner y) else 0) := by
    intro w
    by_cases h : w = y
    · subst w
      simp [Ne.symm ne]
    · by_cases hh : w = partner y
      · subst w
        simp [ne]
      · simp [h,hh]
  simp only [gram_B, split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

variable {I : Type} [Fintype I] [DecidableEq I]

def test (q : I → ℝ) := ∀ i, 0 ≤ q i ∧ q i ≤ 1
def pay (s : Finset I) (q : I → ℝ) : ℝ :=
  ((∑ i ∈ s, q i) / s.card + 1 - (∑ i, q i) / Fintype.card I) / 2

theorem diagonal_opt (s : Finset I) (hs : 0 < s.card) :
    (∀ q : I → ℝ, test q → pay s q ≤ 1 - (s.card:ℝ)/(2*Fintype.card I)) ∧
    (∃ q : I → ℝ, test q ∧ pay s q = 1 - (s.card:ℝ)/(2*Fintype.card I)) := by
  have hle : (s.card : ℝ) ≤ Fintype.card I := by exact_mod_cast Finset.card_le_univ s
  have pos : (0:ℝ) < s.card := by exact_mod_cast hs
  have pp := lt_of_lt_of_le pos hle
  constructor
  · intro q hq
    have sub : ∑ i ∈ s, q i ≤ ∑ i, q i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hq i).1)
    have bound : ∑ i ∈ s, q i ≤ (s.card:ℝ) := by
      calc
        _ ≤ ∑ _i ∈ s, (1:ℝ) := Finset.sum_le_sum fun i _ => (hq i).2
        _ = _ := by simp
    unfold pay
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr bound),
      mul_nonneg pos.le (sub_nonneg.mpr sub)]
  · let q : I → ℝ := fun i => if i ∈ s then 1 else 0
    have restricted : ∑ i ∈ s, q i = (s.card:ℝ) := by simp [q]
    have total : ∑ i, q i = (s.card:ℝ) := by
      simp only [q,← Finset.sum_filter]
      simp
    refine ⟨q, fun i => ?_, ?_⟩
    · unfold q
      split <;> norm_num
    · rw [pay, restricted, total]
      field_simp
      ring

def plusSet : Finset Odd := Finset.univ.image (fun v : Bits => (v,false))
theorem plus_size : plusSet.card = 8 := by
  have i : Function.Injective (fun v : Bits => (v,false)) := fun _ _ h => congrArg Prod.fst h
  rw [plusSet, Finset.card_image_of_injective _ i]
  simp

def best (s : Finset I) (p : ℝ) :=
  (∀ q, test q → pay s q ≤ p) ∧ ∃ q, test q ∧ pay s q = p

theorem four_numbers :
    best oneSet (11/16) ∧ best (Finset.univ : Finset (Fin 5)) (1/2) ∧
    best (Finset.univ : Finset Bits) (1/2) ∧ best plusSet (3/4) := by
  have a := diagonal_opt oneSet (by rw [one_size]; decide)
  have b := diagonal_opt (Finset.univ : Finset (Fin 5)) (by simp)
  have c := diagonal_opt (Finset.univ : Finset Bits) (by simp)
  have d := diagonal_opt plusSet (by rw [plus_size]; decide)
  norm_num [one_size,plus_size,best] at *
  exact ⟨a,b,c,d⟩

end Observable.Switch