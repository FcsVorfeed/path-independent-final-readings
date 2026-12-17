import HistoryTest
import WireMoves
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace Observable
variable {I K H : Type} [DecidableEq I] [Fintype K] [DecidableEq K]

def phase (a b : Bool) : ℂ := if a && b then -1 else 1

/-- 每个掩码是各个时空线位上独立的一位选择。 -/
def signs (label : I → K → Bool) (a : K → Bool) (i : I) : ℂ :=
  ∏ k, phase (a k) (label i k)

omit [DecidableEq I] [DecidableEq K] in
theorem sign_one (label : I → K → Bool) (a : K → Bool) (i : I) :
    conj (signs label a i) * signs label a i = 1 := by
  unfold signs
  rw [map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  cases a k <;> cases label i k <;> simp [phase]

omit [DecidableEq I] in
theorem sign_toggle (label : I → K → Bool) (a : K → Bool) (k : K) (i : I) :
    signs label (toggle k a) i =
      (if label i k then (-1:ℂ) else 1) * signs label a i := by
  unfold signs
  have eq : (∏ j ∈ Finset.univ.erase k, phase (toggle k a j) (label i j)) =
      ∏ j ∈ Finset.univ.erase k, phase (a j) (label i j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [toggle,(Finset.mem_erase.mp hj).1]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun j => phase (a j) (label i j))
      (Finset.mem_univ k),eq,← mul_assoc]
  congr 1
  simp only [toggle,if_true]
  cases a k <;> cases label i k <;> simp [phase]

omit [DecidableEq I] in
theorem distinct_cancel {label : I → K → Bool} (separate : Function.Injective label)
    (i j : I) (ne : i ≠ j) :
    ∑ a, conj (signs label a i) * signs label a j = 0 := by
  have diff : ∃ k, label i k ≠ label j k := by
    by_contra h
    apply ne
    exact separate (funext fun k => Classical.byContradiction (fun p => h ⟨k,p⟩))
  obtain ⟨k,h⟩ := diff
  let e : (K → Bool) ≃ (K → Bool) :=
    ⟨toggle k, toggle k, toggle_twice k, toggle_twice k⟩
  let f := fun a => conj (signs label a i) * signs label a j
  have pair : ∀ a, f (e a) = - f a := by
    intro a
    change conj (signs label (toggle k a) i) * signs label (toggle k a) j = _
    unfold f
    rw [sign_toggle, sign_toggle]
    cases hi : label i k <;> cases hj : label j k <;> simp_all
  have t := Equiv.sum_comp e f
  simp only [pair, Finset.sum_neg_distrib] at t
  change (∑ a, f a) = 0
  have q : (2 : ℂ) * (∑ a, f a) = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp t
  exact (mul_eq_zero.mp q).resolve_left two_ne_zero

theorem signs_balanced {label : I → K → Bool} (separate : Function.Injective label) :
    Balanced (signs label) := by
  intro i j
  by_cases e : i = j
  · subst j
    simp [sign_one]
  · rw [if_neg e]
    exact distinct_cancel separate i j e

omit [DecidableEq I] in
theorem sign_probe [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {label : I → K → Bool} (separate : Function.Injective label) (v : I → H) :
    energy (marked (signs label) v) =
    (Fintype.card (K → Bool) : ℝ) ^ 2 * energy v := by
  classical
  exact two_probe (signs_balanced separate) v

end Observable