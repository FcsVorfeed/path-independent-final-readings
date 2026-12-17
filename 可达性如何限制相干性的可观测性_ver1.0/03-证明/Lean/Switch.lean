import Masks
import Mathlib.Tactic.FinCases
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Observable.Switch

abbrev Bits := Fin 3 → Bool
/-- 前四条支路任意，第五位由总奇性决定。 -/
abbrev Odd := Bits × Bool

def fifth (y : Odd) : Bool := !(y.1 0 ^^ y.1 1 ^^ y.1 2 ^^ y.2)

def unit (k : Fin 5) : Odd := (fun i => decide (i.val = k.val), decide (k.val = 3))

def z (y : Odd) : Bits := fun i => y.1 i ^^ y.2

def partner (y : Odd) : Odd := (fun i => !y.1 i, !y.2)

def code (y : Odd) : Odd := (z y,y.2)

theorem true_units (k : Fin 5) :
    fifth (unit k) = decide (k.val = 4) := by
  fin_cases k <;> decide

theorem separate_units : Function.Injective (fun k => z (unit k)) := by
  intro i j eq
  change z (unit i) = z (unit j) at eq
  have h : (z (unit i) 0,z (unit i) 1,z (unit i) 2) =
           (z (unit j) 0,z (unit j) 1,z (unit j) 2) := by rw [eq]
  clear eq
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem fifth_same (y : Odd) : fifth (partner y) = fifth y := by
  simp only [partner,fifth]
  cases y.1 0 <;> cases y.1 1 <;> cases y.1 2 <;> cases y.2 <;> rfl

theorem partner_differs (y : Odd) :
    (∀ i, (partner y).1 i ≠ y.1 i) ∧ (partner y).2 ≠ y.2 := by
  simp [partner]

theorem flip_code (y : Odd) : code (code y) = y := by
  apply Prod.ext
  · funext i
    simp [code,z]
  · rfl

def recode : Odd ≃ Odd := ⟨code,code,flip_code,flip_code⟩

theorem z_partner (y : Odd) : z (partner y) = z y := by
  funext i
  simp only [z,partner]
  cases y.1 i <;> cases y.2 <;> rfl

theorem same_label (y w : Odd) : z y = z w ↔ w = y ∨ w = partner y := by
  constructor
  · intro eq
    by_cases h : w.2 = y.2
    · exact Or.inl (recode.injective (Prod.ext eq.symm h))
    · have q : w.2 = !y.2 := by
        revert h
        cases w.2 <;> cases y.2 <;> decide
      exact Or.inr (recode.injective (Prod.ext (eq.symm.trans (z_partner y).symm) q))
  · rintro (rfl | rfl)
    · rfl
    · exact (z_partner _).symm

theorem twice {R : Type} [AddCommMonoid R] (f : Bits → R) :
    ∑ y : Odd, f (z y) = ∑ x : Bits, (f x + f x) := by
  change (∑ y : Odd, f (recode y).1) = _
  rw [Equiv.sum_comp recode (fun y => f y.1), Fintype.sum_prod_type]
  simp [two_nsmul]

theorem bit_count : Fintype.card Bits = 8 := by simp [Bits]

theorem odd_count : Fintype.card Odd = 16 := by simp [Odd]

def amp (x : Bits) (y : Odd) : ℂ := signs id x (z y)

theorem gram_B (y w : Odd) :
    ∑ x : Bits, conj (amp x y) * amp x w =
      if w = y ∨ w = partner y then (8:ℂ) else 0 := by
  have eq := signs_balanced (Function.injective_id (α := Bits)) (z y) (z w)
  simp only [same_label] at eq
  simpa [amp] using eq

theorem gram_B_one (j k : Fin 5) :
    ∑ x : Bits, conj (amp x (unit j)) * amp x (unit k) =
      if j = k then (8:ℂ) else 0 := by
  have eq := signs_balanced (Function.injective_id (α := Bits)) (z (unit j)) (z (unit k))
  have q : z (unit j) = z (unit k) ↔ j = k := separate_units.eq_iff
  simp only [q] at eq
  simpa [amp] using eq

theorem swap (x w : Bits) : signs id x w = signs id w x := by
  apply Finset.prod_congr rfl
  intro i _
  cases hx : x i <;> cases hw : w i <;> simp [phase,hx,hw]

theorem gram_A_five (x x' : Bits) :
    ∑ y : Odd, conj (amp x y) * amp x' y =
      if x = x' then (16:ℂ) else 0 := by
  rw [show (fun y => conj (amp x y) * amp x' y) =
         (fun y => conj (signs id (z y) x) * signs id (z y) x') from
      funext (fun y => by simp only [amp,swap x (z y),swap x' (z y)])]
  rw [twice (fun w => conj (signs id w x) * signs id w x'), Finset.sum_add_distrib]
  have eq := signs_balanced (Function.injective_id (α := Bits)) x x'
  rw [bit_count] at eq
  rw [eq]
  split <;> norm_num

end Observable.Switch