import Std

/- Three parties, two settings each, outcomes ±1. Exact finite identities.
   A one bit in an outcome word denotes minus. For a setting it denotes Y
   rather than X. All witnesses are checked by the Lean kernel, without
   native execution. No claims about continuous dynamics or experiments.
   The paper explains positivity, normalization and Born's rule separately. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace QuantumAudit

def bit (x i : Nat) := x / (2^i) % 2
def sign (n : Nat) : Int := if n % 2 = 0 then 1 else -1
def parity (x : Nat) := sign (bit x 0 + bit x 1 + bit x 2)

/- Table t contains A0,A1,B0,B1,C0,C1 from least to most significant.
   The input and output use lexicographic ABC order (A most significant). -/
def answer (t x : Nat) :=
  4 * bit t (bit x 2) + 2 * bit t (2 + bit x 1) + bit t (4 + bit x 0)
def E (t x : Nat) := parity (answer t x)
def m0 (t : Nat) := E t 0 - E t 3 - E t 5 - E t 6
def m1 (t : Nat) := E t 1 + E t 2 + E t 4 - E t 7
def signed2 (m : Int) : Prop := m = 2 ∨ m = -2
instance : DecidablePred signed2 := fun _ => inferInstanceAs (Decidable (_ = (2:Int) ∨ _ = -2))

theorem mermin_bound : ∀ t : Fin 64, signed2 (m0 t.val) ∧ signed2 (m1 t.val) := by
  decide +kernel

def t0 (x : Nat) : Int :=
  if x = 0 then 1 else if x = 3 ∨ x = 5 ∨ x = 6 then -1 else 0
def t1 (x : Nat) : Int :=
  if x = 7 then -1 else if x = 1 ∨ x = 2 ∨ x = 4 then 1 else 0

/- Coefficients in order 1, c, s, c*s. Each table has weight
   (1 + c*m0(t)) (1 + s*m1(t))/64. Match all 8*8 joint probabilities
   after multiplying by 64. This avoids any floating-point arithmetic. -/
abbrev Quad := Int × Int × Int × Int
def coeff (x a : Nat) : Quad :=
  (List.range 64).foldl (fun (v : Quad) t =>
    if answer t x = a then
      (v.1+1, v.2.1+m0 t, v.2.2.1+m1 t, v.2.2.2+m0 t*m1 t)
    else v) (0,0,0,0)

theorem mixture_coefficients : ∀ x a : Fin 8,
    coeff x.val a.val = (8,8*parity a.val*t0 x.val,8*parity a.val*t1 x.val,0) := by
  decide +kernel

/- Gaussian integer entries of X and Y. -/
abbrev GInt := Int × Int
def cmul (z w : GInt) : GInt := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def cadd (z w : GInt) : GInt := (z.1+w.1,z.2+w.2)
def pauli (x i j : Nat) : GInt :=
  if i = j then (0,0) else if x = 0 then (1,0) else if i = 0 then (0,-1) else (0,1)
def tensor3 (x i j : Nat) : GInt :=
  let atSite := fun k => pauli (bit x k) (bit i k) (bit j k)
  cmul (atSite 2) (cmul (atSite 1) (atSite 0))
def merminOp (i j : Nat) : GInt :=
  (List.range 8).foldl (fun z x =>
    cadd z (cmul (t0 x,t1 x) (tensor3 x i j))) (0,0)

theorem mermin_operator : ∀ i j : Fin 8,
    merminOp i.val j.val = if i.val = 0 ∧ j.val = 7 then (8,0) else (0,0) := by
  decide +kernel

/- Integer-scaled real matrices. big q = 2 times the projector onto
   XXX = q, and fine a = 8 times the product X-basis projector for outcome a.
   The density matrix of GHZ+ is g/2. All denominators are powers of two. -/
abbrev Mat := Nat → Nat → Int
def mul (a b : Mat) (i j : Nat) : Int :=
  (List.range 8).foldl (fun z k => z + a i k * b k j) 0
def tr (a : Mat) : Int :=
  (List.range 8).foldl (fun z k => z + a k k) 0
def big (q : Int) (i j : Nat) : Int :=
  (if i = j then 1 else 0) + (if i+j = 7 then q else 0)
def charSign (a i : Nat) : Int :=
  sign (bit a 0 * bit i 0 + bit a 1 * bit i 1 + bit a 2 * bit i 2)
def fine (a i j : Nat) : Int := charSign a i * charSign a j
def g (i j : Nat) : Int :=
  if (i = 0 ∨ i = 7) ∧ (j = 0 ∨ j = 7) then 1 else 0
def group (F : Nat → Mat) (q : Int) (i j : Nat) : Int :=
  (List.range 8).foldl (fun z a =>
    if parity a = q then z + F a i j else z) 0

theorem same_projector : ∀ b : Fin 2, ∀ i j : Fin 8,
    let q := sign b.val
    group fine q i.val j.val = 4 * big q i.val j.val ∧
    mul (big q) (big q) i.val j.val = 2 * big q i.val j.val := by
  decide +kernel

theorem fine_projectors : ∀ a i j : Fin 8,
    mul (fine a.val) (fine a.val) i.val j.val = 8 * fine a.val i.val j.val := by
  decide +kernel

theorem fine_orthogonal : ∀ a b i j : Fin 8, a ≠ b →
    mul (fine a.val) (fine b.val) i.val j.val = 0 := by
  decide +kernel

/- In the common X-product eigenbasis, parity projection retains an entire
   square block while fine measurement retains only its diagonal.
   This entrywise comparison works for any coefficient type with a zero. -/
section Mask
variable {A : Type} [Zero A]
abbrev Entries (A : Type) := Fin 8 → Fin 8 → A

def block (q : Int) (a : Entries A) (i j : Fin 8) : A :=
  if parity i.val = q ∧ parity j.val = q then a i j else 0
def diagonal (q : Int) (a : Entries A) (i j : Fin 8) : A :=
  if parity i.val = q ∧ i = j then a i j else 0

theorem masks_equal_iff (q : Int) (a : Entries A) :
    (∀ i j, block q a i j = diagonal q a i j) ↔
    ∀ i j : Fin 8, parity i.val = q → parity j.val = q → i ≠ j → a i j = 0 := by
  constructor
  · intro h i j hi hj ne
    have eq := h i j
    rw [block, diagonal, if_pos ⟨hi,hj⟩, if_neg (fun t => ne t.2)] at eq
    exact eq
  · intro h i j
    unfold block diagonal
    by_cases hi : parity i.val = q
    · by_cases same : i = j
      · subst j
        rw [if_pos ⟨hi,hi⟩, if_pos ⟨hi,rfl⟩]
      · rw [if_neg (show ¬ (parity i.val = q ∧ i = j) from fun t => same t.2)]
        by_cases hj : parity j.val = q
        · rw [if_pos ⟨hi,hj⟩]
          exact h i j hi hj same
        · rw [if_neg (fun t => hj t.2)]
    · rw [if_neg (fun t => hi t.1), if_neg (fun t => hi t.1)]
end Mask

def sandwich (p : Mat) := mul (mul p g) p

/-- The unnormalized post-measurement matrices for q=+1 have trace one:
    (big g big)/8 = g/2, sum (fine g fine)/128 = (big 1)/8. -/
theorem two_updates : ∀ i j : Fin 8,
    sandwich (big 1) i.val j.val = 4 * g i.val j.val ∧
    group (fun a => sandwich (fine a)) 1 i.val j.val = 16 * big 1 i.val j.val := by
  decide +kernel

/-- Z all equal iff the computational string is 000 or 111.
    Compare diagonal mass and purity after restoring the factors 1/2,1/8. -/
theorem future_test :
    tr g = 2 ∧ tr (big 1) = 8 ∧
    g 0 0 + g 7 7 = 2 ∧ big 1 0 0 + big 1 7 7 = 2 ∧
    tr (mul g g) = 4 ∧ tr (mul (big 1) (big 1)) = 16 := by
  decide +kernel

#print axioms mermin_bound
#print axioms mixture_coefficients
#print axioms mermin_operator
#print axioms same_projector
#print axioms fine_projectors
#print axioms fine_orthogonal
#print axioms masks_equal_iff
#print axioms two_updates
#print axioms future_test

end QuantumAudit
