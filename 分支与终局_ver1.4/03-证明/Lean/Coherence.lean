import Counting

/- Combinatorial core of coherent correction. A "selected" mask describes
   the internal wires available for subsequent observation. No physical
   postulates, Born probabilities or analytic trace-norm estimates are assumed
   or proved here. They are treated independently in the paper and Python. -/
set_option autoImplicit false
open EdgeLift Counting
namespace Coherence
variable {V E : Type}

def zero : Wires E := ⟨fun _ => false, false⟩

theorem cancel_left (a b : Wires E) : translate a b = zero ↔ a = b := by
  constructor
  · intro eq
    have := congrArg (translate a) eq
    rw [twice] at this
    have id : translate a zero = a := by cases a; simp [translate,zero]
    exact (this.trans id).symm
  · rintro rfl; simp [translate,zero]

theorem exchange (a b : Wires E) : translate a b = translate b a := by
  simp [translate, Bool.xor_comm]

/-- Compare everything that gets traced out, including the output wire. -/
def outside (seen : E → Bool) (a : Wires E) : Wires E :=
  ⟨fun e => if seen e then false else a.bit e,a.output⟩

theorem outside_add (seen : E → Bool) (a b : Wires E) :
    outside seen (translate a b) = translate (outside seen a) (outside seen b) := by
  simp only [outside,translate]
  congr 1
  funext e
  cases seen e <;> simp

variable [DecidableEq V] (g : Graph V E)

def kernel (seen : E → Bool) (c : Wires E) :=
  syndrome g c = (fun _ => false) ∧ outside seen c = zero

theorem same_block (seen : E → Bool) (a b : Wires E) :
    kernel g seen (translate a b) ↔
     syndrome g a = syndrome g b ∧ outside seen a = outside seen b := by
  have bit (x y : Bool) : (x ^^ y) = false ↔ x = y := by cases x <;> cases y <;> decide
  unfold kernel
  rw [outside_add,cancel_left]
  exact and_congr (by simp only [funext_iff, add_syndrome, bit]) Iff.rfl

/-- Any solution pair differing only on the selected wires yields an
    even-degree mask there. Conversely any such mask pairs every solution. -/
theorem off_diagonal (seen : E → Bool) (a : Wires E) :
    (∃ b, b ≠ a ∧ syndrome g b = syndrome g a ∧ outside seen b = outside seen a) ↔
    (∃ c, c ≠ zero ∧ kernel g seen c) := by
  constructor
  · rintro ⟨b,ne,same⟩
    exact ⟨translate b a,mt (cancel_left b a).mp ne, (same_block g seen b a).mpr same⟩
  · rintro ⟨c,ne,h⟩
    have k : kernel g seen (translate (translate a c) a) := by
      rw [exchange (translate a c) a,twice]; exact h
    refine ⟨translate a c, ?_, (same_block g seen _ _).mp k⟩
    intro eq
    have z := (cancel_left (translate a c) a).mpr eq
    rw [exchange (translate a c) a,twice] at z
    exact ne z

/-- A syndrome-dependent translation is a bijection of the source fibre to
    the target fibre. Applying the correction twice here means using the SAME
    recorded correction both times, not repeating the measurement. -/
theorem maps_fibres (corr : Wires E) (fromBit toBit : V → Bool)
    (ok : ∀ v, syndrome g corr v = (fromBit v ^^ toBit v)) (a : Wires E) :
    (syndrome g (translate corr a) = toBit ↔ syndrome g a = fromBit) ∧
    translate corr (translate corr a) = a := by
  refine ⟨?_,twice corr a⟩
  have each (v : V) :
      syndrome g (translate corr a) v = toBit v ↔ syndrome g a v = fromBit v := by
    rw [add_syndrome,ok]
    cases fromBit v <;> cases toBit v <;> cases syndrome g a v <;> decide
  simp only [funext_iff,each]

/-- The correction may be chosen using the measured syndrome only. -/
theorem correction_exists [DecidableEq E] (hc : Connected g) (fromBit toBit : V → Bool) :
    ∃ corr, ∀ a, syndrome g (translate corr a) = toBit ↔ syndrome g a = fromBit := by
  obtain ⟨corr,h⟩ := realizable g hc (fun v => fromBit v ^^ toBit v)
  exact ⟨corr,fun a => (maps_fibres g corr fromBit toBit (congrFun h) a).1⟩

/-- For a fixed outside word and node syndrome, the number of inside
    completions is independent of the chosen reference word. -/
def key (seen : E → Bool) (a : Wires E) := (syndrome g a, outside seen a)

theorem equal_blocks [DecidableEq E] [DecidableEq ((V → Bool) × Wires E)]
    (seen : E → Bool) (a : Wires E) :
    multiplicity (allWires g) (key g seen) (key g seen a) =
    multiplicity (allWires g) (key g seen) (key g seen zero) := by
  apply equal_via (allWires_unique g) (allWires_cover g) _ _ _ (translate a) (twice a)
  intro s
  have k (x y : Wires E) : key g seen x = key g seen y ↔ kernel g seen (translate x y) := by
    rw [same_block]
    simp [key]
  rw [k,k]
  have z (x : Wires E) : translate zero x = x := by cases x; simp [translate, zero]
  rw [z]

#print axioms same_block
#print axioms off_diagonal
#print axioms maps_fibres
#print axioms correction_exists
#print axioms equal_blocks
end Coherence
