import Packing
import WireMoves
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace Observable

variable {X : Type} [Fintype X] {R : X → X → Prop}
    {M : X → Type} [∀ x, NormedAddCommGroup (M x)] [∀ x, InnerProductSpace ℂ (M x)]

/-- 不同父线态的正交加上单个输入块的保内积，给出整个非停机输入的保内积。
    停机态不作为下一步的输入，外部读出时刻固定。 -/
theorem total_inner (F : Forward R M) (norm : Preserves F)
    (u v : ∀ x, M x) (stop : ∀ x, (¬∃ y, R x y) → u x = 0) :
    (∑ y, ⟪∑ x, F.B x y (u x), ∑ z, F.B z y (v z)⟫_ℂ) = ∑ x, ⟪u x, v x⟫_ℂ := by
  classical
  simp only [sum_inner, inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm, Fintype.sum_eq_single x]
  · by_cases hx : ∃ y, R x y
    · exact norm x hx (u x) (v x)
    · simp [stop x hx]
  · intro z ne
    exact F.separate z x ne (u z) (v x)

variable [DecidableRel R] [DecidableEq X]
    {g : X → ℕ} {L : ℕ} {root : X}

def Graded (R : X → X → Prop) (g : X → ℕ) (root : X) (L : ℕ) : Prop :=
  g root = 0 ∧ (∀ x, g x ≤ L) ∧ ∀ x y, R x y → g y = g x + 1

def count (R : X → X → Prop) [DecidableRel R] (root : X) (g : X → ℕ) (x : X) :=
  paths R root (g x) x

theorem root_count (gr : Graded R g root L) :
    count R root g root = 1 := by
  simp [count,gr.1,paths]

theorem counts_room (gr : Graded R g root L) : Room R (count R root g) := by
  intro y
  unfold count
  cases h : g y with
  | zero =>
    have n : IsEmpty {x // R x y} := ⟨by
      intro x
      have hy := gr.2.2 x.1 y x.2
      omega⟩
    simp
  | succ n =>
    rw [paths]
    apply Finset.sum_le_sum
    intro x _
    have eq := gr.2.2 x.1 y x.2
    have f : g x.1 = n := by omega
    rw [f]

theorem counts_extend (gr : Graded R g root L) {x y : X} (e : R x y) :
    count R root g x ≤ count R root g y := by
  apply le_trans _ (counts_room gr y)
  exact Finset.single_le_sum (f := fun z : {z // R z y} => count R root g z.1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨x,e⟩ : {z // R z y}))

theorem bound_sinks (gr : Graded R g root L) {m : ℕ}
    (sinks : ∀ y, (¬∃ z, R y z) → count R root g y ≤ m)
    (x : X) : count R root g x ≤ m := by
  suffices h : ∀ k y, L ≤ g y + k → count R root g y ≤ m from h L x (by omega)
  intro k
  induction k with
  | zero =>
    intro y endLevel
    apply sinks
    rintro ⟨z,e⟩
    have hz := gr.2.1 z
    have e' := gr.2.2 y z e
    omega
  | succ k ih =>
    intro y rest
    by_cases h : ∃ z, R y z
    · obtain ⟨z,e⟩ := h
      apply le_trans (counts_extend gr e) (ih z ?_)
      have e' := gr.2.2 y z e
      omega
    · exact sinks y h

def Budget (R : X → X → Prop) (root : X) (p : X → X → ℝ) (m : ℕ) : Prop :=
  ∃ d : X → ℕ, 1 ≤ d root ∧ (∀ x, d x ≤ m) ∧
    ∃ F : Forward R (fun x => Bank (d x)), Preserves F ∧ FixedChances F p

/-- m 是维数，不是比特数。预算可实现给定正转移律，恰当且仅当每个停机
    线态的前史条数不超过 m。 -/
theorem exact_memory (gr : Graded R g root L) (single : SparseOverlap R)
    {p : X → X → ℝ} (prob : Stochastic R p) (m : ℕ) :
    Budget R root p m ↔ ∀ y, (¬∃ z, R y z) → count R root g y ≤ m := by
  constructor
  · rintro ⟨d,init,cap,F,_,law⟩ y _
    have ini : 1 ≤ Module.finrank ℂ (Bank (d root)) := by
      simpa only [Bank,finrank_euclideanSpace_fin] using init
    have ca : ∀ x, Module.finrank ℂ (Bank (d x)) ≤ m := by
      simpa only [Bank,finrank_euclideanSpace_fin] using cap
    exact memory_lower F single law root ini ca (g y) y
  · intro h
    exact ⟨count R root g, le_of_eq (root_count gr).symm,
      bound_sinks gr h, (exact_capacity single _ prob).mp (counts_room gr)⟩

theorem wire_exact {E V : Type} [DecidableEq E] [DecidableEq V]
    (G : Wiring R E V) (simple : Simple G) (gr : Graded R g root L)
    {p : X → X → ℝ} (prob : Stochastic R p) (m : ℕ) :
    Budget R root p m ↔ ∀ y, (¬∃ z, R y z) → count R root g y ≤ m :=
  exact_memory gr (simple_overlap G simple) prob m

end Observable