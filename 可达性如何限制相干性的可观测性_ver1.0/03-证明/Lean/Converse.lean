import Budget
import Histories
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace Observable

variable {X : Type} [Fintype X] {R : X → X → Prop}
    {M : X → Type} [∀ x, NormedAddCommGroup (M x)] [∀ x, InnerProductSpace ℂ (M x)]
    {F : Forward R M} {p : X → X → ℝ} {root : X} {u0 : M root}
    {g : X → ℕ} {L : ℕ}

def PrefixSet (F : Forward R M) {root : X} (u0 : M root) (x : X) : Set (M x) :=
  {u | ∃ r, Branch F u0 x r u}

def Tested (F : Forward R M) {root : X} (u0 : M root) (p : X → X → ℝ) : Prop :=
  ∀ x y, R x y → 0 < p x y ∧
    ∀ u ∈ PrefixSet F u0 x, ‖F.B x y u‖ ^ 2 = p x y * ‖u‖ ^ 2

def Saturated (F : Forward R M) {root : X} (u0 : M root) : Prop :=
  ∀ x, Submodule.span ℂ (PrefixSet F u0 x) = ⊤

def TerminalOrth (F : Forward R M) {root : X} (u0 : M root) : Prop :=
  ∀ x, (¬∃ y, R x y) → ∀ {r s : List X} {u v : M x},
    Branch F u0 x r u → Branch F u0 x s v → r ≠ s → ⟪u, v⟫_ℂ = 0

theorem branch_unique {x : X} {r : List X} {u v : M x} (a : Branch F u0 x r u)
    (b : Branch F u0 x r v) : u = v := by
  induction a with
  | start => cases b; rfl
  | step _ _ ih =>
    cases b with
    | step c _ => rw [ih c]

theorem branch_clock (gr : Graded R g root L) {x : X} {r : List X} {u : M x}
    (a : Branch F u0 x r u) : r.length = g x := by
  induction a with
  | start => exact gr.1.symm
  | step _ e ih => simp [ih,gr.2.2 _ _ e]

/-- 后缀共同继续。若末端历史彼此正交，任一点的不同到达历史已经正交。 -/
theorem prefix_backwards (gr : Graded R g root L) (iso : Preserves F)
    (orth : TerminalOrth F u0) (k : ℕ) (x : X) (cap : L ≤ g x + k)
    {r s : List X} {u v : M x} (a : Branch F u0 x r u) (b : Branch F u0 x s v)
    (ne : r ≠ s) : ⟪u, v⟫_ℂ = 0 := by
  induction k generalizing x r s with
  | zero =>
    apply orth x _ a b ne
    rintro ⟨y,e⟩
    have i := gr.2.2 x y e
    have j := gr.2.1 y
    omega
  | succ k ih =>
    by_cases hx : ∃ y, R x y
    · rw [← iso x hx]
      apply Finset.sum_eq_zero
      intro y _
      by_cases e : R x y
      · have i := gr.2.2 x y e
        exact ih y (by omega) (.step a e) (.step b e)
          (fun eq => ne (List.cons.inj eq).2)
      · simp [F.legal x y e]
    · exact orth x hx a b ne

theorem prefix_inner (gr : Graded R g root L) (iso : Preserves F)
    (orth : TerminalOrth F u0) (tests : Tested F u0 p)
    {x y : X} (e : R x y) {u v : M x} (a : u ∈ PrefixSet F u0 x)
    (b : v ∈ PrefixSet F u0 x) :
    ⟪F.B x y u, F.B x y v⟫_ℂ = (p x y : ℂ) * ⟪u,v⟫_ℂ := by
  obtain ⟨r,hr⟩ := a
  obtain ⟨s,hs⟩ := b
  by_cases same : r = s
  · subst s
    have eq := branch_unique hr hs
    subst v
    have h := congrArg Complex.ofReal ((tests x y e).2 u ⟨r,hr⟩)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    simpa using h
  · have i := prefix_backwards gr iso orth L x (by omega) hr hs same
    have j := prefix_backwards gr iso orth L y (by omega) (.step hr e) (.step hs e)
      (fun eq => same (List.cons.inj eq).2)
    rw [i,j,mul_zero]

/-- 监测历史全部满足规定概率，且终端历史正交，即可恢复有效张成上的强律。 -/
theorem recover_chances (gr : Graded R g root L) (iso : Preserves F)
    (orth : TerminalOrth F u0) (tests : Tested F u0 p) (full : Saturated F u0) :
    FixedChances F p := by
  intro x y e
  refine ⟨(tests x y e).1, ?_⟩
  have all : ∀ (u v : M x), ⟪F.B x y u, F.B x y v⟫_ℂ = (p x y : ℂ) * ⟪u,v⟫_ℂ := by
    intro u v
    have m : ∀ q : M x, q ∈ Submodule.span ℂ (PrefixSet F u0 x) := by
      intro q
      rw [full x]
      exact Submodule.mem_top
    refine Submodule.span_induction₂ (p := fun a b _ _ =>
      ⟪F.B x y a, F.B x y b⟫_ℂ = (p x y : ℂ) * ⟪a,b⟫_ℂ)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ (m u) (m v)
    · exact fun _ _ a b => prefix_inner gr iso orth tests e a b
    · intros; simp
    · intros; simp
    · intro a b c _ _ _ i j
      rw [map_add,inner_add_left,i,j,inner_add_left,mul_add]
    · intro a b c _ _ _ i j
      rw [map_add,inner_add_right,i,j,inner_add_right,mul_add]
    · intro a b c _ _ i
      rw [map_smul,inner_smul_left,i,inner_smul_left]
      ac_rfl
    · intro a b c _ _ i
      rw [map_smul,inner_smul_right,i,inner_smul_right]
      ac_rfl
  intro u
  specialize all u u
  apply Complex.ofReal_injective
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at all
  simpa using all

theorem strong_iff (gr : Graded R g root L) (single : SparseOverlap R)
    (iso : Preserves F) (full : Saturated F u0) :
    FixedChances F p ↔ Tested F u0 p ∧ TerminalOrth F u0 := by
  constructor
  · intro law
    refine ⟨fun x y e => ⟨(law x y e).1, fun u _ => (law x y e).2 u⟩, ?_⟩
    intro x _ r s u v a b ne
    exact distinct_histories single law a b ((branch_clock gr a).trans (branch_clock gr b).symm) ne
  · exact fun h => recover_chances gr iso h.2 h.1 full
end Observable