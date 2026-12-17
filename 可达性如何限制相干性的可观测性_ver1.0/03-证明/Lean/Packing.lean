import Incoming

/- 用真正的复欧氏空间构造按线态分块的等距映射。每条边在其父记忆空间
   上按正概率平方根缩放，随后坐标嵌入。不同前态占据后继空间中的不交槽位。 -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Module
namespace Observable

abbrev Bank (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {r s t : ℕ}

def writeAt (f : Fin r → Fin t) : Bank r →ₗ[ℂ] Bank t where
  toFun u := ∑ i, u i • EuclideanSpace.single (f i) (1 : ℂ)
  map_add' u v := by simp [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c u := by simp [PiLp.smul_apply,Finset.smul_sum,mul_smul]

theorem writeAt_inner (f : Fin r → Fin t) (hf : Function.Injective f)
    (u v : Bank r) : ⟪writeAt f u, writeAt f v⟫_ℂ = ⟪u, v⟫_ℂ := by
  change ⟪∑ i, u i • EuclideanSpace.single (f i) (1 : ℂ),
           ∑ i, v i • EuclideanSpace.single (f i) (1 : ℂ)⟫_ℂ = _
  rw [sum_inner, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum, Fintype.sum_eq_single i]
  · simp [inner_smul_left,inner_smul_right,RCLike.inner_apply,mul_comm]
  · intro j ji
    have neq : f i ≠ f j := fun e => ji (hf e).symm
    simp [inner_smul_left,inner_smul_right,EuclideanSpace.inner_single_left,
      EuclideanSpace.single_apply,neq]

theorem writeAt_orthogonal (f : Fin r → Fin t) (g : Fin s → Fin t)
    (apart : ∀ i j, f i ≠ g j) (u : Bank r) (v : Bank s) :
    ⟪writeAt f u, writeAt g v⟫_ℂ = 0 := by
  change ⟪∑ i, u i • EuclideanSpace.single (f i) (1 : ℂ),
           ∑ i, v i • EuclideanSpace.single (g i) (1 : ℂ)⟫_ℂ = _
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  simp [inner_smul_left,inner_smul_right,EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply,apart]

variable {X : Type} {R : X → X → Prop} [Fintype X] [DecidableRel R]
    {d : X → ℕ} {p : X → X → ℝ}

/-- 每个前态的全部坐标都能放进后态。 -/
def Room (R : X → X → Prop) [DecidableRel R] (d : X → ℕ) : Prop :=
  ∀ y, ∑ x : {x // R x y}, d x.1 ≤ d y

def allocations (room : Room R d) (y : X) :
    (Σ x : {x // R x y}, Fin (d x.1)) ↪ Fin (d y) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_sigma]; simpa using (room y)))

def slot (room : Room R d) {x y : X} (e : R x y) (i : Fin (d x)) : Fin (d y) :=
  allocations room y ⟨⟨x,e⟩, i⟩

theorem slot_injective (room : Room R d) {x y : X} (e : R x y) :
    Function.Injective (slot room e) := by
  intro i j eq
  have h := (allocations room y).injective eq
  exact eq_of_heq (Sigma.mk.inj h).2

theorem slots_separate (room : Room R d) {x z y : X} (ne : x ≠ z)
    (e : R x y) (g : R z y) (i : Fin (d x)) (j : Fin (d z)) :
    slot room e i ≠ slot room g j := by
  intro eq
  have h := (allocations room y).injective eq
  exact ne (congrArg Subtype.val (Sigma.mk.inj h).1)

def routing (room : Room R d) (p : X → X → ℝ) :
    Forward R (fun x => Bank (d x)) where
  B x y := if e : R x y then (↑(Real.sqrt (p x y)) : ℂ) • writeAt (slot room e) else 0
  legal x y h := dif_neg h
  separate x z ne u v := by
    apply Finset.sum_eq_zero
    intro y _
    split
    · rename_i e
      split
      · rename_i g
        simp only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,
          writeAt_orthogonal _ _ (slots_separate room ne e g),mul_zero]
      · simp
    · simp

def Stochastic (R : X → X → Prop) [DecidableRel R] (p : X → X → ℝ) : Prop :=
  (∀ x y, R x y → 0 < p x y) ∧
  ∀ x, (∃ y, R x y) → ∑ y, (if R x y then p x y else 0) = 1

theorem block_inner (room : Room R d) (prob : Stochastic R p)
    (x y : X) (u v : Bank (d x)) :
    ⟪(routing room p).B x y u, (routing room p).B x y v⟫_ℂ =
      ((if R x y then p x y else 0 : ℝ) : ℂ) * ⟪u,v⟫_ℂ := by
  by_cases e : R x y
  · simp only [routing, dif_pos e, LinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,writeAt_inner _ (slot_injective room e),if_pos e]
    rw [← mul_assoc,← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (prob.1 x y e))]
  · simp [routing,e]

theorem routing_chances (room : Room R d) (prob : Stochastic R p) :
    FixedChances (routing room p) p := by
  intro x y e
  refine ⟨prob.1 x y e, ?_⟩
  intro u
  have h := block_inner room prob x y u u
  rw [if_pos e, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow] using h

variable {M : X → Type} [∀ x, NormedAddCommGroup (M x)]
    [∀ x, InnerProductSpace ℂ (M x)]

def Preserves (F : Forward R M) : Prop :=
  ∀ x, (∃ y, R x y) → ∀ u v : M x,
    ∑ y, ⟪F.B x y u, F.B x y v⟫_ℂ = ⟪u, v⟫_ℂ

theorem routing_preserves (room : Room R d) (prob : Stochastic R p) :
    Preserves (routing room p) := by
  intro x good u v
  simp only [block_inner room prob]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, prob.2 x good, Complex.ofReal_one, one_mul]

/-- 容量不等式与正概率等距实现等价。必要性使用至多一个公共后继。 -/
theorem exact_capacity (single : SparseOverlap R) (d : X → ℕ) (prob : Stochastic R p) :
    Room R d ↔ ∃ F : Forward R (fun x => Bank (d x)), Preserves F ∧ FixedChances F p := by
  constructor
  · intro room
    exact ⟨routing room p, routing_preserves room prob, routing_chances room prob⟩
  · rintro ⟨F, _, law⟩ y
    simpa only [Bank, finrank_euclideanSpace_fin] using
      incoming_bound F single (chances_noKernel law) y

end Observable