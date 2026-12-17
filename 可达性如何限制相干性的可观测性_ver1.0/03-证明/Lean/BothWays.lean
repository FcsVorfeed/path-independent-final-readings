import Common
set_option autoImplicit false
noncomputable section
namespace Observable.Access

/-- 各线独立抽取。位串按照概率列表的顺序给出。 -/
def mean : List ℝ → (List Bool → ℝ) → ℝ
  | [], f => f []
  | p :: ps, f => (1-p)*mean ps (fun l => f (false::l)) + p*mean ps (fun l => f (true::l))

def rising (f : List Bool → ℝ) : Prop :=
  ∀ x y, List.Forall₂ (fun a b => a ≤ b) x y → f x ≤ f y

def legal (ps : List ℝ) : Prop := ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1

theorem tail {ps : List ℝ} {p : ℝ} (h : legal (p::ps)) : legal ps :=
  fun q hq => h q (List.mem_cons_of_mem p hq)

theorem same (l : List Bool) : List.Forall₂ (fun a b => a ≤ b) l l := by
  induction l with
  | nil => exact .nil
  | cons a _ ih => exact .cons (le_refl a) ih

theorem restrict {f : List Bool → ℝ} (h : rising f) (b : Bool) :
    rising (fun l => f (b::l)) :=
  fun _ _ hxy => h _ _ (.cons (le_refl b) hxy)

theorem compare {ps : List ℝ} (hp : legal ps) {f g : List Bool → ℝ}
    (h : ∀ l, f l ≤ g l) : mean ps f ≤ mean ps g := by
  induction ps generalizing f g with
  | nil => exact h []
  | cons p ps ih =>
    have k := hp p List.mem_cons_self
    simp only [mean]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (ih (tail hp) (fun l => h (false :: l))) (sub_nonneg.mpr k.2))
      (mul_le_mul_of_nonneg_left (ih (tail hp) (fun l => h (true :: l))) k.1)

theorem monotone_first {ps : List ℝ} (hp : legal ps) {f : List Bool → ℝ} (hf : rising f) :
    mean ps (fun l => f (false::l)) ≤ mean ps (fun l => f (true::l)) :=
  compare hp (fun l => hf _ _ (.cons (by decide) (same l)))

theorem harris {ps : List ℝ} (hp : legal ps) {f g : List Bool → ℝ}
    (hf : rising f) (hg : rising g) :
    mean ps f * mean ps g ≤ mean ps (fun l => f l * g l) := by
  induction ps generalizing f g with
  | nil => exact le_rfl
  | cons p ps ih =>
    have k := hp p List.mem_cons_self
    have k₀ : 0 ≤ 1-p := sub_nonneg.mpr k.2
    have h₀ := mul_le_mul_of_nonneg_left
      (ih (tail hp) (restrict hf false) (restrict hg false)) k₀
    have h₁ := mul_le_mul_of_nonneg_left
      (ih (tail hp) (restrict hf true) (restrict hg true)) k.1
    have d := mul_nonneg (mul_nonneg k.1 k₀)
      (mul_nonneg (sub_nonneg.mpr (monotone_first (tail hp) hf))
                  (sub_nonneg.mpr (monotone_first (tail hp) hg)))
    simp only [mean]
    linarith only [d,h₀,h₁]

theorem opposite {x y a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hx : x ≤ a*(1-b)) (hy : y ≤ b*(1-a)) :
    Real.sqrt x + Real.sqrt y ≤ 1 ∧ min x y ≤ 1/4 := by
  have na : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have nb : 0 ≤ 1-b := sub_nonneg.mpr hb.2
  have h₁ := Real.sq_sqrt ha.1
  have h₂ := Real.sq_sqrt hb.1
  have h₃ := Real.sq_sqrt na
  have h₄ := Real.sq_sqrt nb
  have bound := add_le_add (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
  rw [Real.sqrt_mul ha.1,Real.sqrt_mul hb.1] at bound
  have lemma₁ := sq_nonneg (Real.sqrt a - Real.sqrt (1-b))
  have lemma₂ := sq_nonneg (Real.sqrt b - Real.sqrt (1-a))
  constructor
  · linarith
  · rcases le_total a b with e | e
    · have v := mul_le_mul_of_nonneg_left e ha.1
      exact le_trans (min_le_left _ _) (by linarith [sq_nonneg (a - 1/2)])
    · have v := mul_le_mul_of_nonneg_left e hb.1
      exact le_trans (min_le_right _ _) (by linarith [sq_nonneg (b - 1/2)])

theorem both_directions {ps : List ℝ} (hp : legal ps) {f g : List Bool → ℝ}
    (hf : rising f) (hg : rising g)
    (ha : 0 ≤ mean ps f ∧ mean ps f ≤ 1)
    (hb : 0 ≤ mean ps g ∧ mean ps g ≤ 1)
    {x y : ℝ}
    (hx : x ≤ mean ps f - mean ps (fun l => f l * g l))
    (hy : y ≤ mean ps g - mean ps (fun l => f l * g l)) :
    Real.sqrt x + Real.sqrt y ≤ 1 ∧ min x y ≤ 1/4 := by
  have k := harris hp hf hg
  exact opposite ha hb (by linarith) (by linarith)

end Observable.Access
