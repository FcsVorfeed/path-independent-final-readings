import Common
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open Module
namespace Observable.Cost

variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- 至多 k 个交叉门的列都在某个低维空间 W 里。 -/
theorem few (x : J → E) (c : J → ℕ) (ox : Orthonormal ℂ x)
    (k : ℕ) (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (contain : ∀ i, c i ≤ k → x i ∈ W) :
    (Finset.univ.filter (fun i => c i ≤ k)).card ≤ finrank ℂ W := by
  let T := Finset.univ.filter (fun i => c i ≤ k)
  let y : T → W := fun i => ⟨x i, contain i (Finset.mem_filter.mp i.property).2⟩
  have hi : LinearIndependent ℂ y := by
    apply LinearIndependent.of_comp W.subtype
    exact ox.linearIndependent.comp Subtype.val Subtype.val_injective
  have co := hi.fintype_card_le_finrank
  rw [Fintype.card_coe] at co
  exact co

def layer (r k : ℕ) := ∑ j ∈ Finset.range (k+1), Nat.choose r j

def price (r d : ℕ) := ∑ k ∈ Finset.range r, (d - layer r k)

/-- 正交列、逐层容纳与维数保证给出跨区门计数下界。
    不限制同一两位间能否重复使用门。 -/
theorem budget (r : ℕ) (x : J → E) (c : J → ℕ) (ox : Orthonormal ℂ x)
    (W : ℕ → Submodule ℂ E) [∀ k, FiniteDimensional ℂ (W k)]
    (contain : ∀ k, k < r → ∀ i, c i ≤ k → x i ∈ W k)
    (cap : ∀ k, k < r → finrank ℂ (W k) ≤ layer r k) :
    price r (Fintype.card J) ≤ ∑ i, c i := by
  have one : ∀ k < r, Fintype.card J - layer r k ≤
      ∑ i, (if k < c i then 1 else 0 : ℕ) := by
    intro k hk
    have h := (few x c ox k (W k) (contain k hk)).trans (cap k hk)
    have g := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => c i ≤ k)
    simp only [not_le, Finset.card_univ] at g
    rw [← Finset.card_filter]
    omega
  unfold price
  refine le_trans (Finset.sum_le_sum (fun k hk => one k (Finset.mem_range.mp hk))) ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.card_filter]
  calc
    _ ≤ (Finset.range (c i)).card :=
      Finset.card_le_card (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
    _ = _ := Finset.card_range _

theorem fourteen : price 14 28 = 40 := by decide

theorem equal_width (x : Fin 28 → E) (c : Fin 28 → ℕ) (ox : Orthonormal ℂ x)
    (W : ℕ → Submodule ℂ E) [∀ k, FiniteDimensional ℂ (W k)]
    (contain : ∀ k, k < 14 → ∀ i, c i ≤ k → x i ∈ W k)
    (cap : ∀ k, k < 14 → finrank ℂ (W k) ≤ layer 14 k) :
    40 ≤ ∑ i, c i := by
  have h := budget 14 x c ox W contain cap
  simpa only [Fintype.card_fin, fourteen] using h

end Observable.Cost
