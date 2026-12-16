import LogicBridge

/- 区分前缀的最终答案与从当前起可能看到的读数。
   只用离散时间。对无限轨迹，“交出 y”指从某一时刻起恒读 y。
   对有停点的图，先给停点补自环。下方的 Reach 包含零步。 -/
set_option autoImplicit false

namespace FinalAndVisible
open Facts Durable Endpoint

variable {X Y History : Type} {R : X → X → Prop} {q : X → Y} {s t : X} {y : Y}

/-- 可用在任意完整运行的集合上。Here π 表示 π 延续已知的前缀。 -/
def answers (Here : History → Prop) (outcome : History → Y) (a : Y) : Prop :=
  ∃ π, Here π ∧ outcome π = a

theorem longer_prefix {before after : History → Prop} {outcome : History → Y}
    (refine : ∀ π, after π → before π) (a : Y) :
    answers after outcome a → answers before outcome a := by
  rintro ⟨π,h,rfl⟩
  exact ⟨π,refine π h,rfl⟩

theorem one_answer (Here : History → Prop) (outcome : History → Y) (a : Y)
    (extendsTo : ∃ π, Here π) :
    (∀ π, Here π → outcome π = a) ↔ (∀ b, answers Here outcome b ↔ b = a) := by
  constructor
  · intro h b
    constructor
    · rintro ⟨π,k,rfl⟩
      exact h π k
    · rintro rfl
      obtain ⟨π,k⟩ := extendsTo
      exact ⟨π,k,h π k⟩
  · intro h π k
    exact (h _).mp ⟨π,k,rfl⟩

/-- 当全部延续由当前完整状态决定，过去的有限前缀不影响最终读数。 -/
def endsAt (R : X → X → Prop) (q : X → Y) (s : X) (a : Y) : Prop :=
  ∃ f, Path R s f ∧ ∃ N, ∀ k, N ≤ k → q (f k) = a

theorem prepend (step : R s t) (h : endsAt R q t y) : endsAt R q s y := by
  obtain ⟨g,ok,N,settles⟩ := h
  let f : Nat → X := fun n => Nat.casesOn n s g
  have path : Path R s f := by
    refine ⟨rfl, ?_⟩
    intro n
    cases n with
    | zero =>
      change R s (g 0)
      rwa [ok.1]
    | succ n => exact ok.2 n
  refine ⟨f,path,N+1,?_⟩
  rintro (_|k) hk
  · omega
  · exact settles k (by omega)

theorem final_before (path : Reach R s t) (h : endsAt R q t y) : endsAt R q s y := by
  induction path with
  | here => exact h
  | next _ e ih => exact ih (prepend e h)

/-- 最终交出的答案必曾出现，逆命题由 waiting_gap 否定。 -/
theorem final_visible (h : endsAt R q s y) : Possible R q s y := by
  obtain ⟨f,ok,N,settles⟩ := h
  exact ⟨f N, LogicBridge.prefix_reach ok N, settles N (Nat.le_refl N)⟩

theorem unique_final (total : ∀ x, ∃ z, R x z) (all : Eventual R s q y) (a : Y) :
    endsAt R q s a ↔ a = y := by
  constructor
  · rintro ⟨f,ok,n,h⟩
    obtain ⟨m,k⟩ := all f ok
    exact (h (m+n) (by omega)).symm.trans (k (m+n) (by omega))
  · rintro rfl
    obtain ⟨f,ok⟩ := has_path total s
    exact ⟨f,ok,all f ok⟩

/-- 不能漏掉“每条完整运行都交卷”。只收集收敛运行的答案会漏掉振荡。 -/
theorem eventual_of_singleton
    (each : ∀ f, Path R s f → ∃ a N, ∀ k, N ≤ k → q (f k) = a)
    (only : ∀ a, endsAt R q s a ↔ a = y) : Eventual R s q y := by
  intro f ok
  obtain ⟨a,n,h⟩ := each f ok
  obtain rfl := (only a).mp ⟨f,ok,n,h⟩
  exact ⟨n,h⟩

open Durable.Place
theorem waiting_gap :
    (∀ b, endsAt arrows Durable.read A b ↔ b = false) ∧
    (∀ b, Possible arrows Durable.read A b) ∧ ¬ Fixed arrows Durable.read A := by
  have total : ∀ x, ∃ z, arrows x z := by
    intro x
    cases x with
    | A => exact ⟨A, Or.inl rfl⟩
    | B => exact ⟨C,rfl⟩
    | C => exact ⟨C,rfl⟩
  have toB : Reach arrows A B := .next .here (Or.inr rfl)
  refine ⟨unique_final total three_states.1, ?_, ?_⟩
  · rintro (_|_)
    · exact ⟨A,.here,rfl⟩
    · exact ⟨B,toB,rfl⟩
  · intro f
    exact Bool.false_ne_true (f B toB).symm

/-- 只挑出读数集合严格缩小的时刻。每段允许走多步，同一步只数一次。 -/
inductive Drops (R : X → X → Prop) (q : X → Y) : X → Nat → Prop where
  | done (x : X) : Drops R q x 0
  | lost {x z : X} {a : Y} {n : Nat} (path : Reach R x z)
      (old : Possible R q x a) (gone : ¬ Possible R q z a) (tail : Drops R q z n) :
      Drops R q x (n+1)

/-- M 种可见读数对应至多 M−1 次严格缩小，计的是时刻数。 -/
theorem drop_bound {n : Nat} (chain : Drops R q s n) (ys : List Y)
    (covers : ∀ a, Possible R q s a → a ∈ ys) : n+1 ≤ ys.length := by
  classical
  induction chain generalizing ys with
  | done x =>
    exact List.length_pos_of_mem (covers (q x) ⟨x,.here,rfl⟩)
  | @lost x z a n path old gone _ ih =>
    have h : ∀ b, Possible R q z b → b ∈ ys.erase a := by
      intro b p
      have ne : b ≠ a := by
        intro eq
        exact gone (eq ▸ p)
      exact (List.mem_erase_of_ne ne).mpr (covers b (possible_before path p))
    have k := ih (ys.erase a) h
    have pos := List.length_pos_of_mem (covers a old)
    rw [List.length_erase_of_mem (covers a old)] at k
    omega

theorem state_bound {n : Nat} (chain : Drops R q s n) (xs : List X)
    (covers : ∀ u, Reach R s u → u ∈ xs) : n+1 ≤ xs.length := by
  have h : ∀ a, Possible R q s a → a ∈ xs.map q := by
    rintro a ⟨u,p,rfl⟩
    exact List.mem_map.mpr ⟨u,covers u p,rfl⟩
  simpa using drop_bound chain (xs.map q) h

end FinalAndVisible
