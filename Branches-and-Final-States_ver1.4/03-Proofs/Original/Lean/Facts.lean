import Std

/- 固定读数与新增问题。
   R 固定且只依赖当前完整状态。允许走零步，无须假设终止或状态有限。
   能问哪些问题由 read 决定。最后一条定理允许对完整状态提问。 -/
set_option autoImplicit false
namespace Facts

variable {X Y : Type} {R : X → X → Prop} {s t u : X}

inductive Reach (R : X → X → Prop) (s : X) : X → Prop where
  | here : Reach R s s
  | next {t u} : Reach R s t → R t u → Reach R s u

theorem join (h : Reach R s t) (k : Reach R t u) : Reach R s u := by
  induction k with
  | here => exact h
  | next _ step ih => exact .next ih step

def Possible (R : X → X → Prop) (read : X → Y) (s : X) (y : Y) : Prop :=
  ∃ u, Reach R s u ∧ read u = y

def Fixed (R : X → X → Prop) (read : X → Y) (s : X) : Prop :=
  ∀ u, Reach R s u → read u = read s

variable {read : X → Y} {y : Y}

theorem possible_before (h : Reach R s t) (p : Possible R read t y) :
    Possible R read s y := by
  obtain ⟨u, k, eq⟩ := p
  exact ⟨u, join h k, eq⟩

theorem fixed_iff (R : X → X → Prop) (read : X → Y) (s : X) :
    Fixed R read s ↔ ∀ y, Possible R read s y ↔ y = read s := by
  constructor
  · intro same y
    constructor
    · rintro ⟨u, h, rfl⟩
      exact same u h
    · rintro rfl
      exact ⟨s, .here, rfl⟩
  · exact fun h u path => (h (read u)).mp ⟨u, path, rfl⟩

theorem fixed_after (h : Reach R s t) (f : Fixed R read s) :
    Fixed R read t ∧ read t = read s := by
  exact ⟨fun u k => (f u (join h k)).trans (f t h).symm, f t h⟩

theorem on_cycle (h : Reach R s t) (back : Reach R t s) :
    Possible R read s y ↔ Possible R read t y :=
  ⟨possible_before back, possible_before h⟩

/-- 如果所有布尔判据都可作用于给定读数，有新问题从此确定
    等价于原先一个可能的读数已不可能出现。 -/
theorem new_question_iff (read : X → Y) (h : Reach R s t) :
    (∃ q : Y → Bool, ¬ Fixed R (q ∘ read) s ∧ Fixed R (q ∘ read) t) ↔
    ∃ v, Possible R read s v ∧ ¬ Possible R read t v := by
  classical
  constructor
  · rintro ⟨q, before, after⟩
    apply Classical.byContradiction
    intro none
    have lift (u : X) (p : Reach R s u) : q (read u) = q (read t) := by
      have existsU : Possible R read t (read u) := by
        apply Classical.byContradiction
        intro notPossible
        exact none ⟨read u, ⟨u, p, rfl⟩, notPossible⟩
      obtain ⟨w, hw, eq⟩ := existsU
      rw [← eq]
      exact after w hw
    exact before (fun u p => (lift u p).trans (lift s .here).symm)
  · rintro ⟨v, ⟨u, p, eq⟩, lost⟩
    let q : Y → Bool := fun z => decide (z = v)
    have no (w : X) (k : Reach R t w) : q (read w) = false := by
      have ne : read w ≠ v := fun e => lost ⟨w, k, e⟩
      simp only [q, decide_eq_false ne]
    refine ⟨q, ?_, fun w k => (no w k).trans (no t .here).symm⟩
    intro before
    have both : q (read u) = q (read t) := (before u p).trans (before t h).symm
    rw [no t .here] at both
    simp [q, eq] at both

/-- 若可对完整状态作任何是非提问，出现新确定的问题恰好等价于不能返回。
    所说的返回是按给定转移规则可达，不是关于物理可逆性的假设。 -/
theorem no_return_iff (h : Reach R s t) :
    (∃ q : X → Bool, ¬ Fixed R q s ∧ Fixed R q t) ↔ ¬ Reach R t s := by
  constructor
  · rintro ⟨q, no, yes⟩ back
    exact no (fixed_after back yes).1
  · intro no
    have vanish : ¬ Possible R id t s := by
      rintro ⟨u, k, he⟩
      exact (no (show Reach R t s from (show u = s from he) ▸ k))
    obtain ⟨q, before, after⟩ := (new_question_iff id h).mpr ⟨s, ⟨s, .here, rfl⟩, vanish⟩
    exact ⟨q, before, after⟩

#print axioms join
#print axioms possible_before
#print axioms fixed_iff
#print axioms fixed_after
#print axioms on_cycle
#print axioms new_question_iff
#print axioms no_return_iff
end Facts
