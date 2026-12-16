import Facts

/- 只用当前状态、转移规则和允许读取的 h。
   所有未来都包括零步，读数集不限于有限集。
   存在布尔判据不保证能高效求出它，也不提供物理选支机制。 -/
set_option autoImplicit false
open Facts
namespace Records
variable {X O A : Type} {R : X → X → Prop} {s t : X}

/-- 当两条未来能抵达同一状态，已经固定的同一问题不可能有两种答案。 -/
theorem agree_if_meet {Q : X → A} (fs : Fixed R Q s) (ft : Fixed R Q t)
    (meet : ∃ u, Reach R s u ∧ Reach R t u) : Q s = Q t := by
  obtain ⟨u, a, b⟩ := meet
  exact (fs u a).symm.trans (ft u b)

/-- 可以用同一个只读 h 的是非题永久区分两种结果，当且仅当两边
    所有可见的未来读数没有交集。判据允许是任意布尔函数。 -/
theorem separation_iff (h : X → O) :
    (∃ q : O → Bool, Fixed R (q ∘ h) s ∧ Fixed R (q ∘ h) t ∧ q (h s) ≠ q (h t)) ↔
    ¬ ∃ y, Possible R h s y ∧ Possible R h t y := by
  constructor
  · rintro ⟨q, fs, ft, ne⟩ ⟨y, ⟨u, a, eu⟩, ⟨v, b, ev⟩⟩
    apply ne
    exact (fs u a).symm.trans ((congrArg q (eu.trans ev.symm)).trans (ft v b))
  · intro disjoint
    classical
    let q := fun y => decide (Possible R h s y)
    have left (u : X) (a : Reach R s u) : q (h u) = true := by
      exact decide_eq_true (show Possible R h s (h u) from ⟨u, a, rfl⟩)
    have right (v : X) (b : Reach R t v) : q (h v) = false := by
      exact decide_eq_false (fun p => disjoint ⟨h v, p, ⟨v, b, rfl⟩⟩)
    refine ⟨q, fun u a => (left u a).trans (left s .here).symm,
      fun v b => (right v b).trans (right t .here).symm, ?_⟩
    rw [left s .here, right t .here]
    decide

/-- 能读完整状态时，判据简化为两边没有共同的可达状态。 -/
theorem full_state_iff :
    (∃ q : X → Bool, Fixed R q s ∧ Fixed R q t ∧ q s ≠ q t) ↔
    ¬ ∃ u, Reach R s u ∧ Reach R t u := by
  constructor
  · rintro ⟨q, fs, ft, ne⟩ meet
    exact ne (agree_if_meet fs ft meet)
  · intro disjoint
    apply (separation_iff (R := R) (s := s) (t := t) (id : X → X)).mpr
    rintro ⟨y, ⟨u, a, eu⟩, ⟨v, b, ev⟩⟩
    have eq : u = v := eu.trans ev.symm
    exact disjoint ⟨v, eq ▸ a, b⟩

/-- 一项读数从此固定，当且仅当存在一个包含当前状态、对每个合法
    后继封闭、读数恒定的集合。有限显式图上可用它做可检查的证书。 -/
theorem closed_certificate_iff (Q : X → A) :
    Fixed R Q s ↔ ∃ B : X → Prop, B s ∧ (∀ u v, B u → R u v → B v) ∧
      ∀ u, B u → Q u = Q s := by
  constructor
  · intro f
    exact ⟨Reach R s, .here, fun _ _ a step => .next a step, f⟩
  · rintro ⟨B, start, step, same⟩ u path
    apply same
    induction path with
    | here => exact start
    | next _ edge ih => exact step _ _ ih edge

#print axioms agree_if_meet
#print axioms separation_iff
#print axioms full_state_iff
#print axioms closed_certificate_iff
end Records
