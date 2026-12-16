import Std

/- 不同的问题要求不同的信息。只讨论容许的运行及其读数，
   回到基点之前怎样更新记忆、一次选择由何种物理机制给出，都不作假定。 -/
set_option autoImplicit false
namespace Questions
variable {X H Y S M : Type}

/-- 每个输入至少有一条合法完整运行，且 F 在它们上面确有最终读数。 -/
theorem title_iff (legal : X → H → Prop) (F : X → H → Y) (f : X → Y)
    (existsRun : ∀ x, ∃ h, legal x h) :
    (∀ x h, legal x h → F x h = f x) ↔
    (∀ x y, (∃ h, legal x h ∧ F x h = y) ↔ y = f x) := by
  constructor
  · intro a x y
    constructor
    · rintro ⟨h, ok, rfl⟩
      exact a x h ok
    · rintro rfl
      obtain ⟨h,ok⟩ := existsRun x
      exact ⟨h,ok,a x h ok⟩
  · intro a x h ok
    exact (a x _).mp ⟨h,ok,rfl⟩

/-- 一个读数若合并了两个标签，就不能单靠它还原标签。 -/
theorem cannot_decode (read : S → Y) {x y : S} (same : read x = read y) (diff : x ≠ y) :
    ¬ ∃ decode : Y → S, decode (read x) = x ∧ decode (read y) = y := by
  rintro ⟨decode,h,k⟩
  exact diff (h.symm.trans ((congrArg decode same).trans k))

/-- 任取一张可达的、两两不同的标签表。仅要求回到基点能凭记忆答对。
    H 只包含从该起始根出发、回到同一个基点的合法闭路。 -/
theorem endpoint_memory (answer : H → S) (remember : H → M) (read : M → S)
    (correct : ∀ h, read (remember h) = answer h)
    (labels : List S) (distinct : labels.Nodup)
    (realized : ∀ s ∈ labels, ∃ h, answer h = s)
    (memories : List M) (covers : ∀ h, remember h ∈ memories) :
    labels.length ≤ memories.length := by
  classical
  have sub : ∀ s ∈ labels, s ∈ memories.map read := by
    intro s hs
    obtain ⟨h,e⟩ := realized s hs
    exact List.mem_map.mpr ⟨remember h,covers h,(correct h).trans e⟩
  have compare (xs ys : List S) (nd : xs.Nodup)
      (hs : ∀ s ∈ xs, s ∈ ys) : xs.length ≤ ys.length := by
    induction xs generalizing ys with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
      have hit := hs x (List.mem_cons_self ..)
      have rest : xs.length ≤ (ys.erase x).length := by
        apply ih _ ht
        intro s z
        have e : s ≠ x := fun eq => hx (eq ▸ z)
        exact (List.mem_erase_of_ne e).mpr (hs s (List.mem_cons_of_mem x z))
      rw [List.length_erase_of_mem hit] at rest
      simp only [List.length_cons]
      have pos := List.length_pos_of_mem hit
      omega
  simpa using compare labels (memories.map read) distinct sub

/-- 记住返回时的标签本身就足够。这里不计算从连续路径取得标签的代价。 -/
theorem endpoint_attained (answer : H → S) (labels : List S)
    (listed : ∀ h, answer h ∈ labels) :
    ∃ remember : H → S, (∀ h, remember h ∈ labels) ∧
      (∀ h, (id : S → S) (remember h) = answer h) :=
  ⟨answer,listed,fun _ => rfl⟩

/-- 枚举表包含全部候选。每个候选都是同一类型 H 的一个元素。 -/
theorem exhaustive_iff (accept : H → Bool) (attempts : List H) (all : ∀ h, h ∈ attempts) :
    attempts.any accept = true ↔ ∃ h, accept h = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨h,_,ok⟩ => ⟨h,ok⟩, fun ⟨h,ok⟩ => ⟨h,all h,ok⟩⟩

/-- 两份清单都试遍所有候选，则是否有解的读数相同。没有假定顺序或去重。 -/
theorem exhaustive_same (accept : H → Bool) (xs ys : List H)
    (hx : ∀ h, h ∈ xs) (hy : ∀ h, h ∈ ys) : xs.any accept = ys.any accept := by
  have b := (exhaustive_iff accept xs hx).trans (exhaustive_iff accept ys hy).symm
  cases a : xs.any accept <;> cases c : ys.any accept <;> simp_all

end Questions
