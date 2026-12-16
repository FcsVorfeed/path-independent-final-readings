import Std

/- 仅形式化分支标签上的组合命题。没有假设路径解析延拓的存在，
   也不从协变性推出物理系统的动力学。传递性是给定假设。
   G 可以是群，也可以只是动作编号，证明不需要复合律或逆元。 -/
set_option autoImplicit false
namespace Branches

variable {G S R M : Type}

def Transitive (act : G → S → S) : Prop :=
  ∀ x y, ∃ g, act g x = y

def Invariant (act : G → S → S) (read : S → R) : Prop :=
  ∀ g x, read (act g x) = read x

def Covariant (act : G → S → S) (update : G → M → M) (label : M → S) : Prop :=
  ∀ g m, label (update g m) = act g (label m)

/-- 允许零次或多次给定动作，无需假定动作族已对复合封闭。 -/
inductive Reach (act : G → S → S) : S → S → Prop where
  | start (x : S) : Reach act x x
  | step {x y : S} (r : Reach act x y) (g : G) : Reach act x (act g y)

variable {act : G → S → S} {read : S → R} {update : G → M → M} {label : M → S}

/-- 至少有两个不同分支且作用传递时，没有被每个动作固定的分支。 -/
theorem no_common_fixed (tr : Transitive act) {a b : S} (diff : a ≠ b) :
    ¬ ∃ x, ∀ g, act g x = x := by
  rintro ⟨x,fixed⟩
  obtain ⟨g,hg⟩ := tr x a
  obtain ⟨h,hh⟩ := tr x b
  exact diff (hg.symm.trans ((fixed g).trans ((fixed h).symm.trans hh)))

/-- 即使记忆有许多状态，只要所有动作都让它原地不动，非空时也无法
    协变地读出一个分支。此结论要求至少两支，且只约束单值读出。 -/
theorem no_frozen_label (tr : Transitive act) {a b : S} (diff : a ≠ b)
    (nonempty : Nonempty M) : ¬ Covariant act (fun _ m => m) label := by
  obtain ⟨m⟩ := nonempty
  intro cov
  exact no_common_fixed tr diff ⟨label m,fun g => (cov g m).symm⟩

theorem invariant_on_reach (inv : Invariant act read) {x y : S} (r : Reach act x y) :
    read y = read x := by
  induction r with
  | start => rfl
  | step _ g ih => exact (inv g _).trans ih

theorem invariant_constant (tr : Transitive act) (inv : Invariant act read) (x y : S) :
    read x = read y := by
  obtain ⟨g,rfl⟩ := tr y x
  exact inv g y

/-- 给定任意一个初始记忆，每个分支都能由它经一次动作标出。 -/
theorem label_reachable (tr : Transitive act) (cov : Covariant act update label)
    (m : M) (y : S) : ∃ g, label (update g m) = y := by
  obtain ⟨g,hit⟩ := tr (label m) y
  exact ⟨g,(cov g m).trans hit⟩

theorem label_surjective (tr : Transitive act) (cov : Covariant act update label)
    (nonempty : Nonempty M) : Function.Surjective label := by
  obtain ⟨m⟩ := nonempty
  intro y
  obtain ⟨g,hit⟩ := label_reachable tr cov m y
  exact ⟨update g m,hit⟩

private theorem count_distinct {xs ys : List S}
    (unique : xs.Nodup) (subset : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have mem := subset x (List.mem_cons_self ..)
    have rest : xs.length ≤ (ys.erase x).length := by
      apply ih tail
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (subset y (List.mem_cons_of_mem x hy))
    rw [List.length_erase_of_mem mem] at rest
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- xs 可以是任意互异的分支表。若 xs 列齐全部分支，ys 不重复地列齐
    全部记忆，结论即分支数不超过记忆状态数。 -/
theorem memory_bound (tr : Transitive act) (cov : Covariant act update label)
    (nonempty : Nonempty M) {xs : List S} {ys : List M}
    (unique : xs.Nodup) (cover : ∀ m, m ∈ ys) : xs.length ≤ ys.length := by
  have incl (x : S) (_ : x ∈ xs) : x ∈ ys.map label := by
    obtain ⟨m,hit⟩ := label_surjective tr cov nonempty x
    exact List.mem_map.mpr ⟨m,cover m,hit⟩
  simpa using count_distinct unique incl

/-- 直接把当前分支当作记忆，用相同动作更新，恒等读出恰好达到下界。 -/
theorem identity_attains (act : G → S → S) (xs : List S) :
    Covariant act act (id : S → S) ∧ xs.map (id : S → S) = xs :=
  ⟨fun _ _ => rfl, List.map_id _⟩

/- 以 0 起编号，循环位移 g 步。只检验给定置换怎样作用于标签。 -/
def shift (n : Nat) (g : Nat) (x : Fin (n+1)) : Fin (n+1) :=
  ⟨(x.val + g) % (n+1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

theorem shift_transitive (n : Nat) : Transitive (shift n) := by
  intro x y
  refine ⟨y.val + (n+1) - x.val, Fin.ext ?_⟩
  change (x.val + (y.val + (n+1) - x.val)) % (n+1) = y.val
  rw [show x.val + (y.val + (n+1) - x.val) = y.val + (n+1) by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt y.isLt]

theorem cycle_two : shift 1 1 0 = 1 ∧ shift 1 1 1 = 0 := by decide

theorem cycle_three :
    shift 2 1 0 = 1 ∧ shift 2 1 1 = 2 ∧ shift 2 1 2 = 0 := by decide

#print axioms no_common_fixed
#print axioms invariant_on_reach
#print axioms label_surjective
#print axioms memory_bound
#print axioms identity_attains
#print axioms shift_transitive
end Branches
