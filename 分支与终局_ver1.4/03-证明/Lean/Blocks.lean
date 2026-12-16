import Std

/- 有限分支树上的统一期限。字按时间顺序书写，所有无限动作序列都允许。
   本文件的组合定理只使用谓词 Bad，不需要给词赋概率或假设动作之间独立。
   例子以分母统一为每步乘四的整数权重表示，和一般的量子动力学分开。 -/
set_option autoImplicit false
namespace Blocks

variable {A : Type}

/-- 无限序列的前 n 个动作。 -/
def first (f : Nat → A) : Nat → List A
  | 0 => []
  | n+1 => first f n ++ [f n]

theorem first_length (f : Nat → A) (n : Nat) : (first f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [first,ih]

def PrefixClosed (Bad : List A → Prop) : Prop :=
  ∀ xs ys, Bad (xs ++ ys) → Bad xs

def Unbounded (Bad : List A → Prop) : Prop :=
  ∀ n, ∃ xs, n ≤ xs.length ∧ Bad xs

def Deep (Bad : List A → Prop) (xs : List A) : Prop :=
  ∀ n, ∃ ys, n ≤ ys.length ∧ Bad (xs ++ ys)

variable {Bad : List A → Prop} {xs : List A} {acts : List A}

/- 若每个后继单独有深度上界，则取有限多个界的最大值。 -/
private theorem finite_bound (as : List A)
    (finite : ∀ a ∈ as, ¬ Deep Bad (xs ++ [a])) :
    ∃ n, ∀ a ∈ as, ∀ ys : List A, n ≤ ys.length → ¬ Bad (xs ++ (a :: ys)) := by
  induction as with
  | nil => exact ⟨0, by simp⟩
  | cons a as ih =>
    obtain ⟨n,bound⟩ := ih (fun b mem => finite b (List.mem_cons_of_mem a mem))
    have single := finite a (List.mem_cons_self ..)
    unfold Deep at single
    obtain ⟨m,no⟩ := Classical.not_forall.mp single
    refine ⟨max n m, ?_⟩
    intro b mem ys long bad
    rcases List.mem_cons.mp mem with same | tail
    · subst b
      exact no ⟨ys,by omega,by simpa using bad⟩
    · exact bound b tail ys (by omega) bad

/-- 有任意长的坏延伸，必有一个后继也有任意长的坏延伸。 -/
theorem deep_child (cover : ∀ a, a ∈ acts) (h : Deep Bad xs) :
    ∃ a, Deep Bad (xs ++ [a]) := by
  apply Classical.byContradiction
  intro none
  obtain ⟨n,bound⟩ := finite_bound (Bad := Bad) (xs := xs) acts
    (fun a _ yes => none ⟨a,yes⟩)
  obtain ⟨ys,long,bad⟩ := h (n+1)
  cases ys with
  | nil => simp at long
  | cons a tail =>
    simp only [List.length_cons] at long
    exact bound a (cover a) tail (by omega) bad

private noncomputable def advance (cover : ∀ a, a ∈ acts)
    (p : {xs // Deep Bad xs}) : A :=
  Classical.choose (deep_child cover p.property)

private noncomputable def branch (cover : ∀ a, a ∈ acts) (root : Deep Bad []) :
    Nat → {xs // Deep Bad xs}
  | 0 => ⟨[],root⟩
  | n+1 =>
    let p := branch cover root n
    ⟨p.val ++ [advance cover p], Classical.choose_spec (deep_child cover p.property)⟩

/-- 有限分支、坏字对始段封闭时，任意长坏字给出一条所有前缀都坏的路径。 -/
theorem unbounded_iff_infinite (cover : ∀ a, a ∈ acts) (closed : PrefixClosed Bad) :
    Unbounded Bad ↔ ∃ f : Nat → A, ∀ n, Bad (first f n) := by
  constructor
  · intro arb
    have root : Deep Bad [] := by simpa [Deep,Unbounded] using arb
    let f (n : Nat) := advance cover (branch cover root n)
    have coherent (n : Nat) : first f n = (branch cover root n).val := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [first, ih]
        rfl
    refine ⟨f,?_⟩
    intro n
    rw [coherent]
    obtain ⟨ys,_,bad⟩ := (branch cover root n).property 0
    exact closed _ ys bad
  · rintro ⟨f,all⟩ n
    exact ⟨first f n,by rw [first_length]; exact Nat.le_refl n,all n⟩

/-- 逐路径存在好前缀，等价于有统一的界，此界及更长的字全部为好。 -/
theorem uniform_tail_iff (cover : ∀ a, a ∈ acts) (closed : PrefixClosed Bad) :
    (∀ f : Nat → A, ∃ n, ¬ Bad (first f n)) ↔
      ∃ N, ∀ word : List A, N ≤ word.length → ¬ Bad word := by
  constructor
  · intro each
    have no : ¬ Unbounded Bad := by
      intro arb
      obtain ⟨f,all⟩ := (unbounded_iff_infinite cover closed).mp arb
      obtain ⟨n,good⟩ := each f
      exact good (all n)
    unfold Unbounded at no
    obtain ⟨N,stop⟩ := Classical.not_forall.mp no
    exact ⟨N,fun word long bad => stop ⟨word,long,bad⟩⟩
  · rintro ⟨N,bound⟩ f
    exact ⟨N,bound _ (by rw [first_length]; exact Nat.le_refl N)⟩

/-- 等价地，只要检查一个统一长度即可。无需额外假设动作集非空。
    如果没有动作，长度一层为空，两端都是空真。 -/
theorem uniform_level_iff (cover : ∀ a, a ∈ acts) (closed : PrefixClosed Bad) :
    (∀ f : Nat → A, ∃ n, ¬ Bad (first f n)) ↔
      ∃ N, ∀ word : List A, word.length = N → ¬ Bad word := by
  constructor
  · intro each
    obtain ⟨N,bound⟩ := (uniform_tail_iff cover closed).mp each
    exact ⟨N,fun word eq => bound word (Nat.le_of_eq eq.symm)⟩
  · rintro ⟨N,bound⟩ f
    exact ⟨N,bound _ (first_length f N)⟩

#print axioms unbounded_iff_infinite
#print axioms uniform_tail_iff
#print axioms uniform_level_iff

section Weights
/- 例子。若当前分母为 D，分子是 (a,b)，每步改用分母 4D。
   false 对应 (b/2,a)，true 对应 (b/4,a+b/4)，以下只对分子运算。
   所有结论同时对任意动作字、任意一对非负整数分子成立。 -/

def update (act : Bool) (x : Nat × Nat) : Nat × Nat :=
  if act then (x.2, 4*x.1+x.2) else (2*x.2,4*x.1)

def mass (x : Nat × Nat) := x.1 + x.2

def evolve : List Bool → Nat × Nat → Nat × Nat
  | [], x => x
  | a :: rest, x => evolve rest (update a x)

theorem single_step (a : Bool) (x : Nat × Nat) :
    mass (update a x) ≤ 4 * mass x := by
  cases a <;> simp [update,mass] <;> omega

/-- 两步的分母乘十六，分子总量最多乘八。即便两次使用不同动作也成立。 -/
theorem two_steps (a b : Bool) (x : Nat × Nat) :
    2 * mass (update b (update a x)) ≤ 16 * mass x := by
  cases a <;> cases b <;> simp [update,mass] <;> omega

/-- 每两个动作把剩余质量的统一上界再除二。这里证明整数形式，
    不需实数极限、浮点计算或四舍五入。 -/
theorem word_bound (word : List Bool) (x : Nat × Nat) :
    mass (evolve word x) * 2^(word.length/2) ≤ 4^word.length * mass x := by
  match word with
  | [] => simp [evolve]
  | [a] => simpa [evolve] using single_step a x
  | a :: b :: rest =>
    let y := update b (update a x)
    have ih := word_bound rest y
    have c : mass y * 2 ≤ 16 * mass x := by rw [Nat.mul_comm]; exact two_steps a b x
    change mass (evolve rest y) * 2^((rest.length+2)/2) ≤ 4^(rest.length+2) * mass x
    rw [show (rest.length+2)/2 = rest.length/2 + 1 by omega, Nat.pow_succ,
        ← Nat.mul_assoc, Nat.pow_add, Nat.mul_assoc (4^rest.length)]
    exact Nat.le_trans (Nat.mul_le_mul_right 2 ih)
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ c)

/-- 坏字表示存在一个非零初始权重向量，使失败质量没有丝毫减少。
    此谓词不要求较长的字将失败概率直接变成零。 -/
def NoLoss (word : List Bool) : Prop :=
  ∃ x : Nat × Nat, 0 < mass x ∧ mass (evolve word x) = 4^word.length * mass x

/-- 在这个例子里统一长度二恰好最小。空字及任一单字都能完全保留质量；
    任意两步及更长的字都不能。 -/
theorem no_loss_iff (word : List Bool) : NoLoss word ↔ word.length < 2 := by
  match word with
  | [] => exact ⟨fun _ => by decide, fun _ => ⟨(1,0),by decide, rfl⟩⟩
  | [a] =>
    exact ⟨fun _ => by simp, fun _ => ⟨(1,0),by decide, by cases a <;> rfl⟩⟩
  | a :: b :: rest =>
    constructor
    · rintro ⟨x,pos,eq⟩
      have long : 2 ≤ (a :: b :: rest).length := by simp
      have hi := word_bound (a :: b :: rest) x
      rw [eq] at hi
      have positive : 0 < 4^(a :: b :: rest).length * mass x :=
        Nat.mul_pos (Nat.pow_pos (by decide)) pos
      have factor : 1 < 2^((a :: b :: rest).length/2) := by
        have n : 0 < (a :: b :: rest).length/2 := by omega
        exact Nat.one_lt_pow (Nat.ne_of_gt n) (by decide)
      have gt := Nat.mul_lt_mul_of_pos_left factor positive
      rw [Nat.mul_one] at gt
      exact False.elim (Nat.not_lt_of_ge hi gt)
    · intro h; simp only [List.length_cons] at h; omega

theorem no_loss_closed : PrefixClosed NoLoss := by
  intro xs ys bad
  rw [no_loss_iff,List.length_append] at bad
  rw [no_loss_iff]
  omega

/-- 非零初态经过任意有限字后都仍有正失败质量。 -/
theorem still_positive (word : List Bool) (x : Nat × Nat) (pos : 0 < mass x) :
    0 < mass (evolve word x) := by
  induction word generalizing x with
  | nil => exact pos
  | cons a rest ih =>
    rw [evolve]
    apply ih
    cases a <;> simp [mass,update] at pos ⊢ <;> omega

/-- 从 (a,0) 开始只用动作 false，每个长度都能取到上界。 -/
theorem sharp_bound (n a : Nat) :
    mass (evolve (List.replicate n false) (a,0)) * 2^(n/2) = 4^n * a := by
  match n with
  | 0 => simp [mass,evolve]
  | 1 => simp [mass,update,evolve]
  | n+2 =>
    have ih := sharp_bound n (8*a)
    rw [List.replicate_succ,List.replicate_succ,evolve,evolve]
    have pair : update false (update false (a,0)) = (8*a,0) := by
      simp [update]
      omega
    rw [pair,show (n+2)/2 = n/2 + 1 by omega,Nat.pow_succ,← Nat.mul_assoc,ih,
        Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc (4^n) (4^2) a]
    have same : (8*a)*2 = 4^2*a := by omega
    rw [same]

end Weights
#print axioms two_steps
#print axioms word_bound
#print axioms no_loss_iff
#print axioms still_positive
#print axioms sharp_bound
end Blocks
