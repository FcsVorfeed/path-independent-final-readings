import Std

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

def Fixed (R : X → X → Prop) (read : X → Y) (s : X) : Prop :=
  ∀ u, Reach R s u → read u = read s

end Facts

/- 对照材料
   Jie Fan, Logics of Strong Noncontingency (2015).
   https://arxiv.org/pdf/1505.03950#page=3   Definition 3
   https://arxiv.org/pdf/1505.03950#page=9   Proposition 20
   这里用 Strong A p x 表示论文中的强非偶然性算子。
   只把Fan 论文的框架条件与 Facts 中的定义作对照，不主张新的优先权。
   本文件独立编译。上面仅复制 短论文/Facts.lean 中的 Reach、join 和 Fixed。
   Lean 4.27.0，使用命令 lean --trust=0 -DwarningAsError=true FactsComparison.lean。 -/

set_option autoImplicit false
namespace FactsComparison
open Facts
variable {X : Type} {A R : X → X → Prop} {s t : X}

-- Definition 3 的等价写法。所有后继的真假都和当前相同。
def Strong (A : X → X → Prop) (p : X → Prop) (s : X) : Prop :=
  ∀ u, A s u → (p u ↔ p s)

-- 命题 20 中的公式在整个关系上有效。
def Fan20 (A : X → X → Prop) : Prop :=
  ∀ (p : X → Prop) (s : X), p s → Strong A (fun t => Strong A p t → p t) s

-- 固定一条 s→t。这样的 p 使上面公式的结论恰好在后继 t 处失败。
def Failure (A : X → X → Prop) (s t : X) : Prop :=
  ∃ p : X → Prop, p s ∧ ¬ p t ∧ Strong A p t

theorem failure_iff (h : A s t) : Failure A s t ↔ ¬ A t s := by
  constructor
  · rintro ⟨p, hs, ht, same⟩ back
    exact ht ((same s back).mp hs)
  · intro no
    have ne : t ≠ s := by
      intro eq
      subst t
      exact no h
    refine ⟨fun u => u = s, rfl, ne, ?_⟩
    intro u k
    constructor
    · intro eq
      subst u
      exact (no k).elim
    · exact fun bad => (ne bad).elim

theorem fan_frame (A : X → X → Prop) :
    Fan20 A ↔ ∀ s t, A s t → A t s := by
  constructor
  · intro valid s t h
    apply Classical.byContradiction
    intro no
    obtain ⟨p, hs, ht, same⟩ := (failure_iff h).mpr no
    exact ht (((valid p s hs t h).mpr (fun _ => hs)) same)
  · intro sym p s hs t h
    exact ⟨fun _ _ => hs, fun _ same => (same s (sym s t h)).mp hs⟩

def Fresh (R : X → X → Prop) (s t : X) : Prop :=
  ∃ q : X → Bool, ¬ Fixed R q s ∧ Fixed R q t

-- 不用原 no_return_iff 或 new_question_iff。
-- 传递性来自 Reach 的路径拼接。反向将命题 p 变成布尔问题。
theorem local_comparison (h : Reach R s t) :
    Fresh R s t ↔ Failure (Reach R) s t := by
  classical
  constructor
  · rintro ⟨q, before, after⟩
    apply (failure_iff h).mpr
    intro back
    exact before (fun u k => (after u (Facts.join back k)).trans (after s back).symm)
  · rintro ⟨p, hs, ht, same⟩
    let q : X → Bool := fun u => decide (p u)
    have no (u : X) (k : Reach R t u) : ¬ p u := fun yes => ht ((same u k).mp yes)
    refine ⟨q, ?_, ?_⟩
    · intro fixed
      have bad := fixed t h
      simp [q, hs, ht] at bad
    · intro u k
      simp [q, no u k, ht]

-- 得到原定理的同一陈述。
theorem recover (h : Reach R s t) :
    (∃ q : X → Bool, ¬ Fixed R q s ∧ Fixed R q t) ↔ ¬ Reach R t s :=
  (local_comparison h).trans (failure_iff h)

theorem global_comparison (R : X → X → Prop) :
    Fan20 (Reach R) ↔ ∀ s t, Reach R s t → ¬ Fresh R s t := by
  rw [fan_frame]
  constructor
  · exact fun sym s t h fresh => (recover h).mp fresh (sym s t h)
  · intro never s t h
    apply Classical.byContradiction
    intro no
    exact never s t h ((recover h).mpr no)

-- 反例检验。整数平移是有逆函数的确定性更新，但只沿正向走时每一步都有新事实。
def forward (x : Int) := x + 1
def backward (x : Int) := x - 1
def step (x y : Int) : Prop := y = forward x

theorem inverse (x : Int) :
    backward (forward x) = x ∧ forward (backward x) = x := by
  unfold forward backward
  omega

theorem monotone_path {a b : Int} (p : Reach step a b) : a ≤ b := by
  induction p with
  | here => exact Int.le_refl _
  | next _ e ih =>
    unfold step forward at e
    omega

theorem shift_fresh (x : Int) : Fresh step x (forward x) := by
  have h : Reach step x (forward x) := .next .here rfl
  apply (recover h).mpr
  intro back
  have bad := monotone_path back
  unfold forward at bad
  omega

-- 同一过程。若读数只给出奇偶性，此后两种读数仍一直可能，任何读数判据都不新增。
def parity (x : Int) := x % 2

theorem parity_no_gain (x : Int) :
    ¬ ∃ q : Int → Bool, ¬ Fixed step (q ∘ parity) x ∧ Fixed step (q ∘ parity) (forward x) := by
  rintro ⟨q, before, after⟩
  have pair := after (forward (forward x)) (.next .here rfl)
  have eq : parity (forward (forward x)) = parity x := by
    unfold forward parity
    omega
  change q (parity (forward (forward x))) = q (parity (forward x)) at pair
  rw [eq] at pair
  apply before
  intro u _
  change q (parity u) = q (parity x)
  have alt : parity u = parity x ∨ parity u = parity (forward x) := by
    unfold forward parity
    omega
  rcases alt with left | right
  · rw [left]
  · rw [right, pair]

#print axioms fan_frame
#print axioms local_comparison
#print axioms recover
#print axioms global_comparison
#print axioms inverse
#print axioms shift_fresh
#print axioms parity_no_gain
end FactsComparison
