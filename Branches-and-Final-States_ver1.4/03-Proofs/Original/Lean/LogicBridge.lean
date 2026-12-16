import Records
import Stability

/- 连接有限可达性与无限轨迹定义，并核验补环与不同步的情形。
   使用 Facts、Records、Endpoint、Stability。 -/
set_option autoImplicit false

namespace LogicBridge
open Facts Durable Endpoint

variable {X Y : Type} {R : X → X → Prop} {s t : X} {q : X → Y} {y : Y}

/-- 只给停点补自环，不改变从现在起能到达的状态。 -/
theorem completion (R : X → X → Prop) (s t : X) :
    Reach (closed R) s t ↔ Reach R s t := by
  constructor
  · intro path
    induction path with
    | here => exact .here
    | next _ step ih =>
      rcases step with e | ⟨rfl, _⟩
      · exact .next ih e
      · exact ih
  · intro path
    induction path with
    | here => exact .here
    | next _ step ih => exact .next ih (.inl step)

/-- 沿无限轨迹走任意有限步都在可达集内。 -/
theorem prefix_reach {f : Nat → X} (path : Path R s f) (n : Nat) :
    Reach R s (f n) := by
  induction n with
  | zero => rw [path.1]; exact .here
  | succ n ih => exact .next ih (path.2 n)

/-- 把安全状态往后推一步。使用给定转移可与任何合法后续拼接的前提。 -/
theorem safe_step (safe : Safe R q y s) (step : R s t) : Safe R q y t := by
  intro g ok k
  let f : Nat → X := fun n => Nat.casesOn n s g
  have path : Path R s f := by
    refine ⟨rfl, ?_⟩
    intro n
    cases n with
    | zero =>
      change R s (g 0)
      rwa [ok.1]
    | succ n => exact ok.2 n
  exact safe f path (k + 1)

/-- 在补环后的图，沿所有无限轨迹总读 y，恰等价于原图当前读 y 且已固定。 -/
theorem safe_iff_fixed (R : X → X → Prop) (s : X) (q : X → Y) (y : Y) :
    Safe (closed R) q y s ↔ Fixed R q s ∧ q s = y := by
  constructor
  · intro safe
    have constant (u : X) (h : Reach R s u) : q u = y := by
      have later : Safe (closed R) q y u := by
        induction h with
        | here => exact safe
        | next _ step ih => exact safe_step ih (.inl step)
      obtain ⟨g, ok⟩ := has_path (serial_closed R) u
      exact (congrArg q ok.1).symm.trans (later g ok 0)
    exact ⟨fun u h => (constant u h).trans (constant s .here).symm, constant s .here⟩
  · rintro ⟨fixed, eq⟩ g ok k
    exact (fixed _ ((completion R s _).mp (prefix_reach ok k))).trans eq

/-- 逐路都能在某时确认 y，等价于按有限表长度给出的统一期限。
    若表恰列出 N 个可达状态，期限为 N−1（初态计零）。 -/
theorem finite_confirmation (R : X → X → Prop) (s : X) (q : X → Y) (y : Y)
    (xs : List X) (covers : ∀ u, Reach R s u → u ∈ xs) :
    (∀ f, Path (closed R) s f → ∃ n, Fixed R q (f n) ∧ q (f n) = y) ↔
      Deadline (closed R) s q y (xs.length - 1) := by
  have listed : ∀ f, Path (closed R) s f → ∀ n, f n ∈ xs :=
    fun _ h n => covers _ ((completion R s _).mp (prefix_reach h n))
  obtain ⟨a,b,c⟩ := exact_criteria (q := q) (y := y) xs listed
  rw [← c, ← b, ← a]
  simp only [Certifiable, safe_iff_fixed]

/-- 等待图中 A 和 C 当前同读 0，只有 C 的读数已固定。
    仅凭当前一位读数，无法对所有状态正确报告“是否已固定”。 -/
theorem same_bit_not_same_fixed :
    ¬ ∃ report : Bool → Prop, ∀ u, report (Durable.read u) ↔ Fixed arrows Durable.read u := by
  open Durable.Place in
    have hA : ¬ Fixed arrows Durable.read A := by
      intro fixed
      have eq := fixed B (.next .here (Or.inr rfl))
      exact Bool.false_ne_true eq.symm
    have hC : Fixed arrows Durable.read C := by
      intro u path
      have stays : u = C := by
        induction path with
        | here => rfl
        | next _ e ih => rw [ih] at e; exact e
      rw [stays]
    rintro ⟨report, holds⟩
    exact hA ((holds A).mp ((holds C).mpr hC))

/-- 0、1 两个状态交替，前进相同步数永不相同，两边未来却都能到 0。
    因而没有一个只看当前状态、两边所有后续都分别恒定的区分判据。 -/
def toggle (a b : Bool) : Prop := b = !a

theorem asynchronous_meeting :
    (∀ f g, Path toggle false f → Path toggle true g → ∀ k, f k ≠ g k) ∧
    ¬ ∃ q : Bool → Bool, Fixed toggle q false ∧ Fixed toggle q true ∧ q false ≠ q true := by
  constructor
  · intro f g hf hg k
    induction k with
    | zero => rw [hf.1, hg.1]; decide
    | succ n ih =>
      have a : f (n+1) = !f n := hf.2 n
      have b : g (n+1) = !g n := hg.2 n
      rw [a,b]
      simpa using ih
  · intro sep
    exact Records.full_state_iff.mp sep ⟨false, .here, .next .here rfl⟩

#print axioms completion
#print axioms prefix_reach
#print axioms safe_step
#print axioms safe_iff_fixed
#print axioms finite_confirmation
#print axioms same_bit_not_same_fixed
#print axioms asynchronous_meeting

end LogicBridge
