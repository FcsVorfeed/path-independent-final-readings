import Paths
import Coherence

/- 采用原版的真实动作、Terminal、syndrome、outside、kernel 和逐线异或。
   可见谓词由调用者给定。论文只把它用于活动线的子集。
   后一节仅形式化计数和割不等式，不预设图归约已经形式化。 -/
set_option autoImplicit false

namespace ReachFormula
open EdgeLift Counting
section Real
variable {V E : Type} [DecidableEq E] [DecidableEq V]
    {g : Graph V E} {hc : Connected g} {b : V → Bool}
    {s t z c : Wires E} {S : E → Bool}

def Closed (g : Graph V E) (hc : Connected g) (b : V → Bool) (s : Wires E) (S : E → Bool) :=
  ∀ t, Paths.Terminal g hc b s t → ∀ c, Coherence.kernel g S c →
    Paths.Terminal g hc b s (translate t c)

def FullFiber (g : Graph V E) (hc : Connected g) (b : V → Bool) (s : Wires E) (S : E → Bool) :=
  ∀ t, Paths.Terminal g hc b s t → ∀ z, Counting.syndrome g z = b →
    Coherence.outside S z = Coherence.outside S t → Paths.Terminal g hc b s z

def One (g : Graph V E) (S : E → Bool) (c : Wires E) :=
  c ≠ Coherence.zero ∧ Coherence.kernel g S c ∧
  ∀ d, Coherence.kernel g S d → d = Coherence.zero ∨ d = c

def HasMate (g : Graph V E) (hc : Connected g) (b : V → Bool)
    (s : Wires E) (S : E → Bool) (t : Wires E) :=
  ∃ z, Paths.Terminal g hc b s z ∧ z ≠ t ∧ Coherence.outside S z = Coherence.outside S t

theorem terminal_syndrome (ht : Paths.Terminal g hc b s t) : syndrome g t = b :=
  (Counting.balanced_iff g b t).mp ((Endpoint.halt_iff _ _).mp (stop_iff.mp ht.2))

theorem legal_partner (ht : Paths.Terminal g hc b s t) (kk : Coherence.kernel g S c) :
    syndrome g (translate t c) = b ∧ Coherence.outside S (translate t c) = Coherence.outside S t := by
  have aux : Coherence.kernel g S (translate t (translate t c)) := by rw [twice];exact kk
  obtain ⟨p,q⟩ := (Coherence.same_block g S t (translate t c)).mp aux
  exact ⟨p.symm.trans (terminal_syndrome ht), q.symm⟩

theorem closed_iff_full :
    Closed g hc b s S ↔ FullFiber g hc b s S := by
  constructor
  · intro cl t ht z hz same
    have kk := (Coherence.same_block g S t z).mpr
      ⟨(terminal_syndrome ht).trans hz.symm,same.symm⟩
    simpa only [twice] using cl t ht _ kk
  · intro full t ht c kk
    have pair := legal_partner ht kk
    exact full t ht _ pair.1 pair.2

theorem closed_iff_path :
    Closed g hc b s S ↔
      ∀ t, Paths.Terminal g hc b s t → ∀ c, Coherence.kernel g S c →
        ∃ p, Paths.Family g hc (view g b s).bad p ∧
          Paths.total p g.vertices = Paths.add s (translate t c) := by
  constructor
  · intro h t ht c kk
    exact Paths.terminal_iff_paths.mp (h t ht c kk)
  · intro h t ht c kk
    exact Paths.terminal_iff_paths.mpr (h t ht c kk)

theorem only_mate (hc1 : One g S c) (ht : Paths.Terminal g hc b s t)
    (hz : Paths.Terminal g hc b s z) (ne : z ≠ t)
    (same : Coherence.outside S z = Coherence.outside S t) : z = translate t c := by
  have kk := (Coherence.same_block g S t z).mpr
    ⟨(terminal_syndrome ht).trans (terminal_syndrome hz).symm,same.symm⟩
  have diff := (hc1.2.2 _ kk).resolve_left (fun h => ne ((Coherence.cancel_left t z).mp h).symm)
  rw [← diff,twice]

theorem mate_iff (hc1 : One g S c) (ht : Paths.Terminal g hc b s t) :
    HasMate g hc b s S t ↔ Paths.Terminal g hc b s (translate t c) := by
  constructor
  · rintro ⟨z,hz,ne,same⟩
    rwa [← only_mate hc1 ht hz ne same]
  · intro hz
    refine ⟨translate t c,hz,?_,(legal_partner ht hc1.2.1).2⟩
    intro eq
    have bad := (Coherence.cancel_left t (translate t c)).mpr eq.symm
    rw [twice] at bad
    exact hc1.1 bad

theorem single_full (hc1 : One g S c) :
    Closed g hc b s S ↔ ∀ t, Paths.Terminal g hc b s t → HasMate g hc b s S t := by
  constructor
  · intro cl t ht
    exact (mate_iff hc1 ht).mpr (cl t ht c hc1.2.1)
  · intro every t ht d kd
    rcases hc1.2.2 _ kd with zero|rfl
    · have e : translate t d = t := by rw [zero];cases t;simp [translate,Coherence.zero]
      rw [e];exact ht
    · exact (mate_iff hc1 ht).mp (every t ht)
end Real

section Arithmetic
/-- 每条跨界线都要按静态条件取值。量词覆盖所有重量，奇偶由区域内灯数确定。 -/
def AllowsAll (m b : Nat) := ∀ j, j ≤ m → j % 2 = b % 2 → j ≤ b

theorem cut_iff (m b : Nat) : AllowsAll m b ↔ m ≤ b+1 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have e := h (b+2) (by omega) (by omega)
    omega
  · intro h j jm hp
    omega

/-- 非空相容支撑，单圈双元素组数为 a，单元素组数为 f。
    只给计数等式，量子迹距离由论文第 2 页证明。 -/
theorem pair_identity (N R a f : Nat) (n : N=2*a+f) (r : R=a+f) :
    2*N=2*R+2*a ∧ (2*a=N ↔ f=0) := by omega

/-- 设割含 e 个边节点、s 个顶点节点，且 m 是输入图边数。
    补覆盖所用数 s+(m-e) 不超过 K。整数用显式强制转换，避免截断。 -/
theorem cover_budget (m K s e : Nat) (bound : e ≤ m) :
    ((2:Int)-(m:Int)+(K:Int)-(s:Int)+(e:Int) ≥ 2) ↔ s+(m-e)≤K := by omega

theorem forced_gap (m K t : Nat) (a : t ≤ K) (k : K ≤ m) :
    3*m-K+t ≤ 3*m := by omega

theorem cut_failure (m b : Nat) (p : m=b+2) :
    ¬AllowsAll m b := by rw [cut_iff];omega

end Arithmetic
end ReachFormula
