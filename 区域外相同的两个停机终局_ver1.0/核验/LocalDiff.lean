import ReachCoh

/- “两个不同的合法停机终局”直接沿用实际编号内线和出口的 Terminal。
   Span 由完整的终局差生成，不先删去区外坐标。
   本文件检验每盏初灯至多三种路径或更一般的局部闭合假设。
   三条覆盖路线、圈空间基和困难性归约由正文证明。 -/
set_option autoImplicit false
namespace LocalDiff
open EdgeLift Paths ReachCoh
variable {V E : Type}

def Few (P : Wires E → Prop) : Prop :=
  ∀ a b c d, P a → P b → P c → P d →
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d

def Compress (P : Wires E → Prop) : Prop :=
  ∀ a b c d, P a → P b → P c → P d →
    ∃ u v, P u ∧ P v ∧ add u v = add (add a b) (add c d)

private theorem mix (a b c d : Wires E) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  have f (j k l m : Bool) : ((j ^^ k) ^^ (l ^^ m)) = ((j ^^ l) ^^ (k ^^ m)) := by
    cases j <;> cases k <;> cases l <;> cases m <;> rfl
  unfold add
  congr 1
  · funext e
    exact f _ _ _ _
  · exact f _ _ _ _
private theorem swap (a b : Wires E) : add a b = add b a := by
  simp [add,Bool.xor_comm]
private theorem dropLeft (a b : Wires E) : add (add a a) b = b := by
  simp [add]
private theorem dropRight (a b : Wires E) : add a (add b b) = a := by
  simp [add]

theorem few_compress {P : Wires E → Prop} (h : Few P) : Compress P := by
  intro a b c d ha hb hc hd
  rcases h a b c d ha hb hc hd with eq|eq|eq|eq|eq|eq
  · exact ⟨c,d,hc,hd,by rw [eq, dropLeft]⟩
  · exact ⟨b,d,hb,hd,by rw [mix, eq, dropLeft]⟩
  · exact ⟨b,c,hb,hc,by rw [swap c d, mix, eq, dropLeft]⟩
  · exact ⟨a,d,ha,hd,by rw [swap a b, mix, eq, dropLeft]⟩
  · exact ⟨a,c,ha,hc,by rw [mix, eq, dropRight]⟩
  · exact ⟨a,b,ha,hb,by rw [eq, dropRight]⟩

private theorem distribute (p q : V → Wires E) (vs : List V) :
    total (fun v => add (p v) (q v)) vs = add (total p vs) (total q vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [total, total, total, ih, mix]

inductive Span (R : Wires E → Prop) : Wires E → Prop where
  | nil : Span R zero
  | step {a d} (ha : R a) (hd : Span R d) : Span R (add a d)

section Actual
variable [DecidableEq V] [DecidableEq E]
    {g : Graph V E} {hc : Connected g} {b : V → Bool} {s : Wires E}

def Lamps (g : Graph V E) (hc : Connected g) (b : V → Bool) (s : Wires E)
    (Q : (Wires E → Prop) → Prop) : Prop :=
  ∀ v, (view g b s).bad v = true → Q (Route g hc v)

theorem zero_realized : HasDifference g hc b s zero := by
  have choose (v : V) : ∃ u, if (view g b s).bad v then Route g hc v u else u = zero := by
    cases (view g b s).bad v
    · exact ⟨zero,rfl⟩
    · exact route_exists g hc v
  obtain ⟨p,hp⟩ := Classical.skolem.mp choose
  exact (difference_iff _).mpr ⟨p,p,hp,hp,by simp [add,zero]⟩

theorem xor_realized (h : Lamps g hc b s Compress) {x y : Wires E}
    (hx : HasDifference g hc b s x) (hy : HasDifference g hc b s y) :
    HasDifference g hc b s (add x y) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := (difference_iff x).mp hx
  obtain ⟨r,t,hr,ht,rfl⟩ := (difference_iff y).mp hy
  let L (v : V) (w : Wires E) := if (view g b s).bad v then Route g hc v w else w = zero
  have localH (v : V) : Compress (L v) := by
    unfold L
    by_cases on : (view g b s).bad v = true
    · simp only [on, if_true]
      exact h v on
    · simp only [on]
      apply few_compress
      intro a b c d ha hb _ _
      exact Or.inl (ha.trans hb.symm)
  have each (v : V) : ∃ z : Wires E × Wires E,
      L v z.1 ∧ L v z.2 ∧ add z.1 z.2 = add (add (p v) (q v)) (add (r v) (t v)) := by
    obtain ⟨a,c,ha,hc',e⟩ := localH v _ _ _ _ (hp v) (hq v) (hr v) (ht v)
    exact ⟨(a,c),ha,hc',e⟩
  obtain ⟨z,hz⟩ := Classical.skolem.mp each
  apply (difference_iff _).mpr
  refine ⟨fun v => (z v).1,fun v => (z v).2,fun v => (hz v).1,fun v => (hz v).2.1,?_⟩
  have eq := funext (fun v => (hz v).2.2)
  rw [← distribute, eq, distribute, distribute, distribute]

theorem span_realized (h : Lamps g hc b s Compress) (d : Wires E) :
    Span (HasDifference g hc b s) d ↔ HasDifference g hc b s d := by
  constructor
  · intro hs
    induction hs with
    | nil => exact zero_realized
    | step hd _ ih => exact xor_realized h hd ih
  · intro hd
    have ez : add d zero = d := by simp [add,zero]
    simpa only [ez] using (Span.step hd Span.nil)

theorem collision_span (h : Lamps g hc b s Few) (S : E → Bool) :
    Collision g hc b s S ↔ ∃ d, d ≠ zero ∧ Coherence.kernel g S d ∧
      Span (HasDifference g hc b s) d := by
  have co : Lamps g hc b s Compress := fun v hv => few_compress (h v hv)
  rw [collision_iff]
  simp only [span_realized co, difference_iff]

end Actual

/- 阴性对照。四条平行出口前的末段用四个内线坐标编码，出口皆翻转。
   四个向量全部异或所得的 1111 不可能是任意两个向量的异或。 -/
inductive Four where
  | a | b | c | d
deriving DecidableEq

def one (i : Four) : Wires Four := ⟨fun j => decide (i = j),true⟩

theorem four_fail : ¬ Compress (fun w => ∃ i, w = one i) := by
  intro h
  obtain ⟨_,_,⟨i,rfl⟩,⟨j,rfl⟩,eq⟩ :=
    h _ _ _ _ ⟨Four.a,rfl⟩ ⟨Four.b,rfl⟩ ⟨Four.c,rfl⟩ ⟨Four.d,rfl⟩
  let bits (z : Wires Four) := (z.bit Four.a,z.bit Four.b,z.bit Four.c,z.bit Four.d)
  have bad (u v : Four) : bits (add (one u) (one v)) ≠
      bits (add (add (one Four.a) (one Four.b)) (add (one Four.c) (one Four.d))) := by
    cases u <;> cases v <;> decide
  exact bad i j (congrArg bits eq)
end LocalDiff
