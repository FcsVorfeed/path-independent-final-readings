import EdgeLift

/- 在实际的编号内线与唯一出口上刻画可达终局。
   每条路径用其翻线奇偶向量表示，按构造逐边接到出口，不能凭空跳步。
   正向从运行末端倒推。两灯相消时，各接上同一条下游路径，两次相消。
   反向总是先送走最近的亮灯。允许不同路径共用边，不要求边不相交。 -/
set_option autoImplicit false
namespace Paths
open EdgeLift Endpoint
variable {V E : Type}

def zero : Wires E := ⟨fun _ => false, false⟩

def add (s t : Wires E) : Wires E :=
  ⟨fun e => s.bit e ^^ t.bit e, s.output ^^ t.output⟩

def total (p : V → Wires E) : List V → Wires E
  | [] => zero
  | v :: vs => add (p v) (total p vs)

private theorem add_zero (s : Wires E) : add s zero = s := by
  simp [add, zero]

private theorem zero_add (s : Wires E) : add zero s = s := by
  simp [add, zero]

private theorem cancel (s : Wires E) : add s s = zero := by
  simp [add, zero]

private theorem assoc (a b c : Wires E) : add (add a b) c = add a (add b c) := by
  simp [add]

private theorem comm (a b : Wires E) : add a b = add b a := by
  simp [add, Bool.xor_comm]

private theorem twice (a b : Wires E) : add (add a b) b = a := by
  rw [assoc, cancel, add_zero]

private theorem exchange (a b c : Wires E) : add (add a b) c = add (add a c) b := by
  rw [assoc, comm b c, ← assoc]

private theorem add_output (s t : Wires E) :
    add (outputFlip s) t = add s (outputFlip t) := by
  simp [add, outputFlip]

section Routes
variable [DecidableEq E]

private theorem add_edge (s t : Wires E) (e : E) :
    add (edgeFlip e s) t = add s (edgeFlip e t) := by
  unfold add edgeFlip
  congr 1
  funext i
  by_cases eq : i = e <;> simp [Endpoint.flip,eq]

/-- 一条从 v 下降至外端的路径。首个构造恰好翻一次出口线，
    第二个构造在下游路径前加一条下降内线。 -/
inductive Route (g : Graph V E) (hc : Connected g) : V → Wires E → Prop where
  | finish : Route g hc g.port (outputFlip zero)
  | step {v w : V} {e : E} {p : Wires E} (joined : Joins g e v w)
      (down : distance g hc w < distance g hc v) (tail : Route g hc w p) :
      Route g hc v (edgeFlip e p)

/-- 每盏初亮灯各选一条路径。其余点贡献零向量。 -/
def Family (g : Graph V E) (hc : Connected g) (lit : V → Bool)
    (p : V → Wires E) : Prop :=
  ∀ v, if lit v then Route g hc v (p v) else p v = zero

theorem route_exists (g : Graph V E) (hc : Connected g) (v : V) :
    ∃ p, Route g hc v p := by
  by_cases atPort : v = g.port
  · subst v
    exact ⟨_, Route.finish⟩
  obtain ⟨w,⟨e,j⟩,lt⟩ := closer g hc v atPort
  obtain ⟨p,path⟩ := route_exists g hc w
  exact ⟨_, Route.step j lt path⟩
termination_by distance g hc v

theorem each_route_exits {g : Graph V E} {hc : Connected g} {v : V} {p : Wires E}
    (r : Route g hc v p) : p.output = true := by
  induction r with
  | finish => rfl
  | step _ _ _ ih => exact ih

end Routes

section Update
variable [DecidableEq V]

private def toggle (p : V → Wires E) (v : V) (b : Wires E) : V → Wires E :=
  fun x => if x = v then add (p x) b else p x

private theorem total_toggle (p : V → Wires E) (v : V) (b : Wires E)
    {vs : List V} (nd : vs.Nodup) (mem : v ∈ vs) :
    total (toggle p v b) vs = add (total p vs) b := by
  induction vs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [total,total]
    rcases List.mem_cons.mp mem with eq|hit
    · subst x
      have same (ys : List V) (missing : v ∉ ys) : total (toggle p v b) ys = total p ys := by
        induction ys with
        | nil => rfl
        | cons u us hyp =>
          simp only [List.mem_cons,not_or] at missing
          rw [total,total,hyp missing.2]
          simp [toggle,Ne.symm missing.1]
      rw [same xs fresh]
      simp only [toggle,if_true]
      exact exchange _ _ _
    · have ne : x ≠ v := fun h => fresh (h.symm ▸ hit)
      rw [ih tail hit, assoc]
      simp [toggle,ne]

end Update

section Forward
variable [DecidableEq E]

private theorem edge_add (a b : Wires E) (e : E) :
    add a (edgeFlip e b) = edgeFlip e (add a b) := by
  unfold add edgeFlip
  congr 1
  funext i
  by_cases eq : i = e <;> simp [Endpoint.flip,eq]

private theorem edge_twice (a : Wires E) (e : E) :
    edgeFlip e (edgeFlip e a) = a := by
  unfold edgeFlip
  congr 1
  funext i
  by_cases eq : i = e <;> simp [Endpoint.flip,eq]

variable {g : Graph V E} {hc : Connected g}
  {lit : V → Bool} {p : V → Wires E} {v : V} {b : Wires E}

private theorem choose_tail (fam : Family g hc lit p) (w : V) :
    ∃ q, Route g hc w q ∧ (lit w = true → p w = q) := by
  by_cases on : lit w = true
  · exact ⟨p w, by simpa only [on, if_true] using fam w, fun _ => rfl⟩
  obtain ⟨q,r⟩ := route_exists g hc w
  exact ⟨q, r, fun yes => False.elim (on yes)⟩

variable [DecidableEq V]

private theorem family_toggle (fam : Family g hc lit p) (r : Route g hc v b)
    (agree : lit v = true → p v = b) :
    Family g hc (Endpoint.flip v lit) (toggle p v b) := by
  intro x
  by_cases same : x = v
  · subst x
    have val := fam v
    cases h : lit v with
    | false =>
      have z : p v = zero := by simpa [h] using val
      simpa [Endpoint.flip, toggle, h, z, zero_add] using r
    | true => simp [Endpoint.flip, toggle, h, agree h, cancel]
  · simpa [Endpoint.flip,toggle,same] using fam x

omit [DecidableEq E] in
private theorem flip_twice (v : V) (d : V → Bool) :
    Endpoint.flip v (Endpoint.flip v d) = d := by
  funext x
  by_cases eq : x = v <;> simp [Endpoint.flip,eq]

variable {input : V → Bool} {s t : Wires E} {n : Nat}

/-- 走到一个停机终局，必有一族从初亮点出发的路径，异或恰给出逐线差。
    有碰撞的实际走法不必本身正好包含这些路径的全部步。 -/
theorem decompose (run : Repairs g hc input n s t)
    (halt : ¬ ∃ u, Repair g hc input t u) :
    ∃ p, Family g hc (view g input s).bad p ∧ total p g.vertices = add s t := by
  induction run with
  | nil s =>
    have dark := (halt_iff _ _).mp (stop_iff.mp halt)
    refine ⟨fun _ => zero, fun v => by simp [dark v], ?_⟩
    rw [cancel]
    induction g.vertices with
    | nil => rfl
    | cons x xs ih => rw [total, ih, zero_add]
  | @cons s m t n active rest ih =>
    obtain ⟨p,fam,h⟩ := ih halt
    cases active with
    | emit on =>
      rw [view_output] at fam
      have off : Endpoint.flip g.port (view g input s).bad g.port ≠ true := by
        simp [Endpoint.flip,on]
      have ready := family_toggle fam Route.finish (fun yes => False.elim (off yes))
      simp only [flip_twice] at ready
      refine ⟨_,ready,?_⟩
      rw [total_toggle _ _ _ g.vertices_once (g.vertices_all _),h,← add_output,add_zero]
      simp [outputFlip,add]
    | @inner e v w on joined down =>
      rw [view_edge g input _ joined] at fam
      obtain ⟨q,r,agree⟩ := choose_tail fam w
      have restore := family_toggle fam r agree
      simp only [flip_twice] at restore
      have off : Endpoint.flip v (view g input s).bad v ≠ true := by
        simp [Endpoint.flip,on]
      have ready := family_toggle restore (Route.step joined down r)
        (fun yes => False.elim (off yes))
      rw [flip_twice] at ready
      refine ⟨_,ready,?_⟩
      rw [total_toggle _ _ _ g.vertices_once (g.vertices_all _),
          total_toggle _ _ _ g.vertices_once (g.vertices_all _),
          edge_add, twice, h, add_edge, edge_add, edge_twice]

end Forward

section Reverse
variable [DecidableEq V] [DecidableEq E]
variable {g : Graph V E} {hc : Connected g}
  {input : V → Bool} {s t u : Wires E} {v : V} {p : Wires E} {n k : Nat}

def Nearest (g : Graph V E) (hc : Connected g) (input : V → Bool)
    (s : Wires E) (v : V) : Prop :=
  (view g input s).bad v = true ∧ ∀ w, (view g input s).bad w = true →
    distance g hc v ≤ distance g hc w

private theorem nearest_exists (can : ∃ t, Repair g hc input s t) :
    ∃ v, Nearest g hc input s v := by
  let heights := (g.vertices.filter (view g input s).bad).map (distance g hc)
  have inList (v : V) (lit : (view g input s).bad v = true) :
      distance g hc v ∈ heights :=
    List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨g.vertices_all v,lit⟩,rfl⟩
  have nonempty : heights ≠ [] := by
    obtain ⟨t,move⟩ := can
    cases move with
    | inner lit _ _ => exact List.ne_nil_of_mem (inList _ lit)
    | emit lit => exact List.ne_nil_of_mem (inList _ lit)
  obtain ⟨v,mem,low⟩ := List.mem_map.mp (List.min_mem nonempty)
  refine ⟨v,(List.mem_filter.mp mem).2,?_⟩
  intro w lit
  rw [low]
  exact List.min_le_of_mem (inList w lit)

/-- 送走最近的一盏亮灯。可任取它的整条下降路径，下游不发生碰撞。
    最终只熄灭这一盏，其他亮灯全都保留。 -/
theorem walk_nearest (r : Route g hc v p) (near : Nearest g hc input s v) :
    Repairs g hc input ((machine g hc).height v) s (add s p) ∧
      (view g input (add s p)).bad = Endpoint.flip v (view g input s).bad := by
  induction r generalizing s with
  | finish =>
    rw [← add_output,add_zero,show (machine g hc).height g.port = 1 from (machine g hc).bottom]
    exact ⟨Repairs.cons (Repair.emit near.1) (Repairs.nil _),
      by rw [view_output]⟩
  | @step v w e q joined down path ih =>
    have wv : w ≠ v := by intro same; rw [same] at down; omega
    have off : (view g input s).bad w = false := Bool.eq_false_iff.mpr
      (fun lit => Nat.not_le_of_gt down (near.2 w lit))
    have next : Nearest g hc input (edgeFlip e s) w := by
      unfold Nearest
      rw [view_edge g input s joined]
      refine ⟨by simp [Endpoint.flip,wv,off],?_⟩
      intro x lit
      by_cases same : x = w
      · rw [same]; exact Nat.le_refl _
      by_cases original : x = v
      · rw [original]; exact Nat.le_of_lt down
      have prior : (view g input s).bad x = true := by
        simpa [Endpoint.flip,same,original] using lit
      exact Nat.le_trans (Nat.le_of_lt down) (near.2 x prior)
    obtain ⟨run,change⟩ := ih next
    have height := unit_drop g hc (v := v) (w := w) ⟨⟨e,joined⟩,down⟩
    rw [← add_edge,← height]
    exact ⟨Repairs.cons (Repair.inner near.1 joined down) run,
      by rw [change,view_edge g input s joined]; exact flip_twice _ _⟩

private theorem concatenate (a : Repairs g hc input n s t) (b : Repairs g hc input k t u) :
    Repairs g hc input (k+n) s u := by
  induction a with
  | nil => exact b
  | cons m _ ih => exact Repairs.cons m (ih b)

omit [DecidableEq E] in
private theorem shared_cancel (a b c : Wires E) : add (add a c) (add b c) = add a b := by
  rw [← assoc,exchange a c b,twice]

/-- 同时指定所有初灯的路径也能实现。依次走完一条再走下一条，
    总长度正好等于初始势能，终点不再有合法动作。 -/
theorem schedule {s : Wires E} {paths : V → Wires E}
    (fam : Family g hc (view g input s).bad paths) :
    let t := add s (total paths g.vertices)
    Repairs g hc input (energy (machine g hc) (view g input s)) s t ∧
      ¬ ∃ u, Repair g hc input t u := by
  dsimp only
  by_cases can : ∃ t, Repair g hc input s t
  · obtain ⟨a,near⟩ := nearest_exists can
    have path : Route g hc a (paths a) := by simpa only [near.1, if_true] using fam a
    obtain ⟨run,change⟩ := walk_nearest path near
    have ready : Family g hc (view g input (add s (paths a))).bad
        (toggle paths a (paths a)) := by
      rw [change]
      exact family_toggle fam path (fun _ => rfl)
    have balance : energy (machine g hc) (view g input (add s (paths a))) +
        (machine g hc).height a = energy (machine g hc) (view g input s) := by
      have old := (Endpoint.change _ (machine g hc).height (view g input s).bad a
        (machine g hc).unique ((machine g hc).covers a)).2
      simp only [near.1,if_true,Nat.add_zero] at old
      rw [energy,energy,change]
      exact old
    have pos := (machine g hc).positive a
    have tail := schedule (s := add s (paths a)) ready
    dsimp only at tail
    rw [total_toggle _ _ _ g.vertices_once (g.vertices_all a),shared_cancel] at tail
    rw [← balance]
    exact ⟨concatenate run tail.1,tail.2⟩
  · have off := (halt_iff _ _).mp (stop_iff.mp can)
    have noPaths (vs : List V) : total paths vs = zero := by
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        have z : paths v = zero := by simpa [off v] using fam v
        rw [total,z,ih,zero_add]
    have noEnergy (vs : List V) : weight (machine g hc).height vs (view g input s).bad = 0 := by
      induction vs with
      | nil => rfl
      | cons v vs ih => simp [weight,off v,ih]
    rw [noPaths,add_zero,energy,noEnergy]
    exact ⟨Repairs.nil _,can⟩
termination_by energy (machine g hc) (view g input s)
decreasing_by omega

/-- 完整终局可达，当且仅当每个初亮点各选一条由实际编号边组成的
    下降路径至外端，这些路径的异或等于全部内线和出口线的初末差。 -/
theorem terminal_iff_paths :
    ((∃ n, Repairs g hc input n s t) ∧ ¬ ∃ u, Repair g hc input t u) ↔
      ∃ paths, Family g hc (view g input s).bad paths ∧
        total paths g.vertices = add s t := by
  constructor
  · rintro ⟨⟨_,run⟩,halt⟩
    exact decompose run halt
  · rintro ⟨paths,fam,diff⟩
    have done := schedule fam
    dsimp only at done
    rw [diff,← assoc, cancel,zero_add] at done
    exact ⟨⟨_,done.1⟩,done.2⟩

end Reverse

#print axioms decompose
#print axioms walk_nearest
#print axioms schedule
#print axioms terminal_iff_paths

section Product

/- 用一位表示选中线上的符号乘积。pick 选内线，out 指是否包括出口。 -/
def score (g : Graph V E) (pick : E → Bool) (out : Bool) (s : Wires E) : Bool :=
  parity (g.edges.filter pick) s.bit ^^ (if out then s.output else false)

private theorem four (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem score_add (g : Graph V E) (pick : E → Bool) (out : Bool) (s t : Wires E) :
    score g pick out (add s t) = (score g pick out s ^^ score g pick out t) := by
  have linear (es : List E) : parity es (add s t).bit = (parity es s.bit ^^ parity es t.bit) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [parity,parity,parity,ih]
      exact four _ _ _ _
  unfold score
  rw [linear]
  cases out with
  | false => simp
  | true => exact four _ _ _ _

private theorem score_from_port (g : Graph V E) (pick : E → Bool) (out : Bool) :
    score g pick out (outputFlip zero) = out := by
  have off (es : List E) : parity es (fun _ => false) = false := by
    induction es with
    | nil => rfl
    | cons e es ih => rw [parity,ih]; rfl
  simp [score,outputFlip,zero,off]

private theorem score_total (g : Graph V E) (pick : E → Bool) (out : Bool)
    {p q : V → Wires E} (agree : ∀ v, score g pick out (p v) = score g pick out (q v))
    (vs : List V) : score g pick out (total p vs) = score g pick out (total q vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [total,total,score_add,score_add,agree,ih]

variable [DecidableEq E]

private theorem score_step (g : Graph V E) (pick : E → Bool) (out : Bool)
    (e : E) (s : Wires E) :
    score g pick out (edgeFlip e s) = (score g pick out s ^^ pick e) := by
  cases h : pick e with
  | true =>
    have yes := (Endpoint.change (g.edges.filter pick) (fun _ => 1) s.bit e
      (g.edges_once.filter pick) (List.mem_filter.mpr ⟨g.edges_all e,h⟩)).1
    simp [score,edgeFlip,yes]
  | false =>
    have no := (Endpoint.outside (g.edges.filter pick) (fun _ => 1) s.bit e
      (by simp [h])).1
    simp [score,edgeFlip,no]

def Possible (g : Graph V E) (hc : Connected g) (pick : E → Bool) (out : Bool)
    (v : V) (b : Bool) : Prop :=
  ∃ p, Route g hc v p ∧ score g pick out p = b

variable {g : Graph V E} {hc : Connected g} {pick : E → Bool}
  {out b : Bool} {v : V}

/-- 每点只需保留两个真假命题。所有右侧子问题都严格更近，出口是递推基底。 -/
theorem possible_iff :
    Possible g hc pick out v b ↔
      (v = g.port ∧ b = out) ∨
      ∃ w e, Joins g e v w ∧ distance g hc w < distance g hc v ∧
        Possible g hc pick out w (b ^^ pick e) := by
  constructor
  · rintro ⟨p,route,rfl⟩
    cases route with
    | finish => exact Or.inl ⟨rfl,score_from_port _ _ _⟩
    | @step v w e p joined down tail =>
      exact Or.inr ⟨w,e,joined,down,p,tail,by simp [score_step]⟩
  · rintro (⟨rfl,rfl⟩ | ⟨w,e,j,d,q,r,scoreQ⟩)
    · exact ⟨_,Route.finish,score_from_port _ _ _⟩
    · exact ⟨_,Route.step j d r,by simp [score_step,scoreQ]⟩

variable [DecidableEq V]

private theorem swap_route {p : V → Wires E} {d : V → Bool} {q : Wires E}
    (fam : Family g hc d p) (on : d v = true) (r : Route g hc v q) :
    Family g hc d (toggle (toggle p v (p v)) v q) := by
  have cur : Route g hc v (p v) := by simpa only [on,if_true] using fam v
  have off : Endpoint.flip v d v ≠ true := by simp [Endpoint.flip,on]
  have f := family_toggle (family_toggle fam cur (fun _ => rfl)) r
    (fun yes => False.elim (off yes))
  rwa [flip_twice] at f

def Terminal (g : Graph V E) (hc : Connected g) (input : V → Bool)
    (s t : Wires E) : Prop :=
  (∃ n, Repairs g hc input n s t) ∧ ¬ ∃ u, Repair g hc input t u

variable {input : V → Bool} {s : Wires E}

/-- 只测指定符号的乘积。所有停机结果给出同一读数，当且仅当
    没有初亮点同时拥有奇、偶两类路径。无需枚举所有完整终局。 -/
theorem fixed_product_iff :
    (∀ t u, Terminal g hc input s t → Terminal g hc input s u →
      score g pick out t = score g pick out u) ↔
    ∀ a, (view g input s).bad a = true →
      ¬ (Possible g hc pick out a false ∧ Possible g hc pick out a true) := by
  constructor
  · rintro stable a on ⟨⟨p,rp,hp⟩,⟨q,rq,hq⟩⟩
    obtain ⟨_,_,run,done⟩ := can_finish g hc input s
    obtain ⟨f,fam,_⟩ := decompose run done
    have fst := schedule (swap_route fam on rp)
    have snd := schedule (swap_route fam on rq)
    have equal := stable _ _ ⟨⟨_,fst.1⟩,fst.2⟩ ⟨⟨_,snd.1⟩,snd.2⟩
    simp only [total_toggle _ a _ g.vertices_once (g.vertices_all a),
      score_add,hp,hq] at equal
    simp at equal
  · intro fixed t u ts us
    obtain ⟨p,famP,pt⟩ := terminal_iff_paths.mp ts
    obtain ⟨q,famQ,qu⟩ := terminal_iff_paths.mp us
    have agree (a : V) : score g pick out (p a) = score g pick out (q a) := by
      have pr := famP a
      have qr := famQ a
      cases lit : (view g input s).bad a with
      | false =>
        simp only [lit,Bool.false_eq_true,if_false] at pr qr
        rw [pr,qr]
      | true =>
        simp only [lit,if_true] at pr qr
        cases x : score g pick out (p a) <;> cases y : score g pick out (q a)
        · rfl
        · exact False.elim (fixed a lit ⟨⟨_,pr,x⟩,⟨_,qr,y⟩⟩)
        · exact False.elim (fixed a lit ⟨⟨_,qr,y⟩,⟨_,pr,x⟩⟩)
        · rfl
    have eq := score_total g pick out agree g.vertices
    rw [pt,qu,score_add,score_add] at eq
    cases x : score g pick out s <;> simp [x] at eq <;> exact eq

end Product
#print axioms possible_iff
#print axioms fixed_product_iff
end Paths
