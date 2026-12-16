import EdgeLift

/- 给定同一初态和同一可达终态（包括全部编号内边、出口线），
   问有哪些合法运行长度。无需假设每个静态解都可达。
   还证明同一结论适用于在两个指定状态之间的合法前缀。
   依赖 EdgeLift 中由最短距离给出的标号、任意亮灯点的任意合法下降步。 -/
set_option autoImplicit false
namespace Lengths
open EdgeLift Endpoint

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {g : Graph V E} {hc : Connected g} {input : V → Bool}
variable {s t u : Wires E} {n k : Nat}

noncomputable def potential (g : Graph V E) (hc : Connected g)
    (input : V → Bool) (s : Wires E) :=
  energy (machine g hc) (view g input s)

private theorem restore_edge (e f : E) (s : Wires E) :
    edgeFlip f (edgeFlip e (edgeFlip f s)) = edgeFlip e s := by
  unfold edgeFlip
  congr 1
  funext i
  by_cases hi : i = f <;> by_cases hj : i = e <;>
    simp only [Endpoint.flip, hi, hj] <;> simp_all

private theorem restore_output (e : E) (s : Wires E) :
    outputFlip (edgeFlip e (outputFlip s)) = edgeFlip e s := by
  simp [outputFlip, edgeFlip]

/-- 若 v 和下一级 w 均亮，直接沿 e 从 v 到 w 会使两盏灯一起熄灭。
    可先从 w 合法走一次，再走 e，再沿原来的线从 w 走一次。
    这三步的终态与直接走 e 完全相同，连平行边的编号也保留。 -/
theorem expand_collision {v w : V} {e : E}
    (lit : (view g input s).bad v = true)
    (paired : (view g input s).bad w = true)
    (joined : Joins g e v w)
    (toward : distance g hc w < distance g hc v) :
    Repairs g hc input 3 s (edgeFlip e s) := by
  have vw : v ≠ w := by intro eq; rw [eq] at toward; omega
  by_cases port : w = g.port
  · subst w
    have start : Repair g hc input s (outputFlip s) := Repair.emit paired
    have middle : Repair g hc input (outputFlip s) (edgeFlip e (outputFlip s)) := by
      refine Repair.inner ?_ joined toward
      rw [view_output]
      simp [Endpoint.flip, vw, lit]
    have last : Repair g hc input (edgeFlip e (outputFlip s))
        (outputFlip (edgeFlip e (outputFlip s))) := by
      apply Repair.emit
      rw [view_edge g input _ joined,view_output]
      simp [Endpoint.flip, Ne.symm vw, paired]
    rw [restore_output] at last
    exact Repairs.cons start (Repairs.cons middle (Repairs.cons last (Repairs.nil _)))
  · obtain ⟨x,⟨f,j⟩,lower⟩ := closer g hc w port
    have vx : v ≠ x := by intro eq; rw [eq] at toward; omega
    have wx : w ≠ x := by intro eq; rw [eq] at lower; omega
    have start : Repair g hc input s (edgeFlip f s) := Repair.inner paired j lower
    have middle : Repair g hc input (edgeFlip f s) (edgeFlip e (edgeFlip f s)) := by
      refine Repair.inner ?_ joined toward
      rw [view_edge g input _ j]
      simp [Endpoint.flip, vw, vx, lit]
    have last : Repair g hc input (edgeFlip e (edgeFlip f s))
        (edgeFlip f (edgeFlip e (edgeFlip f s))) := by
      refine Repair.inner ?_ j lower
      rw [view_edge g input _ joined,view_edge g input _ j]
      simp [Endpoint.flip, Ne.symm vw, wx, paired]
    rw [restore_edge] at last
    exact Repairs.cons start (Repairs.cons middle (Repairs.cons last (Repairs.nil _)))

theorem one_step (r : Repair g hc input s t) :
    ∃ c : Nat, potential g hc input s = potential g hc input t + 1 + 2*c ∧
      (0 < c → Repairs g hc input 3 s t) := by
  cases r with
  | emit lit =>
    have old := (Endpoint.change _ (machine g hc).height (view g input s).bad
      (machine g hc).port (machine g hc).unique ((machine g hc).covers _)).2
    have hit : (view g input s).bad (machine g hc).port = true := lit
    simp only [hit, if_true, Nat.add_zero, (machine g hc).bottom] at old
    refine ⟨0, ?_, by omega⟩
    rw [potential, potential, view_output, Nat.mul_zero, Nat.add_zero]
    exact old.symm
  | @inner e v w lit joined toward =>
    let net := machine g hc
    have link : net.route v w := ⟨⟨e,joined⟩,toward⟩
    have unit := unit_drop g hc link
    have ne : w ≠ v := by intro eq; rw [eq] at toward; omega
    have old := (Endpoint.change _ net.height (view g input s).bad v
      net.unique (net.covers v)).2
    have new := (Endpoint.change _ net.height (Endpoint.flip v (view g input s).bad) w
      net.unique (net.covers w)).2
    have same : Endpoint.flip v (view g input s).bad w = (view g input s).bad w :=
      if_neg ne
    simp only [lit, if_true, Nat.add_zero] at old
    cases b : (view g input s).bad w with
    | false =>
      refine ⟨0, ?_, by omega⟩
      simp only [same, b, Bool.false_eq_true, if_false, Nat.add_zero] at new
      rw [potential, potential, view_edge g input _ joined]
      simp only [energy]
      unfold net at old new
      omega
    | true =>
      refine ⟨net.height w, ?_, fun _ => expand_collision lit b joined toward⟩
      simp only [same, b, if_true, Nat.add_zero] at new
      rw [potential, potential, view_edge g input _ joined]
      simp only [energy]
      unfold net at old new ⊢
      omega

private theorem append_run (r : Repairs g hc input n s t) (z : Repairs g hc input k t u) :
    Repairs g hc input (k+n) s u := by
  induction r with
  | nil => exact z
  | cons m _ ih => exact Repairs.cons m (ih z)

/-- 步长差为偶数。若还未达到势能差，可给这条运行增加两步而保持终态。 -/
theorem run_step (r : Repairs g hc input n s t) :
    ∃ c : Nat, potential g hc input s = potential g hc input t + n + 2*c ∧
      (0 < c → Repairs g hc input (n+2) s t) := by
  induction r with
  | nil => exact ⟨0, by omega, by omega⟩
  | @cons s m t n first rest ih =>
    obtain ⟨i, hi, extendFirst⟩ := one_step first
    obtain ⟨j, hj, extendRest⟩ := ih
    refine ⟨i+j, by omega, ?_⟩
    intro positive
    by_cases h : 0 < i
    · have longer := append_run (extendFirst h) rest
      exact longer
    · exact Repairs.cons first (extendRest (by omega))

theorem add_pairs (r : Repairs g hc input n s t) (i : Nat)
    (bound : potential g hc input t + n + 2*i ≤ potential g hc input s) :
    Repairs g hc input (n + 2*i) s t := by
  induction i with
  | zero => simpa using r
  | succ i ih =>
    obtain ⟨j, eq, longer⟩ := run_step (ih (by omega))
    rw [show n + 2 * (i+1) = n + 2*i + 2 by omega]
    exact longer (by omega)

/-- 固定两个端点时，势能差这个上界总能达到，甚至无需 t 为停机状态。 -/
theorem longest_same_endpoint (r : Repairs g hc input n s t) :
    Repairs g hc input (potential g hc input s - potential g hc input t) s t := by
  obtain ⟨i,eq,_⟩ := run_step r
  rw [show potential g hc input s - potential g hc input t = n + 2*i by omega]
  exact add_pairs r i (by omega)

/-- 对任意可达的指定完整末态，即使还未停机，合法步数恰好构成一个
    公差为 2 的区间，最大值是起点势能减去末态势能。 -/
theorem prefix_interval (r : Repairs g hc input n s t) :
    ∃ lo : Nat, lo ≤ n ∧ ∀ k,
      Repairs g hc input k s t ↔ lo ≤ k ∧
        potential g hc input t + k ≤ potential g hc input s ∧ k % 2 = lo % 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases shorter : ∃ j, j < n ∧ Repairs g hc input j s t
    · obtain ⟨j,lt,jr⟩ := shorter
      obtain ⟨lo,le,exactly⟩ := ih j lt jr
      exact ⟨lo,by omega,exactly⟩
    · refine ⟨n, Nat.le_refl n, ?_⟩
      intro k
      constructor
      · intro rk
        have ge : n ≤ k := Nat.le_of_not_gt (fun lt => shorter ⟨k,lt,rk⟩)
        obtain ⟨a, ha, _⟩ := run_step r
        obtain ⟨b, hb, _⟩ := run_step rk
        exact ⟨ge, by omega, by omega⟩
      · rintro ⟨lo,hi,mod⟩
        have eq : n + 2*((k-n)/2) = k := by omega
        have ext := add_pairs r ((k-n)/2) (by omega)
        rwa [eq] at ext

/-- 当 t 确实停机时，所有可达终局共享最大步数，但最短步数可能不同。 -/
theorem terminal_interval (r : Repairs g hc input n s t)
    (halt : ¬ ∃ u, Repair g hc input t u) :
    ∃ lo : Nat, lo ≤ n ∧ ∀ k,
      Repairs g hc input k s t ↔ lo ≤ k ∧ k ≤ potential g hc input s ∧
        k % 2 = lo % 2 := by
  have off := (halt_iff _ _).mp (stop_iff.mp halt)
  have zero (vs : List V) :
      weight (machine g hc).height vs (view g input t).bad = 0 := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [weight, off v, ih]
  have z : potential g hc input t = 0 := zero _
  simpa only [z, Nat.zero_add] using prefix_interval r

#print axioms expand_collision
#print axioms run_step
#print axioms longest_same_endpoint
#print axioms prefix_interval
#print axioms terminal_interval

section Highest

/- 每步任选一个高度最大的亮点；同高度时选择自由。每次只处理一根线。
   一个点一旦处理完毕，之后不会再亮，因为所有将来的新亮点都比它低。 -/
def Top (g : Graph V E) (hc : Connected g) (input : V → Bool)
    (s : Wires E) (v : V) : Prop :=
  (view g input s).bad v = true ∧ ∀ w, (view g input s).bad w = true →
    distance g hc w ≤ distance g hc v

inductive HighStep (g : Graph V E) (hc : Connected g) (input : V → Bool) :
    Wires E → Wires E → Prop where
  | inner {s : Wires E} {e : E} {v w : V}
      (top : Top g hc input s v) (joined : Joins g e v w)
      (toward : distance g hc w < distance g hc v) :
      HighStep g hc input s (edgeFlip e s)
  | emit {s : Wires E} (top : Top g hc input s g.port) :
      HighStep g hc input s (outputFlip s)

inductive HighRun (g : Graph V E) (hc : Connected g) (input : V → Bool) :
    Nat → Wires E → Wires E → Prop where
  | nil (z) : HighRun g hc input 0 z z
  | cons {s t u n} : HighStep g hc input s t → HighRun g hc input n t u →
      HighRun g hc input (n+1) s u

theorem high_legal (r : HighStep g hc input s t) : Repair g hc input s t := by
  cases r with
  | inner top edge closer => exact Repair.inner top.1 edge closer
  | emit top => exact Repair.emit top.1

theorem high_run_legal (r : HighRun g hc input n s t) : Repairs g hc input n s t := by
  induction r with
  | nil => exact Repairs.nil _
  | cons first _ ih => exact Repairs.cons (high_legal first) ih

private theorem high_progress (can : ∃ t, Repair g hc input s t) :
    ∃ t, HighStep g hc input s t := by
  let heights := (g.vertices.filter (view g input s).bad).map (distance g hc)
  have mem (v : V) (hv : (view g input s).bad v = true) :
      distance g hc v ∈ heights :=
    List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨g.vertices_all v,hv⟩,rfl⟩
  have nonempty : heights ≠ [] := by
    obtain ⟨t,step⟩ := can
    cases step with
    | inner lit _ _ => exact List.ne_nil_of_mem (mem _ lit)
    | emit lit => exact List.ne_nil_of_mem (mem _ lit)
  obtain ⟨v,hit,peak⟩ := List.mem_map.mp (List.max_mem nonempty)
  have top : Top g hc input s v := by
    refine ⟨(List.mem_filter.mp hit).2, ?_⟩
    intro w lit
    rw [peak]
    exact List.le_max_of_mem (mem w lit)
  by_cases port : v = g.port
  · subst v
    exact ⟨_,HighStep.emit top⟩
  · obtain ⟨w,⟨e,j⟩,lt⟩ := closer g hc v port
    exact ⟨_,HighStep.inner top j lt⟩

private theorem high_effect (step : HighStep g hc input s t) :
    ∃ v, Top g hc input s v ∧ (view g input t).bad v = false ∧
      ∀ w, (view g input t).bad w = true →
        (view g input s).bad w = true ∨ distance g hc w < distance g hc v := by
  cases step with
  | emit top =>
    refine ⟨g.port,top,?_,?_⟩
    · rw [view_output]; simp [Endpoint.flip, top.1]
    · intro w lit
      rw [view_output] at lit
      by_cases h : w = g.port
      · subst w; exact Or.inl top.1
      · exact Or.inl (by simpa [Endpoint.flip,h] using lit)
  | @inner e v w top joined lt =>
    have vw : v ≠ w := by intro eq; rw [eq] at lt; omega
    refine ⟨v, top, ?_, ?_⟩
    · rw [view_edge g input _ joined]; simp [Endpoint.flip, vw, top.1]
    · intro u lit
      rw [view_edge g input _ joined] at lit
      by_cases same : u = v
      · subst u; exact Or.inl top.1
      by_cases next : u = w
      · subst u; exact Or.inr lt
      exact Or.inl (by simpa [Endpoint.flip, same, next] using lit)

/- xs 包含所有目前可能处理的点，即所有在亮点中或严格低于某个亮点的点。 -/
private theorem high_length (run : HighRun g hc input n s t) (xs : List V)
    (covers : ∀ v, (view g input s).bad v = true →
      ∀ x, x = v ∨ distance g hc x < distance g hc v → x ∈ xs) :
    n ≤ xs.length := by
  induction run generalizing xs with
  | nil => omega
  | @cons s t u n r _ ih =>
    obtain ⟨v,top,off,transfer⟩ := high_effect r
    have hit := covers v top.1 v (Or.inl rfl)
    have bound : n ≤ (xs.erase v).length := by
      apply ih
      intro w lit x smaller
      have wv : w ≠ v := by intro eq; rw [eq,off] at lit; contradiction
      have wle : distance g hc w ≤ distance g hc v := by
        rcases transfer w lit with old|lo
        · exact top.2 w old
        · exact Nat.le_of_lt lo
      have xv : x ≠ v := by
        rcases smaller with eq|lt
        · exact eq ▸ wv
        · intro same; rw [same] at lt; omega
      rw [List.mem_erase_of_ne xv]
      rcases transfer w lit with old|lo
      · exact covers w old x smaller
      · apply covers v top.1 x
        right
        rcases smaller with eq|lt
        · rw [eq]; exact lo
        · omega
    have len := List.length_erase_of_mem hit
    have nz := List.length_pos_of_mem hit
    omega

theorem highest_bound (run : HighRun g hc input n s t) : n ≤ g.vertices.length :=
  high_length run g.vertices (fun _ _ x _ => g.vertices_all x)

theorem highest_finishes (g : Graph V E) (hc : Connected g)
    (input : V → Bool) (s : Wires E) :
    ∃ n t, HighRun g hc input n s t ∧ ¬ ∃ u, Repair g hc input t u := by
  by_cases can : ∃ t, Repair g hc input s t
  · obtain ⟨t,r⟩ := high_progress can
    have decrease := (step (step_projects (high_legal r))).2
    obtain ⟨n,u,history,done⟩ := highest_finishes g hc input t
    exact ⟨n+1,u,HighRun.cons r history,done⟩
  · exact ⟨0,s,HighRun.nil s,can⟩
termination_by energy (machine g hc) (view g input s)
end Highest
#print axioms highest_finishes
#print axioms highest_bound
#print axioms high_run_legal
end Lengths
