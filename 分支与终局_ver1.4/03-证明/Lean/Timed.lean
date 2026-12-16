import Paths
import Lengths

/- 终局条件、步数和最近灯优先。使用真实编号线与停机定义。
   Q 只能读取完整末态，不能读取步数或中途发生的事件。
   第二节在 Paths.lean 的构造上逐步加入选灯限制。 -/
set_option autoImplicit false
namespace Timed
open EdgeLift Paths Lengths
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {g : Graph V E} {hc : Connected g} {input : V → Bool}
  {s t u : Wires E} {n k : Nat} {Q : Wires E → Prop}

def Hit (g : Graph V E) (hc : Connected g) (input : V → Bool)
    (s : Wires E) (Q : Wires E → Prop) (n : Nat) : Prop :=
  ∃ t, Repairs g hc input n s t ∧ (¬ ∃ u, Repair g hc input t u) ∧ Q t

private theorem final_zero (halt : ¬ ∃ u, Repair g hc input t u) :
    potential g hc input t = 0 := by
  have dark := (Endpoint.halt_iff _ _).mp (stop_iff.mp halt)
  have noEnergy (vs : List V) :
      Endpoint.weight (machine g hc).height vs (view g input t).bad = 0 := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [Endpoint.weight,dark,ih]
  exact noEnergy _

/-- 任何成功的停机运行都可以拉长到同一个长度上界，而且不必换终局。 -/
theorem full_length_iff :
    (∃ n, Hit g hc input s Q n) ↔ Hit g hc input s Q (potential g hc input s) := by
  constructor
  · rintro ⟨n,t,run,halt,yes⟩
    have longest := longest_same_endpoint run
    rw [final_zero halt, Nat.sub_zero] at longest
    exact ⟨t,longest,halt,yes⟩
  · intro hit
    exact ⟨_,hit⟩

private theorem minimum {P : Nat → Prop} (w : P n) :
    ∃ lo, P lo ∧ ∀ m, P m → lo ≤ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ j, j < n ∧ P j
    · obtain ⟨j,lt,hj⟩ := ex
      exact ih j lt hj
    · exact ⟨n,w,fun m pm => Nat.le_of_not_gt (fun h => ex ⟨m,h,pm⟩)⟩

/-- 只要条件可满足，所有满足它的停机长度也是无缺口的同奇偶区间。
    特别地，Q 可以只规定任意子集上的终值。 -/
theorem predicate_interval (hit : Hit g hc input s Q n) :
    ∃ lo, Hit g hc input s Q lo ∧ ∀ k, Hit g hc input s Q k ↔
      lo ≤ k ∧ k ≤ potential g hc input s ∧ k % 2 = potential g hc input s % 2 := by
  obtain ⟨lo,best,bound⟩ := minimum hit
  refine ⟨lo,best,fun m => ?_⟩
  constructor
  · intro ok
    have lower := bound m ok
    obtain ⟨t,r,h,_⟩ := ok
    obtain ⟨c,eq,_⟩ := run_step r
    rw [final_zero h] at eq
    omega
  · rintro ⟨l,u,p⟩
    obtain ⟨t,r,h,q⟩ := best
    obtain ⟨c,eq,_⟩ := run_step r
    rw [final_zero h] at eq
    refine ⟨t,?_,h,q⟩
    obtain ⟨j,le,interval⟩ := terminal_interval r h
    have parity := ((interval lo).mp r).2.2
    exact (interval m).mpr (by omega)


/- 遇到平局时，选择器可以用点号或整个当前线态打破平局。只固定选灯，不固定出线。 -/
def Priority (g : Graph V E) (hc : Connected g) (input : V → Bool)
    (pick : Wires E → V) : Prop :=
  ∀ a v, (view g input a).bad v = true → Nearest g hc input a (pick a)

inductive Guided (g : Graph V E) (hc : Connected g) (input : V → Bool)
    (pick : Wires E → V) : Nat → Wires E → Wires E → Prop where
  | done (s) : Guided g hc input pick 0 s s
  | inner {s t : Wires E} {v w : V} {e : E} {n : Nat}
      (chosen : pick s = v) (on : (view g input s).bad v = true)
      (j : Joins g e v w) (down : distance g hc w < distance g hc v)
      (rest : Guided g hc input pick n (edgeFlip e s) t) :
      Guided g hc input pick (n+1) s t
  | emit {s t : Wires E} {n : Nat}
      (chosen : pick s = g.port) (on : (view g input s).bad g.port = true)
      (rest : Guided g hc input pick n (outputFlip s) t) :
      Guided g hc input pick (n+1) s t

variable {pick : Wires E → V}
theorem erase_choice (r : Guided g hc input pick n s t) : Repairs g hc input n s t := by
  induction r with
  | done a => exact .nil a
  | inner _ on j d _ ih => exact .cons (.inner on j d) ih
  | emit _ on _ ih => exact .cons (.emit on) ih

private theorem join (a : Guided g hc input pick n s t) (b : Guided g hc input pick k t u) :
    Guided g hc input pick (k+n) s u := by
  induction a with
  | done => exact b
  | inner who on j d _ ih => exact .inner who on j d (ih b)
  | emit who on _ ih => exact .emit who on (ih b)

/- 直接在真实网络上证明任意最近灯选择器都能送完指定的一条路径。 -/
private theorem dispatch {v : V} {p : Wires E} (priority : Priority g hc input pick)
    (r : Route g hc v p) (near : Nearest g hc input s v) (who : pick s = v) :
    Guided g hc input pick ((machine g hc).height v) s (add s p) := by
  induction r generalizing s with
  | finish =>
    have last : add s (outputFlip zero) = outputFlip s := by simp [add, outputFlip, zero]
    rw [last, show (machine g hc).height g.port = 1 from (machine g hc).bottom]
    exact .emit who near.1 (.done _)
  | @step v w e q j d route ih =>
    have diff : w ≠ v := by intro h; rw [h] at d; omega
    have dark : (view g input s).bad w = false := Bool.eq_false_iff.mpr
      (fun on => Nat.not_le_of_gt d (near.2 w on))
    have on : (view g input (edgeFlip e s)).bad w = true := by
      rw [view_edge g input s j]
      simp [Endpoint.flip,diff,dark]
    have next := priority _ w on
    have chosen : pick (edgeFlip e s) = w := by
      let a := pick (edgeFlip e s)
      have low : distance g hc a ≤ distance g hc w := next.2 _ on
      by_cases eq : a = w
      · exact eq
      have other : a ≠ v := by intro h; rw [h] at low; omega
      have lit : (view g input (edgeFlip e s)).bad a = true := next.1
      rw [view_edge g input s j] at lit
      have before : (view g input s).bad a = true := by simpa [Endpoint.flip,eq,other] using lit
      have high := near.2 _ before
      omega
    have atW : Nearest g hc input (edgeFlip e s) w := chosen ▸ next
    have ht := unit_drop g hc (v := v) (w := w) ⟨⟨e,j⟩,d⟩
    have swap : add s (edgeFlip e q) = add (edgeFlip e s) q := by
      unfold add edgeFlip
      congr 1
      funext i
      by_cases same : i = e <;> simp [Endpoint.flip, same]
    rw [swap, ← ht]
    exact .inner who near.1 j d (ih atW chosen)


/- 对每盏初灯的指定路径，消去一盏后，总翻转向量恰好少了它的贡献。 -/
omit [DecidableEq E] in
private theorem clear_total (p : V → Wires E) (a : V) {vs : List V}
    (nd : vs.Nodup) (mem : a ∈ vs) :
    Paths.total (fun v => if v = a then zero else p v) vs =
      add (Paths.total p vs) (p a) := by
  induction vs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [Paths.total, Paths.total]
    rcases List.mem_cons.mp mem with eq|hit
    · subst x
      have same (ys : List V) (missing : a ∉ ys) :
          Paths.total (fun v => if v = a then zero else p v) ys = Paths.total p ys := by
        induction ys with
        | nil => rfl
        | cons y ys hyp =>
          simp only [List.mem_cons,not_or] at missing
          rw [Paths.total,Paths.total,hyp missing.2]
          simp [Ne.symm missing.1]
      rw [same xs fresh]
      have commute (x y : Wires E) : add x y = add y x := by simp [add,Bool.xor_comm]
      rw [commute (p a) _]
      simp [add,zero]
    · have ne : x ≠ a := fun h => fresh (h.symm ▸ hit)
      rw [ih tail hit]
      simp [ne,add]

private theorem deliver (priority : Priority g hc input pick) {s : Wires E}
    {p : V → Wires E} (fam : Family g hc (view g input s).bad p) :
    Guided g hc input pick (potential g hc input s) s (add s (Paths.total p g.vertices)) := by
  by_cases live : ∃ v, (view g input s).bad v = true
  · obtain ⟨v,lit⟩ := live
    let a := pick s
    have near : Nearest g hc input s a := priority s v lit
    have path : Route g hc a (p a) := by simpa only [near.1,if_true] using fam a
    have walk := dispatch priority path near rfl
    have changed := (walk_nearest path near).2
    let q := fun w => if w = a then (zero : Wires E) else p w
    have ready : Family g hc (view g input (add s (p a))).bad q := by
      rw [changed]
      intro w
      by_cases h : w = a
      · subst w; simp [q, Endpoint.flip, near.1]
      · simpa [q, Endpoint.flip,h] using fam w
    have change : potential g hc input (add s (p a)) + (machine g hc).height a =
        potential g hc input s := by
      have old := (Endpoint.change _ (machine g hc).height (view g input s).bad a
        (machine g hc).unique ((machine g hc).covers a)).2
      simp only [near.1,if_true,Nat.add_zero] at old
      rw [potential,potential,Endpoint.energy,Endpoint.energy,changed]
      exact old
    have pos := (machine g hc).positive a
    have tail := deliver priority ready
    have sum : Paths.total q g.vertices = add (Paths.total p g.vertices) (p a) :=
      clear_total p a g.vertices_once (g.vertices_all a)
    have cancel (x y z : Wires E) : add (add x z) (add y z) = add x y := by
      have commute : add x y = add y x := by simp [add,Bool.xor_comm]
      rw [commute]
      simp [add,Bool.xor_left_comm]
    rw [sum,cancel] at tail
    rw [← change]
    exact join walk tail
  · have dark (v : V) : (view g input s).bad v = false :=
      Bool.eq_false_iff.mpr (fun h => live ⟨v,h⟩)
    have halt : ¬ ∃ t, Repair g hc input s t :=
      stop_iff.mpr ((Endpoint.halt_iff _ _).mpr dark)
    have nothing (vs : List V) : Paths.total p vs = zero := by
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        have z : p v = zero := by simpa [dark v] using fam v
        rw [Paths.total,z,ih]; rfl
    rw [final_zero halt,nothing,show add s zero = s by simp [add,zero]]
    exact .done _
termination_by potential g hc input s
decreasing_by
  dsimp [a] at change pos
  omega

/-- 任意预先固定的最近灯选择器都保留每一个可达停机终局，且可恰走初始势能步。 -/
theorem guided_terminal_iff (priority : Priority g hc input pick) :
    Terminal g hc input s t ↔
    (Guided g hc input pick (potential g hc input s) s t ∧ ¬ ∃ u, Repair g hc input t u) := by
  constructor
  · intro h
    obtain ⟨p,fam,diff⟩ := terminal_iff_paths.mp h
    have guided := deliver priority fam
    rw [diff,show add s (add s t) = t by simp [add]] at guided
    exact ⟨guided,h.2⟩
  · rintro ⟨guided,halt⟩
    exact ⟨⟨_,erase_choice guided⟩,halt⟩

theorem guided_hit_iff (priority : Priority g hc input pick) :
    (∃ n, Hit g hc input s Q n) ↔
    ∃ t, Guided g hc input pick (potential g hc input s) s t ∧
      (¬ ∃ u, Repair g hc input t u) ∧ Q t := by
  constructor
  · rintro ⟨n,t,run,halt,goal⟩
    exact ⟨t, ((guided_terminal_iff priority).mp ⟨⟨n,run⟩,halt⟩).1, halt, goal⟩
  · rintro ⟨t,r,h,q⟩
    exact ⟨_,t,erase_choice r,h,q⟩

omit [DecidableEq E] in
/-- 选择器确实存在。停机时没有待选灯，选择器的返回值无关紧要。 -/
theorem priority_exists (g : Graph V E) (hc : Connected g) (input : V → Bool) :
    ∃ pick, Priority g hc input pick := by
  have one (s : Wires E) : ∃ v, ∀ w, (view g input s).bad w = true →
      Nearest g hc input s v := by
    by_cases ex : ∃ w, (view g input s).bad w = true
    · obtain ⟨w,on⟩ := ex
      let heights := (g.vertices.filter (view g input s).bad).map (distance g hc)
      have contains (u : V) (lit : (view g input s).bad u = true) :
          distance g hc u ∈ heights :=
        List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨g.vertices_all u,lit⟩,rfl⟩
      have nonempty : heights ≠ [] := List.ne_nil_of_mem (contains w on)
      obtain ⟨v,mem,low⟩ := List.mem_map.mp (List.min_mem nonempty)
      refine ⟨v, fun _ _ => ⟨(List.mem_filter.mp mem).2, ?_⟩⟩
      intro x lit
      rw [low]
      exact List.min_le_of_mem (contains x lit)
    · exact ⟨g.port,fun w lit => False.elim (ex ⟨w,lit⟩)⟩
  exact ⟨fun s => Classical.choose (one s), fun s => Classical.choose_spec (one s)⟩

/-- 最近灯策略下每一步消耗恰好一个势能单位，包括未停机的前缀。 -/
theorem guided_clock (priority : Priority g hc input pick) (r : Guided g hc input pick n s t) :
    potential g hc input s = potential g hc input t + n := by
  induction r with
  | done => simp
  | @emit s t n _ on _ ih =>
    have old := (Endpoint.change _ (machine g hc).height (view g input s).bad
      (machine g hc).port (machine g hc).unique ((machine g hc).covers _)).2
    have hit : (view g input s).bad (machine g hc).port = true := on
    simp only [hit,if_true,Nat.add_zero,(machine g hc).bottom] at old
    have eq : potential g hc input s = potential g hc input (outputFlip s) + 1 := by
      rw [potential,potential,view_output]; exact old.symm
    omega
  | @inner s t v w e n chosen on j d _ ih =>
    have near := priority s v on
    rw [chosen] at near
    have dark : (view g input s).bad w = false := Bool.eq_false_iff.mpr
      (fun lit => Nat.not_le_of_gt d (near.2 w lit))
    have ne : w ≠ v := by intro eq; rw [eq] at d; omega
    let net := machine g hc
    have unit := unit_drop g hc (v:=v) (w:=w) ⟨⟨e,j⟩,d⟩
    have old := (Endpoint.change _ net.height (view g input s).bad v net.unique (net.covers v)).2
    have new := (Endpoint.change _ net.height (Endpoint.flip v (view g input s).bad) w
      net.unique (net.covers w)).2
    have same : Endpoint.flip v (view g input s).bad w = (view g input s).bad w := if_neg ne
    simp only [on, if_true, Nat.add_zero] at old
    simp only [same,dark,Bool.false_eq_true,if_false,Nat.add_zero] at new
    have eq : potential g hc input s = potential g hc input (edgeFlip e s) + 1 := by
      rw [potential,potential,view_edge g input _ j]
      simp only [Endpoint.energy]
      unfold net at old new
      omega
    omega

theorem guided_finish_length (priority : Priority g hc input pick)
    (r : Guided g hc input pick n s t) (halt : ¬ ∃ u, Repair g hc input t u) :
    n = potential g hc input s := by
  have h := guided_clock priority r
  rw [final_zero halt,Nat.zero_add] at h
  exact h.symm

#print axioms priority_exists
#print axioms guided_clock
#print axioms guided_finish_length
#print axioms erase_choice
#print axioms guided_terminal_iff
#print axioms guided_hit_iff
#print axioms full_length_iff
#print axioms predicate_interval
end Timed
