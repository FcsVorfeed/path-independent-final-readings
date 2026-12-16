import TimedMatching

/- 仅适用于 Matching.graph 的五层接线和 Matching.pin 的目标。
   结合 8q,8q+2,…,10q 的构造，排除 8q 之前的所有合格停机运行。
   第一层是出口节点。给队伍点的亮灯记 1 分，收集点的亮灯记 2 分，
   给负的分支线记 3 分，给负的中继到出口点的线记 1 分。其他项记 0 分。
   每次实际翻线最多增加 1 分。合格且停机时每对中继一共贡献 8 分。 -/
set_option autoImplicit false
namespace MatchingBounds
open EdgeLift Endpoint Matching

variable {X Y Z T A B : Type}

private def onNode : Node X Y Z T → Nat
  | .triple _ => 1
  | .collect _ => 2
  | _ => 0

private def onWire : Wire Z T → Nat
  | .fan _ _ => 3
  | .tail _ _ => 1
  | _ => 0

private theorem change_le [DecidableEq A] (xs : List A) (f : A → Nat) (d : A → Bool)
    (x : A) (nd : xs.Nodup) (mem : x ∈ xs) :
    weight f xs (flip x d) ≤ weight f xs d + f x := by
  have delta := (Endpoint.change xs f d x nd mem).2
  cases eq : d x <;> simp only [eq, Bool.false_eq_true, if_true, if_false] at delta <;> omega

private theorem weight_zero (xs : List A) (f : A → Nat) (d : A → Bool)
    (vanish : ∀ v, d v = true → f v = 0) : weight f xs d = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [weight, ih]
    split
    · rename_i h
      rw [vanish x h]
    · rfl

private theorem weight_append (f : A → Nat) (d : A → Bool) (xs ys : List A) :
    weight f (xs ++ ys) d = weight f xs d + weight f ys d := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => simp [weight, ih, Nat.add_assoc]

private theorem weight_map (f : B → Nat) (d : B → Bool) (xs : List A)
    (g : A → B) (k : Nat) (all : ∀ a, (if d (g a) then f (g a) else 0) = k) :
    weight f (xs.map g) d = xs.length * k := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    simp only [List.map_cons, weight, all, ih, List.length_cons, Nat.succ_mul]
    omega

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
variable (I : Instance X Y Z T)
variable {s t : Wires (Wire Z T)} {n : Nat}

private def value (a : Wires (Wire Z T)) : Nat :=
  weight onNode (graph I).vertices (Lights I a) + weight onWire (graph I).edges a.bit

private theorem start_value : value I initial = 0 := by
  unfold value
  rw [initial_lights, weight_zero _ onNode inputs (by intro v; cases v <;> simp [inputs, onNode]),
    weight_zero _ onWire initial.bit (by intro; simp [initial])]

private theorem step_value (run : One I s t) : value I t ≤ value I s + 1 := by
  let g := graph I
  cases run with
  | @inner e v w lit joined toward =>
    have left : Lights I s (source I e) = true := by
      rw [(orientation I joined toward).1]
      exact lit
    have cost : onNode (dest I e) + onWire e = onNode (source I e) + 1 := by
      cases e <;> rfl
    have a := (Endpoint.change g.vertices onNode (Lights I s) (source I e)
      g.vertices_once (g.vertices_all _)).2
    simp only [left, if_true, Nat.add_zero] at a
    have b := change_le g.vertices onNode (flip (source I e) (Lights I s)) (dest I e)
      g.vertices_once (g.vertices_all _)
    have c := change_le g.edges onWire s.bit e g.edges_once (g.edges_all _)
    unfold value
    rw [edge_lights]
    change weight onNode g.vertices _ + weight onWire g.edges (flip e s.bit) ≤
      weight onNode g.vertices _ + weight onWire g.edges s.bit + 1
    omega
  | emit _ =>
    have a := change_le g.vertices onNode (Lights I s) g.port
      g.vertices_once (g.vertices_all _)
    rw [show onNode g.port = 0 by rfl, Nat.add_zero] at a
    have eq : Lights I (outputFlip s) = flip g.port (Lights I s) :=
      congrArg State.bad (view_output g inputs s)
    unfold value
    rw [eq]
    change weight onNode g.vertices _ + weight onWire g.edges s.bit ≤
      weight onNode g.vertices _ + weight onWire g.edges s.bit + 1
    omega

private theorem run_value (run : Run I n s t) : value I t ≤ value I s + n := by
  induction run with
  | nil => simp
  | cons step _ ih =>
    have h := step_value I step
    omega

private def relayEq (a : Wires (Wire Z T)) : Prop :=
  ∀ z b, Lights I a (.relay z b) = (a.bit (.fan z b) ^^ a.bit (.tail z b))

private theorem relay_step (run : One I s t) (old : relayEq I s) : relayEq I t := by
  intro z b
  unfold relayEq at old
  cases run with
  | @inner e v w lit joined toward =>
    rw [edge_lights]
    cases e with
    | left _ | right _ | via _ =>
      simp [dest, source, edgeFlip, Endpoint.flip, old z b]
    | fan z' b' | tail z' b' =>
      by_cases h : z = z'
      · subst z'
        cases b <;> cases b' <;> simp [dest, source, edgeFlip, Endpoint.flip, old]
      · simp [dest, source, edgeFlip, Endpoint.flip, h, old]
  | emit _ =>
    have eq : Lights I (outputFlip s) = flip (graph I).port (Lights I s) :=
      congrArg State.bad (view_output (graph I) inputs s)
    rw [eq]
    change flip Node.sink (Lights I s) (.relay z b) = _
    simpa [Endpoint.flip, outputFlip] using old z b

private theorem relay_run (run : Run I n s t) (old : relayEq I s) : relayEq I t := by
  induction run with
  | nil => exact old
  | cons a _ ih => exact ih (relay_step I a old)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T] in
private theorem fan_weight (p : pin t) :
    weight onWire (graph I).edges t.bit =
      6 * I.zs.items.length +
      weight onWire (I.zs.items.map (fun z => Wire.tail z false)) t.bit +
      weight onWire (I.zs.items.map (fun z => Wire.tail z true)) t.bit := by
  change weight onWire (wires I) t.bit = _
  simp only [wires, weight_append]
  rw [weight_map onWire t.bit I.ts.items Wire.left 0 (by intro; simp [onWire]),
      weight_map onWire t.bit I.ts.items Wire.right 0 (by intro; simp [onWire]),
      weight_map onWire t.bit I.ts.items Wire.via 0 (by intro; simp [onWire]),
      weight_map onWire t.bit I.zs.items (fun z => Wire.fan z false) 3
        (by intro; simp [p.2, onWire]),
      weight_map onWire t.bit I.zs.items (fun z => Wire.fan z true) 3
        (by intro; simp [p.2, onWire])]
  omega

/-- 仅要求中途曾经符合指定符号，也至少要 6q 步。 -/
theorem prefix_lower (run : Run I n initial t) (p : pin t) :
    6 * I.zs.items.length ≤ n := by
  have v := run_value I run
  rw [start_value, Nat.zero_add] at v
  unfold value at v
  rw [fan_weight I p] at v
  omega

/-- 在这套五层接线上，任何合格的停机运行都至少需 8q 步。 -/
theorem terminal_lower (run : Run I n initial t) (halt : Stop I t) (p : pin t) :
    8 * I.zs.items.length ≤ n := by
  have dark : ∀ v, Lights I t v = false :=
    (Endpoint.halt_iff _ _).mp (stop_iff.mp halt)
  have inv := relay_run I run (by intro z b; rw [initial_lights]; rfl)
  have tail (z : Z) (b : Bool) : t.bit (.tail z b) = true := by
    have eq := inv z b
    rw [dark, p.2] at eq
    cases h : t.bit (.tail z b) <;> simp [h] at eq ⊢
  have v := run_value I run
  rw [start_value, Nat.zero_add] at v
  unfold value at v
  rw [fan_weight I p,
      weight_map onWire t.bit I.zs.items (fun z => Wire.tail z false) 1
        (by intro; simp [tail, onWire]),
      weight_map onWire t.bit I.zs.items (fun z => Wire.tail z true) 1
        (by intro; simp [tail, onWire])] at v
  omega

/-- 有解时，先确定一张合格终局，再对它列出所有可能步数，连更短的运行也排除了。 -/
theorem same_terminal_exact {p : T → Bool} (perfect : Perfect I p) :
    ∃ f, Stop I f ∧ pin f ∧ f.output = false ∧
      ∀ k, Run I k initial f ↔
        8 * I.zs.items.length ≤ k ∧ k ≤ 10 * I.zs.items.length ∧ k % 2 = 0 := by
  obtain ⟨f,run,stop,good,out⟩ := Matching.sufficient I perfect
  obtain ⟨lo,le,interval⟩ := Lengths.terminal_interval run stop
  rw [TimedMatching.initial_cost I] at interval
  have par := ((interval _).mp run).2.2
  refine ⟨f,stop,good,out,fun k => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have lower := terminal_lower I h stop good
    have rest := (interval k).mp h
    omega
  · apply (interval k).mpr
    omega

/-- 不预先指定完整终局时，恰走 k 步且停机合格的充要条件。 -/
theorem hit_iff (k : Nat) :
    (∃ t, Run I k initial t ∧ Stop I t ∧ pin t) ↔
      (∃ p, Perfect I p) ∧
      8 * I.zs.items.length ≤ k ∧ k ≤ 10 * I.zs.items.length ∧ k % 2 = 0 := by
  constructor
  · rintro ⟨t,run,stop,good⟩
    refine ⟨Matching.necessary I run good, terminal_lower I run stop good, ?_⟩
    obtain ⟨lo,_,interval⟩ := Lengths.terminal_interval run stop
    rw [TimedMatching.initial_cost I] at interval
    have par := ((interval k).mp run).2
    have full := Lengths.longest_same_endpoint run
    have dark := (Endpoint.halt_iff _ _).mp (stop_iff.mp stop)
    have zero : Lengths.potential (graph I) (connected I) inputs t = 0 :=
      weight_zero _ _ _ (by intro v h; rw [dark] at h; contradiction)
    rw [TimedMatching.initial_cost I, zero, Nat.sub_zero] at full
    have p := ((interval _).mp full).2.2
    omega
  · rintro ⟨⟨p,h⟩,length⟩
    obtain ⟨f,stop,good,_,interval⟩ := same_terminal_exact I h
    exact ⟨f,(interval k).mpr length,stop,good⟩

#print axioms prefix_lower
#print axioms terminal_lower
#print axioms same_terminal_exact
#print axioms hit_iff
end MatchingBounds
