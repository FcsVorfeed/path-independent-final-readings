import TimedMatching

/- policies.py 在有限样本中检查了最远优先会错过所有合格解。
   以下在五层匹配构造上证明一般情形，假定 Z 非空。任何平局处理方式都成立。
   一次选中了最远的亮灯，它在任意后续合法运行中都再也不会亮起。
   因此队伍点不可能把自己的同一条出线翻两次。 -/
set_option autoImplicit false
namespace Farthest
open Matching EdgeLift Lengths

section Generic
variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable {g : Graph V E} {hc : Connected g} {input : V → Bool}
  {s t : Wires E} {e : E} {v w : V} {n : Nat}

private def sealedAt (g : Graph V E) (hc : Connected g) (input : V → Bool)
    (s : Wires E) (v : V) : Prop :=
  (view g input s).bad v = false ∧
  ∀ a, (view g input s).bad a = true → distance g hc a ≤ distance g hc v

private theorem still_below (limit : ∀ a, (view g input s).bad a = true →
      distance g hc a ≤ distance g hc v) (step : Repair g hc input s t) :
    ∀ a, (view g input t).bad a = true → distance g hc a ≤ distance g hc v := by
  intro a new
  cases step with
  | @inner f x y lit link lt =>
    rw [view_edge g input s link] at new
    by_cases ax : a = x
    · exact ax.symm ▸ limit x lit
    by_cases ay : a = y
    · subst a; exact Nat.le_trans (Nat.le_of_lt lt) (limit x lit)
    exact limit a (by simpa [Endpoint.flip, ax, ay] using new)
  | emit lit =>
    rw [view_output] at new
    by_cases eq : a = g.port
    · exact eq.symm ▸ limit g.port lit
    exact limit a (by simpa [Endpoint.flip, eq] using new)

private theorem sealed_step (sealed : sealedAt g hc input s v)
    (link : Joins g e v w)
    (step : Repair g hc input s t) :
    sealedAt g hc input t v ∧ t.bit e = s.bit e := by
  have bound := still_below sealed.2 step
  cases step with
  | @inner f x y lit join smaller =>
    have vx : v ≠ x := by intro eq; rw [← eq, sealed.1] at lit; contradiction
    have vy : v ≠ y := by
      have := sealed.2 x lit
      intro eq; rw [← eq] at smaller; omega
    have ef : e ≠ f := by
      intro eq
      subst f
      rcases link with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
        rcases join with ⟨j1,j2⟩ | ⟨j1,j2⟩ <;> grind
    exact ⟨⟨by rw [view_edge g input s join]; simp [Endpoint.flip, vx, vy, sealed.1],
              bound⟩, by simp [edgeFlip, Endpoint.flip, ef]⟩
  | emit lit =>
    have vp : v ≠ g.port := by intro eq; rw [← eq, sealed.1] at lit; contradiction
    exact ⟨⟨by rw [view_output]; simp [Endpoint.flip, vp, sealed.1],bound⟩, rfl⟩

private theorem sealed_run (sealed : sealedAt g hc input s v)
    (link : Joins g e v w)
    (run : Repairs g hc input n s t) : t.bit e = s.bit e := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    obtain ⟨next, unchanged⟩ := sealed_step sealed link step
    exact (ih next).trans unchanged

/-- 只需这一步选中了最远亮灯。后续即使放开调度，也无法再次翻转该内线。 -/
theorem fixed_after_top (top : Top g hc input s v) (link : Joins g e v w)
    (lt : distance g hc w < distance g hc v)
    (run : Repairs g hc input n (edgeFlip e s) t) : t.bit e = !(s.bit e) := by
  have vw : v ≠ w := by intro eq; rw [eq] at lt; omega
  have sealed : sealedAt g hc input (edgeFlip e s) v := by
    refine ⟨?_, still_below top.2 (Repair.inner top.1 link lt)⟩
    rw [view_edge g input s link]
    simp [Endpoint.flip, vw, top.1]
  rw [sealed_run sealed link run]
  simp [edgeFlip, Endpoint.flip]
end Generic

section FiveLevels
variable {X Y Z T : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
variable (I : Instance X Y Z T)
variable {s t : Wires (Wire Z T)} {n : Nat}

private def untouched (s : Wires (Wire Z T)) : Prop :=
  (∀ a, s.bit (.via a) = false) ∧ (∀ z, Lights I s (.collect z) = false) ∧
  ∀ z b, s.bit (.fan z b) = false

private theorem incompatible (z₀ : Z)
    (run : HighRun (graph I) (connected I) inputs n s t)
    (before : untouched I s) (after : pin t) : False := by
  induction run with
  | nil =>
    have := before.2.2 z₀ false
    rw [after.2] at this
    contradiction
  | @cons s u t n step rest ih =>
    cases step with
    | emit _ =>
      refine ih ⟨before.1,?_,before.2.2⟩ after
      intro z
      unfold Lights
      rw [view_output]
      change Endpoint.flip Node.sink (Lights I s) (.collect z) = false
      simp [Endpoint.flip, before.2.1]
    | @inner e v w top link down =>
      have chosen := (orientation I link down).1
      cases e with
      | via a =>
        have stop := fixed_after_top top link down (high_run_legal rest)
        rw [after.1, before.1] at stop
        contradiction
      | fan z b =>
        have lit : Lights I s (source I (.fan z b)) = true := by rw [chosen]; exact top.1
        rw [source,before.2.1] at lit
        contradiction
      | left _ | right _ | tail _ _ =>
        refine ih ⟨?_,?_,?_⟩ after
        · intro a; simp [edgeFlip, Endpoint.flip, before.1]
        · intro z; rw [edge_lights]; simp [Endpoint.flip, dest, source, before.2.1]
        · intro z b; simp [edgeFlip, Endpoint.flip, before.2.2]

/-- Z 非空时，最远优先的运行连中途都不可能同时满足这组钉线。 -/
theorem no_high_hit (z₀ : Z) (run : HighRun (graph I) (connected I) inputs n initial t) :
    ¬ pin t :=
  incompatible I z₀ run ⟨fun _ => rfl, by intro z; rw [initial_lights]; rfl, fun _ _ => rfl⟩

/-- 对有解实例，最近优先可以成功，最远优先则没有任何成功运行。 -/
theorem priority_gap (z₀ : Z) {p : T → Bool} (perfect : Perfect I p)
    (pick : Wires (Wire Z T) → Node X Y Z T)
    (pr : Timed.Priority (graph I) (connected I) inputs pick) :
    (∃ t, Timed.Guided (graph I) (connected I) inputs pick (10 * I.zs.items.length) initial t ∧
      Stop I t ∧ pin t) ∧
    ¬ ∃ n t, HighRun (graph I) (connected I) inputs n initial t ∧ pin t := by
  refine ⟨(TimedMatching.perfect_iff_priority_ten I pick pr).mp ⟨p, perfect⟩, ?_⟩
  rintro ⟨_,_,r,h⟩
  exact no_high_hit I z₀ r h

end FiveLevels
#print axioms fixed_after_top
#print axioms no_high_hit
#print axioms priority_gap
end Farthest
