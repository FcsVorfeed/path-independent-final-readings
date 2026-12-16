import EdgeLift

/- Reachability as integer counts. An unordered list encodes a multiset of
   requested arc traversals, repetitions allowed. The crucial direction is
   scheduling: a nonnegative local integer balance really does have a legal
   temporal order. This proof does not call a flow algorithm. -/
set_option autoImplicit false
open EdgeLift Endpoint
namespace Plan
variable {V E : Type}

inductive Arc (V E : Type) where
  | inner (v w : V) (e : E)
  | out (v : V)
deriving DecidableEq

def source : Arc V E → V
  | .inner v _ _ => v
  | .out v => v

def target : Arc V E → Option V
  | .inner _ w _ => some w
  | .out _ => none

def Valid (g : Graph V E) (hc : Connected g) : Arc V E → Prop
  | .inner v w e => Joins g e v w ∧ distance g hc w < distance g hc v
  | .out v => v = g.port

def Allowed (g : Graph V E) (hc : Connected g) (xs : List (Arc V E)) :=
  ∀ a ∈ xs, Valid g hc a

variable [DecidableEq V] [DecidableEq E]

def incoming (xs : List (Arc V E)) (v : V) :=
  xs.countP (fun a => decide (target a = some v))

def outgoing (xs : List (Arc V E)) (v : V) :=
  xs.countP (fun a => decide (source a = v))

def pay (z finalBit : Bool) (i o : Nat) := ∃ c : Nat, z.toNat+i = finalBit.toNat+o+2*c

def Balance (d goal : V → Bool) (xs : List (Arc V E)) :=
  ∀ v, pay (d v) (goal v) (incoming xs v) (outgoing xs v)

def applyArc (s : Wires E) : Arc V E → Wires E
  | .inner _ _ e => edgeFlip e s
  | .out _ => outputFlip s

def Effect (s : Wires E) (xs : List (Arc V E)) := xs.foldl applyArc s

omit [DecidableEq V] in
theorem commute (s : Wires E) (a b : Arc V E) :
    applyArc (applyArc s a) b = applyArc (applyArc s b) a := by
  cases a <;> cases b <;> try rfl
  case inner.inner v w e r t b =>
    simp only [applyArc, edgeFlip]
    congr 1
    funext i
    simp only [Endpoint.flip]
    split <;> split <;> rfl

omit [DecidableEq V] in
theorem perm_effect (s : Wires E) {xs ys : List (Arc V E)} (p : xs.Perm ys) :
    Effect s xs = Effect s ys := p.foldl_eq' (fun _ _ _ _ z => commute z _ _) s

omit [DecidableEq E] in
theorem perm_balance {d goal : V → Bool} {xs ys : List (Arc V E)} (p : xs.Perm ys)
    (ok : Balance d goal xs) : Balance d goal ys := by
  intro v
  have i : incoming xs v = incoming ys v := p.countP_eq _
  have o : outgoing xs v = outgoing ys v := p.countP_eq _
  rw [← i, ← o]
  exact ok v

private theorem feed {d f : Bool} {i o : Nat} (h : pay d f (i+1) o)
    (first : d = true → o = 0) : pay (!d) f i o := by
  obtain ⟨c,eq⟩ := h
  cases d with
  | false => exact ⟨c,by simp at eq ⊢; omega⟩
  | true =>
    have empty := first rfl
    refine ⟨c-1,?_⟩
    cases f <;> simp at eq ⊢ <;> omega

private theorem unfeed {d f : Bool} {i o : Nat} (h : pay (!d) f i o) :
    pay d f (i+1) o := by
  obtain ⟨c,eq⟩ := h
  cases d with
  | false => exact ⟨c,by simp at eq ⊢; omega⟩
  | true => exact ⟨c+1,by simp at eq ⊢; omega⟩

private theorem spend {f : Bool} {i o : Nat} :
    pay true f i (o+1) ↔ pay false f i o := by
  constructor <;> rintro ⟨c,eq⟩ <;> exact ⟨c,by simp at eq ⊢; omega⟩

omit [DecidableEq E] in
private theorem incoming_cons (a : Arc V E) (xs : List (Arc V E)) (v : V) :
    incoming (a::xs) v = incoming xs v + if target a = some v then 1 else 0 := by
  simp [incoming,List.countP_cons]

omit [DecidableEq E] in
private theorem outgoing_cons (a : Arc V E) (xs : List (Arc V E)) (v : V) :
    outgoing (a::xs) v = outgoing xs v + if source a = v then 1 else 0 := by
  simp [outgoing,List.countP_cons]

omit [DecidableEq E] in
private theorem at_least {xs : List (Arc V E)} {a : Arc V E} (mem : a ∈ xs) :
    0 < outgoing xs (source a) :=
  List.countP_pos_iff.mpr ⟨a,mem,by simp⟩

variable {g : Graph V E} {hc : Connected g} {input : V → Bool}
  {s t : Wires E} {xs : List (Arc V E)} {a : Arc V E} {goal : V → Bool}

private theorem acts (va : Valid g hc a) (lit : (view g input s).bad (source a) = true) :
    Repair g hc input s (applyArc s a) := by
  cases a with
  | inner v w e => exact Repair.inner lit va.1 va.2
  | out v =>
    have : v = g.port := va
    subst v
    exact Repair.emit lit

private theorem before (va : Valid g hc a) (lit : (view g input s).bad (source a) = true)
    (ok : Balance (view g input (applyArc s a)).bad goal xs) :
    Balance (view g input s).bad goal (a::xs) := by
  intro x
  have b := ok x
  rw [incoming_cons,outgoing_cons]
  cases a with
  | out v =>
    have hp : v = g.port := va
    subst v
    simp only [applyArc,view_output,source,target] at b lit ⊢
    by_cases eq : x = g.port
    · subst x; simp [Endpoint.flip,lit] at b ⊢
      exact spend.mpr b
    · simpa [Endpoint.flip,eq,Ne.symm eq] using b
  | inner v w e =>
    have lt : distance g hc w < distance g hc v := va.2
    have vw : v ≠ w := by intro h; rw [h] at lt; omega
    simp only [applyArc,view_edge g input s (show Joins g e v w from va.1),source,target] at b lit ⊢
    by_cases eq : x = v
    · subst x; simp [Endpoint.flip,lit,vw,Ne.symm vw] at b ⊢
      exact spend.mpr b
    by_cases same : x = w
    · subst x; simp [Endpoint.flip,vw,Ne.symm vw] at b ⊢
      exact unfeed b
    simpa [Endpoint.flip,eq,same,Ne.symm eq,Ne.symm same] using b

private theorem after (va : Valid g hc a) (lit : (view g input s).bad (source a) = true)
    (first : ∀ w, target a = some w → (view g input s).bad w = true → outgoing xs w = 0)
    (ok : Balance (view g input s).bad goal (a::xs)) :
    Balance (view g input (applyArc s a)).bad goal xs := by
  intro x
  have b := ok x
  rw [incoming_cons,outgoing_cons] at b
  cases a with
  | out v =>
    have hp : v = g.port := va
    subst v
    simp only [applyArc,view_output,source,target] at b lit ⊢
    by_cases eq : x = g.port
    · subst x; simp [Endpoint.flip,lit] at b ⊢
      exact spend.mp b
    · simpa [Endpoint.flip,eq,Ne.symm eq] using b
  | inner v w e =>
    have lt : distance g hc w < distance g hc v := va.2
    have vw : v ≠ w := by intro h; rw [h] at lt; omega
    simp only [applyArc,view_edge g input s (show Joins g e v w from va.1),source,target] at b lit ⊢
    by_cases eq : x = v
    · subst x; simp [Endpoint.flip,lit,vw,Ne.symm vw] at b ⊢
      exact spend.mp b
    by_cases same : x = w
    · subst x; simp [Endpoint.flip,vw,Ne.symm vw] at b ⊢
      exact feed b (first w rfl)
    simpa [Endpoint.flip,eq,same,Ne.symm eq,Ne.symm same] using b

private theorem best {A : Type} (score : A → Nat) (small : Bool) (P : A → Prop)
    (ys : List A) (ex : ∃ b ∈ ys, P b) :
    ∃ a ∈ ys, P a ∧ ∀ b ∈ ys, P b →
      if small then score a ≤ score b else score b ≤ score a := by
  induction ys with
  | nil => simp at ex
  | cons y ys ih =>
    by_cases tail : ∃ b ∈ ys, P b
    · obtain ⟨z,mem,good,low⟩ := ih tail
      by_cases win : P y ∧ (if small then score y ≤ score z else score z ≤ score y)
      · refine ⟨y,by simp,win.1,?_⟩
        intro b inL ok
        rcases List.mem_cons.mp inL with eq|rest
        · subst b; simp
        have := low b rest ok
        have hy := win.2
        cases small <;> simp only [Bool.false_eq_true, if_false, if_true] at this hy ⊢ <;> omega
      · refine ⟨z,List.mem_cons_of_mem _ mem,good,?_⟩
        intro b inL ok
        rcases List.mem_cons.mp inL with eq|rest
        · subst b
          have nh : ¬ (if small then score y ≤ score z else score z ≤ score y) :=
            fun h => win ⟨ok,h⟩
          cases small <;> simp only [Bool.false_eq_true, if_false, if_true] at nh ⊢ <;> omega
        exact low b rest ok
    · obtain ⟨b,mem,good⟩ := ex
      have eq : b = y := (List.mem_cons.mp mem).resolve_right (fun m => tail ⟨b,m,good⟩)
      subst b
      refine ⟨y,mem,good,?_⟩
      intro c ic pc
      have same := (List.mem_cons.mp ic).resolve_right (fun m => tail ⟨c,m,pc⟩)
      subst c; simp

-- Of the requested arcs still to be used, a highest source has no incoming
-- request. The balance equation therefore forces that source to be lit.
omit [DecidableEq E] in
private theorem exists_lit (vld : Allowed g hc xs) (nonempty : xs ≠ [])
    (ok : Balance (view g input s).bad goal xs) :
    ∃ a ∈ xs, (view g input s).bad (source a) = true := by
  have ex : ∃ a ∈ xs, True := by
    cases xs with
    | nil => contradiction
    | cons a more => exact ⟨a,by simp,trivial⟩
  obtain ⟨a,mem,_,max⟩ := best (fun t : Arc V E => distance g hc (source t)) false
    (fun _ => True) xs ex
  have low : incoming xs (source a) = 0 := by
    apply List.countP_eq_zero.mpr
    intro b inside hit
    have valid := vld b inside
    have le : distance g hc (source b) ≤ distance g hc (source a) := max b inside trivial
    cases b with
    | out v => simp [target] at hit
    | inner v w e =>
      have eq : w = source a := by simpa [target] using hit
      have lt : distance g hc w < distance g hc v := valid.2
      change distance g hc v ≤ distance g hc (source a) at le
      rw [eq] at lt
      omega
  have pos := at_least mem
  obtain ⟨_,eq⟩ := ok (source a)
  refine ⟨a,mem,?_⟩
  cases h : (view g input s).bad (source a) with
  | true => rfl
  | false => rw [h,Bool.toNat_false] at eq; omega

-- Choose a lit source of MINIMUM height among the pending arcs. If the
-- destination is also lit, it has no unexecuted outgoing arc: it may annihilate.
private theorem select (vld : Allowed g hc xs) (nonempty : xs ≠ [])
    (ok : Balance (view g input s).bad goal xs) :
    ∃ a ∈ xs, (view g input s).bad (source a) = true ∧
      ∀ w, target a = some w → (view g input s).bad w = true → outgoing (xs.erase a) w = 0 := by
  obtain ⟨a,mem,lit,min⟩ := best (fun t : Arc V E => distance g hc (source t)) true
    (fun t => (view g input s).bad (source t) = true) xs (exists_lit vld nonempty ok)
  refine ⟨a,mem,lit,?_⟩
  intro w hit on
  apply List.countP_eq_zero.mpr
  intro b rest bSource
  have start : source b = w := of_decide_eq_true bSource
  have le : distance g hc (source a) ≤ distance g hc (source b) :=
    min b (List.mem_of_mem_erase rest) (by rw [start]; exact on)
  rw [start] at le
  have valid := vld a mem
  cases a with
  | out v => contradiction
  | inner v u e =>
    have lt : distance g hc u < distance g hc v := valid.2
    have eq : u = w := Option.some.inj hit
    change distance g hc v ≤ distance g hc w at le
    rw [eq] at lt
    omega

inductive InOrder (g : Graph V E) (hc : Connected g) (input : V → Bool) :
    Wires E → List (Arc V E) → Prop where
  | done (s : Wires E) : InOrder g hc input s []
  | next {s a tail} (va : Valid g hc a) (lit : (view g input s).bad (source a) = true)
      (rest : InOrder g hc input (applyArc s a) tail) : InOrder g hc input s (a::tail)

theorem executes (run : InOrder g hc input s xs) :
    Repairs g hc input xs.length s (Effect s xs) := by
  induction run with
  | done => exact Repairs.nil _
  | next va lit _ ih => exact Repairs.cons (acts va lit) ih

/-- A permutation, including every occurrence of each requested edge. -/
theorem arrange {xs : List (Arc V E)} {s : Wires E}
    (vld : Allowed g hc xs) (ok : Balance (view g input s).bad goal xs) :
    ∃ ys, xs.Perm ys ∧ InOrder g hc input s ys := by
  by_cases done : xs = []
  · subst xs; exact ⟨[],List.Perm.refl _,InOrder.done _⟩
  obtain ⟨a,mem,lit,first⟩ := select vld done ok
  have va := vld a mem
  have perm := List.perm_cons_erase mem
  have tail : Allowed g hc (xs.erase a) := fun b m => vld b (List.mem_of_mem_erase m)
  have less : (xs.erase a).length < xs.length := by
    have := perm.length_eq
    rw [List.length_cons] at this
    omega
  have next := after va lit first (perm_balance perm ok)
  obtain ⟨ys,py,run⟩ := arrange tail next
  exact ⟨a::ys,perm.trans (List.Perm.cons a py),InOrder.next va lit run⟩
termination_by xs.length

/-- No ordering requirement in the hypotheses. Effect computes just the final
    wire signs; the selected execution may use an entirely different order. -/
theorem schedule (vld : Allowed g hc xs) (ok : Balance (view g input s).bad goal xs) :
    Repairs g hc input xs.length s (Effect s xs) := by
  obtain ⟨ys,p,r⟩ := arrange vld ok
  rw [perm_effect s p,p.length_eq]
  exact executes r

theorem needs {n : Nat} (r : Repairs g hc input n s t) :
    ∃ xs, xs.length = n ∧ Allowed g hc xs ∧
      Balance (view g input s).bad (view g input t).bad xs ∧ Effect s xs = t := by
  induction r with
  | nil s =>
    refine ⟨[],rfl,by simp [Allowed],?_,rfl⟩
    intro v
    exact ⟨0,by simp [incoming,outgoing]⟩
  | @cons s u t n step _ ih =>
    obtain ⟨xs,len,vld,ok,out⟩ := ih
    have arc : ∃ a, Valid g hc a ∧ (view g input s).bad (source a) = true ∧
        applyArc s a = u := by
      cases step with
      | @inner e v w lit joins lt => exact ⟨.inner v w e,⟨joins,lt⟩,lit,rfl⟩
      | emit lit => exact ⟨.out g.port,rfl,lit,rfl⟩
    obtain ⟨a,va,lit,ha⟩ := arc
    subst u
    refine ⟨a::xs, by simp [len], ?_, before va lit ok,out⟩
    intro b mb
    rcases List.mem_cons.mp mb with eq|m
    · exact eq.symm ▸ va
    exact vld b m

/-- Exact reachability including NONTERMINAL targets and multiplicities. -/
theorem reachable_iff (g : Graph V E) (hc : Connected g) (input : V → Bool)
    (n : Nat) (s t : Wires E) :
    Repairs g hc input n s t ↔
      ∃ xs, xs.length = n ∧ Allowed g hc xs ∧
        Balance (view g input s).bad (view g input t).bad xs ∧ Effect s xs = t := by
  constructor
  · exact needs
  · rintro ⟨xs,len,vld,ok,out⟩
    rw [← len,← out]
    exact schedule vld ok

#print axioms perm_effect
#print axioms arrange
#print axioms schedule
#print axioms reachable_iff
end Plan
