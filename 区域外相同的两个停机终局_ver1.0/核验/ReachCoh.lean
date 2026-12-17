import Paths
import Coherence

/- 直接复用 ver1.4 的真实线态、动作、完整路径和停机条件。
   下半部单独处理四层网络中选边和端点选择的奇偶关系。
   不把迹范数、计算复杂度和实数概率等纸证伪装成形式证明。 -/
set_option autoImplicit false
namespace ReachCoh
open EdgeLift Paths
variable {V E : Type}

section General
variable [DecidableEq V] [DecidableEq E]
    {g : Graph V E} {hc : Connected g} {b : V → Bool} {s : Wires E}

def HasDifference (g : Graph V E) (hc : Connected g) (b : V → Bool)
    (s d : Wires E) : Prop :=
  ∃ t u, Terminal g hc b s t ∧ Terminal g hc b s u ∧ add t u = d

def TwoFamilies (g : Graph V E) (hc : Connected g) (b : V → Bool)
    (s d : Wires E) : Prop :=
  ∃ p q, Family g hc (view g b s).bad p ∧ Family g hc (view g b s).bad q ∧
    add (total p g.vertices) (total q g.vertices) = d

omit [DecidableEq V] [DecidableEq E] in
private theorem remove_start (s a b : Wires E) : add (add s a) (add s b) = add a b := by
  have x (u v w : Bool) : ((u ^^ v) ^^ (u ^^ w)) = (v ^^ w) := by
    cases u <;> cases v <;> cases w <;> rfl
  simp only [add,x]

/-- 指定差能由两张可达停机表给出，当且仅当每盏初灯各选两条完整下降路径后总异或等于它。 -/
theorem difference_iff (d : Wires E) :
    HasDifference g hc b s d ↔ TwoFamilies g hc b s d := by
  constructor
  · rintro ⟨t,u,ht,hu,e⟩
    obtain ⟨p,fp,ep⟩ := terminal_iff_paths.mp ht
    obtain ⟨q,fq,eq⟩ := terminal_iff_paths.mp hu
    exact ⟨p,q,fp,fq,by rw [ep,eq,remove_start,e]⟩
  · rintro ⟨p,q,fp,fq,e⟩
    obtain ⟨r,halt⟩ := schedule fp
    obtain ⟨r',halt'⟩ := schedule fq
    exact ⟨_,_,⟨⟨_,r⟩,halt⟩,⟨⟨_,r'⟩,halt'⟩,by rw [remove_start,e]⟩

/-- 隐藏位包括出口。明确要求两张表不同，并且均从同一初态可达而且已停机。 -/
def Collision (g : Graph V E) (hc : Connected g) (b : V → Bool) (s : Wires E)
    (visible : E → Bool) : Prop :=
  ∃ t u, Terminal g hc b s t ∧ Terminal g hc b s u ∧ t ≠ u ∧
      Coherence.outside visible t = Coherence.outside visible u

theorem collision_iff (visible : E → Bool) :
    Collision g hc b s visible ↔
      ∃ d : Wires E, d ≠ zero ∧ Coherence.kernel g visible d ∧ TwoFamilies g hc b s d := by
  have sy {t : Wires E} (h : Terminal g hc b s t) : Counting.syndrome g t = b :=
    (Counting.balanced_iff g b t).mp ((Endpoint.halt_iff _ _).mp (stop_iff.mp h.2))
  constructor
  · rintro ⟨t,u,ht,hu,ne,eq⟩
    refine ⟨add t u,mt (Coherence.cancel_left t u).mp ne,?_,
      (difference_iff _).mp ⟨t,u,ht,hu,rfl⟩⟩
    exact (Coherence.same_block g visible t u).mpr ⟨(sy ht).trans (sy hu).symm,eq⟩
  · rintro ⟨d,ne,k,h⟩
    obtain ⟨t,u,ht,hu,rfl⟩ := (difference_iff d).mpr h
    exact ⟨t,u,ht,hu,mt (Coherence.cancel_left t u).mpr ne,
      ((Coherence.same_block g visible t u).mp k).2⟩
end General

section LayerFour
/- 辅助图的每个颜色 i 有两条独立编号的边 (i,false),(i,true)。
   p 选边，x 选端点，Inactive 情形强制 x=false，不准用闲置位制造伪差异。 -/
variable {I B : Type}
abbrev Edge (I : Type) := I × Bool
def active (p : I → Bool) (e : Edge I) := e.2 == p e.1
def valid (p : I → Bool) (x : Edge I → Bool) := ∀ e, x e = true → active p e = true
def thin (d : Edge I → Bool) := ∀ i, ¬(d (i,false) = true ∧ d (i,true) = true)
def plus (x y : Edge I → Bool) (e : Edge I) := x e ^^ y e
def obs (p : I → Bool) (x : Edge I → Bool) (e : Edge I) :=
  (active p e && !(x e),active p e && x e)

theorem recover_choice {p q : I → Bool} {x y : Edge I → Bool}
    (vx : valid p x) (vy : valid q y) (same : obs p x = obs q y) : p = q ∧ x = y := by
  have eq (e : Edge I) : active p e = active q e ∧ x e = y e := by
    have t := congrFun same e
    have a := vx e
    have b := vy e
    unfold obs at t
    cases h : active p e <;> cases k : active q e <;>
      cases l : x e <;> cases m : y e <;> simp_all
  refine ⟨?_,funext fun e => (eq e).2⟩
  funext i
  have a := (eq (i,true)).1
  simpa [active] using a

theorem extend_iff (d : Edge I → Bool) : thin d ↔ ∃ p, valid p d := by
  constructor
  · intro h
    refine ⟨fun i => d (i,true),?_⟩
    rintro ⟨i,b⟩ v
    cases b
    · have w : d (i,true) ≠ true := fun e => h i ⟨v,e⟩
      simp [active,w]
    · simp [active,v]
  · rintro ⟨p,h⟩ i ⟨a,b⟩
    have := h _ a
    have := h _ b
    cases z : p i <;> simp_all [active]

theorem add_valid {p : I → Bool} {x y : Edge I → Bool}
    (vx : valid p x) (vy : valid p y) : valid p (plus x y) := by
  intro e h
  unfold plus at h
  cases hx : x e <;> cases hy : y e <;> simp [hx,hy] at h
  · exact vy _ hy
  · exact vx _ hx

theorem different (x y : Edge I → Bool) : x ≠ y ↔ plus x y ≠ (fun _ => false) := by
  have bit (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  simp only [Ne,funext_iff,plus,bit]

variable [DecidableEq B]
/-- 端点表的参数，false 与 true 分别是每条辅助边的两端。 -/
abbrev Ends (I B : Type) := Edge I → Bool → B
def arrivals (es : List (Edge I)) (ends : Ends I B) (p : I → Bool)
    (x : Edge I → Bool) (v : B) :=
  Endpoint.parity es (fun e => active p e && decide (ends e (x e) = v))

def boundary (es : List (Edge I)) (ends : Ends I B) (d : Edge I → Bool) (v : B) :=
  Endpoint.parity es (fun e => d e &&
    (decide (ends e false = v) ^^ decide (ends e true = v)))

private theorem exchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem arrival_diff (es : List (Edge I)) (ends : Ends I B) {p : I → Bool}
    {x y : Edge I → Bool} (vx : valid p x) (vy : valid p y) (v : B) :
    (arrivals es ends p x v ^^ arrivals es ends p y v) = boundary es ends (plus x y) v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have a := vx e
    have b := vy e
    have one :
        ((active p e && decide (ends e (x e) = v)) ^^ (active p e && decide (ends e (y e) = v))) =
        (plus x y e && (decide (ends e false = v) ^^ decide (ends e true = v))) := by
      unfold plus
      cases h : active p e <;> cases u : x e <;> cases w : y e <;>
        simp [h,u,w,Bool.xor_comm] at a b ⊢ <;> contradiction
    unfold arrivals boundary at ih ⊢
    simp only [Endpoint.parity,exchange
      (active p e && decide (ends e (x e) = v)) _ (active p e && decide (ends e (y e) = v)),one,ih]

theorem arrival_iff (es : List (Edge I)) (ends : Ends I B) {p : I → Bool}
    {x y : Edge I → Bool} (vx : valid p x) (vy : valid p y) :
    arrivals es ends p x = arrivals es ends p y ↔
      boundary es ends (plus x y) = (fun _ => false) := by
  have bit (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  simp only [funext_iff,← arrival_diff es ends vx vy,bit]

/-- 当 es 将辅助边各列一次时，这就是两条不同端点记录的隐藏位相同，
    等价于存在非空、每色至多一条边且所有点均偶度的边集。 -/
theorem witness_iff (es : List (Edge I)) (ends : Ends I B) :
    (∃ p x y, valid p x ∧ valid p y ∧ x ≠ y ∧ arrivals es ends p x = arrivals es ends p y) ↔
    ∃ d, thin d ∧ d ≠ (fun _ => false) ∧ boundary es ends d = (fun _ => false) := by
  constructor
  · rintro ⟨p,x,y,vx,vy,diff,same⟩
    exact ⟨plus x y,(extend_iff _).mpr ⟨p,add_valid vx vy⟩,
      (different x y).mp diff,(arrival_iff es ends vx vy).mp same⟩
  · rintro ⟨d,ok,ne,z⟩
    obtain ⟨p,v⟩ := (extend_iff d).mp ok
    have empty : valid p (fun _ => false) := by intro e; simp
    refine ⟨p,d,fun _ => false,v,empty,ne,(arrival_iff es ends v empty).mpr ?_⟩
    have eq : plus d (fun _ => false) = d := by funext e; simp [plus]
    rw [eq,z]


/-- 实际辅助图的数据。边的两端不同，每条编号边在计数时恰好出现一次。 -/
structure PairedGraph (I B : Type) where
  es : List (Edge I)
  once : es.Nodup
  covers : ∀ e, e ∈ es
  ends : Ends I B
  distinct : ∀ e, ends e false ≠ ends e true

def hidden (G : PairedGraph I B) (p : I → Bool) (x : Edge I → Bool) :=
  (p,arrivals G.es G.ends p x)

theorem paired_records (G : PairedGraph I B) :
    (∃ p q x y, valid p x ∧ valid q y ∧ obs p x ≠ obs q y ∧ hidden G p x = hidden G q y) ↔
    ∃ d, thin d ∧ d ≠ (fun _ => false) ∧ boundary G.es G.ends d = (fun _ => false) := by
  rw [← witness_iff]
  constructor
  · rintro ⟨p,q,x,y,v,w,ne,eq⟩
    obtain ⟨rfl,same⟩ := Prod.mk.inj eq
    exact ⟨p,x,y,v,w,fun h => ne (congrArg (obs p) h),same⟩
  · rintro ⟨p,x,y,v,w,ne,same⟩
    exact ⟨p,p,x,y,v,w,fun h => ne (recover_choice v w h).2,Prod.ext rfl same⟩

/-- 对相同的一组辅助边连续翻转两次，恢复原串。 -/
theorem toggle_twice (x d : Edge I → Bool) : plus (plus x d) d = x := by
  funext e
  simp [plus]

/-- 端点按偶度边集同时反转，恰好是保留全部隐藏位的操作。
    不需要先知道某个具体可行隐藏记录。 -/
theorem toggle_preserves (G : PairedGraph I B) {p : I → Bool} {x d : Edge I → Bool}
    (vx : valid p x) (vd : valid p d) :
    hidden G p x = hidden G p (plus x d) ↔
      boundary G.es G.ends d = (fun _ => false) := by
  have e : plus x (plus x d) = d := by funext j; simp [plus]
  simp only [hidden, Prod.mk.injEq, true_and,
    arrival_iff G.es G.ends vx (add_valid vx vd),e]

/-- 反例：若把未激活端点的选择也算成不同状态，就可以在同一条记录上造出伪差。 -/
theorem invalid_padding :
    ∃ (p : Unit → Bool) (x y : Edge Unit → Bool),
      valid p x ∧ ¬valid p y ∧ x ≠ y ∧ obs p x = obs p y := by
  refine ⟨fun _ => false,fun _ => false,fun e => e.2,?_,?_,?_,?_⟩
  · intro e; simp
  · intro h; have := h ((),true) rfl; contradiction
  · intro h; have := congrFun h ((),true); contradiction
  · funext e; rcases e with ⟨i,b⟩; cases b <;> rfl

end LayerFour
end ReachCoh

