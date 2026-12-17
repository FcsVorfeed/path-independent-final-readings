import Budget
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Observable

/-- E 收齐所有允许使用的下降线，含唯一出口。不翻的线并入固定入口。
    外点 bottom 的高度为 0，外点的指示位不计作灯。
    priority 给出一个严格编号，并且低层一定比高层优先。 -/
structure Net (E V : Type) where
  src : E → V
  dst : E → V
  height : V → ℕ
  key : V → ℕ
  base : V → ℕ
  bottom : V
  bottom_iff : ∀ v, height v = 0 ↔ v = bottom
  down : ∀ e, height (src e) = height (dst e) + 1
  exit_one : ∃! e, dst e = bottom
  exits : ∀ v, 0 < height v → ∃ e, src e = v
  before : ∀ {v w}, height v < height w → key v < key w
  unique_key : Function.Injective key

namespace Net
variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E] [Fintype V]
variable (g : Net E V)

def distinct : Prop := ∀ e f, g.src e = g.src f → g.dst e = g.dst f → e = f

def hit (e : E) (w : V) : Prop := g.src e = w ∨ g.dst e = w

def mark (s : E → Bool) (w : V) (e : E) : ℕ :=
  if g.hit e w ∧ s e = true then 1 else 0

def charge (s : E → Bool) (w : V) := g.base w + ∑ e, g.mark s w e

def lit (s : E → Bool) (w : V) : Prop :=
  0 < g.height w ∧ g.charge s w % 2 = 1

def first (s : E → Bool) (v : V) : Prop :=
  g.lit s v ∧ ∀ w, g.lit s w → g.key v ≤ g.key w

/-- 固定最小编号的亮灯，允许从它出发的每一根线。 -/
def move (s t : E → Bool) : Prop :=
  ∃ e, g.first s (g.src e) ∧ t = toggle e s

def weight (s : E → Bool) (w : V) := if g.lit s w then g.height w else 0
def potential (s : E → Bool) : ℕ := ∑ w, g.weight s w

omit [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem first_unique {s : E → Bool} {v w : V} (a : g.first s v) (b : g.first s w) :
    v = w :=
  g.unique_key (Nat.le_antisymm (a.2 w b.1) (b.2 v a.1))

omit [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem below_off {s : E → Bool} {v w : V} (a : g.first s v)
    (lt : g.height w < g.height v) : ¬g.lit s w :=
  fun on_ => Nat.not_lt_of_ge (a.2 w on_) (g.before lt)

omit [Fintype V] [DecidableEq V] in
theorem change_charge (s : E → Bool) (w : V) (e : E) :
    g.charge (toggle e s) w + g.mark s w e =
    g.charge s w + g.mark (toggle e s) w e := by
  have h : ∑ i ∈ Finset.univ.erase e, g.mark (toggle e s) w i =
      ∑ i ∈ Finset.univ.erase e, g.mark s w i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [mark, toggle, (Finset.mem_erase.mp hi).1]
  unfold charge
  rw [← Finset.add_sum_erase _ (g.mark (toggle e s) w) (Finset.mem_univ e),
      ← Finset.add_sum_erase _ (g.mark s w) (Finset.mem_univ e),h]
  omega

omit [Fintype V] [DecidableEq V] in
theorem hit_switch {s : E → Bool} {w : V} {e : E} (inc : g.hit e w)
    (pos : 0 < g.height w) : g.lit (toggle e s) w ↔ ¬g.lit s w := by
  have h := g.change_charge s w e
  unfold lit
  cases q : s e <;> simp [mark,inc,toggle,q] at h <;> omega

omit [Fintype V] [DecidableEq V] in
theorem miss_same {s : E → Bool} {w : V} {e : E} (miss : ¬g.hit e w) :
    g.lit (toggle e s) w ↔ g.lit s w := by
  have h := g.change_charge s w e
  simp [mark,miss] at h
  rw [lit,lit,h]

theorem falls {s t : E → Bool} (step : g.move s t) :
    g.potential s = g.potential t + 1 := by
  obtain ⟨e,a,rfl⟩ := step
  have drop := g.down e
  have lt : g.height (g.dst e) < g.height (g.src e) := by omega
  have ds : g.dst e ≠ g.src e := fun eq => (ne_of_lt lt) (congrArg _ eq)
  have low := g.below_off a lt
  have upper : ¬g.lit (toggle e s) (g.src e) :=
    fun h => (g.hit_switch (Or.inl rfl) a.1.1).mp h a.1
  have lower : g.weight (toggle e s) (g.dst e) = g.height (g.dst e) := by
    by_cases pos : 0 < g.height (g.dst e)
    · have on_ := (g.hit_switch (s := s) (e := e) (Or.inr rfl) pos).mpr low
      simp [weight,on_]
    · have h : g.height (g.dst e) = 0 := by omega
      simp [weight,h]
  let rest := (Finset.univ.erase (g.src e)).erase (g.dst e)
  have rest_eq : ∑ w ∈ rest, g.weight s w = ∑ w ∈ rest, g.weight (toggle e s) w := by
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨wd,hv⟩ := Finset.mem_erase.mp hw
    have ws := (Finset.mem_erase.mp hv).1
    have no : ¬g.hit e w := fun h => h.elim (Ne.symm ws) (Ne.symm wd)
    simp [weight,g.miss_same no]
  have split_at (z : E → Bool) : g.potential z =
      g.weight z (g.src e) + (g.weight z (g.dst e) + ∑ w ∈ rest, g.weight z w) := by
    unfold potential
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (g.src e)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ds,Finset.mem_univ _⟩)]
  rw [split_at, split_at, rest_eq, lower]
  simp only [weight, if_pos a.1, if_neg low, if_neg upper]
  omega

omit [DecidableEq V] in
theorem halt (s : E → Bool) :
    (¬∃ t, g.move s t) ↔ ∀ v, ¬g.lit s v := by
  constructor
  · intro none v yes
    let a := Finset.univ.filter (g.lit s)
    have non : a.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩⟩
    obtain ⟨w,hw,best⟩ := Finset.exists_min_image a g.key non
    have on_ := (Finset.mem_filter.mp hw).2
    obtain ⟨e,he⟩ := g.exits w on_.1
    have x : g.first s w :=
      ⟨on_,fun i hi => best i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)⟩
    exact none ⟨toggle e s,e,he.symm ▸ x,rfl⟩
  · rintro dark ⟨_,e,b,_⟩
    exact dark _ b.1

end Net
end Observable