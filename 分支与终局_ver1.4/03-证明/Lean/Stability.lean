import Endpoint

/- A(FG p), AF(AG p) and uniform deadlines. The latter two agree on
   finite-state, total, unrestricted transition graphs. No fairness assumption.
   The target y is fixed outside all quantifiers over paths. -/
set_option autoImplicit false
open Endpoint
namespace Durable
variable {X Y : Type}

def closed (R : X → X → Prop) (x z : X) : Prop :=
  R x z ∨ (x = z ∧ ¬ ∃ w, R x w)

theorem serial_closed (R : X → X → Prop) (x : X) : ∃ z, closed R x z := by
  by_cases h : ∃ z, R x z
  · obtain ⟨z,hz⟩ := h
    exact ⟨z, Or.inl hz⟩
  · exact ⟨x, Or.inr ⟨rfl,h⟩⟩

theorem has_path {R : X → X → Prop} (total : ∀ x, ∃ z, R x z) (s : X) :
    ∃ f, Path R s f := by
  let f : Nat → X := Nat.rec s (fun _ x => Classical.choose (total x))
  exact ⟨f, rfl, fun n => Classical.choose_spec (total (f n))⟩

def Eventual (R : X → X → Prop) (s : X) (q : X → Y) (y : Y) : Prop :=
  ∀ f, Path R s f → ∃ N, ∀ n, N ≤ n → q (f n) = y

def Safe (R : X → X → Prop) (q : X → Y) (y : Y) (x : X) : Prop :=
  ∀ g, Path R x g → ∀ k, q (g k) = y

def Certifiable (R : X → X → Prop) (s : X) (q : X → Y) (y : Y) : Prop :=
  ∀ f, Path R s f → ∃ N, Safe R q y (f N)

def Deadline (R : X → X → Prop) (s : X) (q : X → Y) (y : Y) (N : Nat) : Prop :=
  ∀ f, Path R s f → ∀ n, N ≤ n → q (f n) = y

-- A loop may be a single self-edge. A forbidden readout may lie ON or AFTER it.
def Clean (R : X → X → Prop) (s : X) (q : X → Y) (y : Y) : Prop :=
  ∀ f, Path R s f → ∀ i j, i < j → f i = f j → ∀ k, i ≤ k → q (f k) = y

theorem target_unique {R : X → X → Prop} (total : ∀ x, ∃ z, R x z)
    {s : X} {q : X → Y} {a b : Y} (h : Eventual R s q a) (h' : Eventual R s q b) :
    a = b := by
  obtain ⟨f,hf⟩ := has_path total s
  obtain ⟨i,hi⟩ := h f hf
  obtain ⟨j,hj⟩ := h' f hf
  exact (hi (i+j) (by omega)).symm.trans (hj _ (by omega))

theorem repeat_in_prefix (xs : List X) (f : Nat → X) (m : Nat) (len : xs.length = m)
    (all : ∀ i, i ≤ m → f i ∈ xs) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  classical
  induction m generalizing xs f with
  | zero =>
    have h := all 0 (by omega)
    rw [List.length_eq_zero_iff.mp len] at h
    simp at h
  | succ m ih =>
    by_cases early : ∃ j, 0 < j ∧ j ≤ m+1 ∧ f 0 = f j
    · exact ⟨0,early⟩
    · have rest (i : Nat) (hi : i ≤ m) : f (i+1) ∈ xs.erase (f 0) := by
        have ne : f (i+1) ≠ f 0 := fun h => early ⟨i+1, by omega, by omega, h.symm⟩
        exact (List.mem_erase_of_ne ne).mpr (all _ (by omega))
      have shorter : (xs.erase (f 0)).length = m := by
        rw [List.length_erase_of_mem (all 0 (by omega)),len]; omega
      obtain ⟨i,j,ij,lim,eq⟩ := ih _ (fun n => f (n+1)) shorter rest
      exact ⟨i+1,j+1,by omega,by omega,eq⟩

variable {R : X → X → Prop} {s : X} {q : X → Y} {y : Y}

theorem suffix {f : Nat → X} (ok : Path R s f) (k : Nat) :
    Path R (f k) (fun n => f (k+n)) := by
  exact ⟨rfl, fun n => ok.2 (k+n)⟩

theorem splice {f g : Nat → X} (hf : Path R s f) (i : Nat) (hg : Path R (f i) g) :
    Path R s (fun n => if n < i then f n else g (n-i)) := by
  constructor
  · by_cases early : 0 < i
    · simp [early,hf.1]
    · have zero : i = 0 := by omega
      subst i
      simpa using hg.1.trans hf.1
  · intro n
    by_cases lt : n < i
    · by_cases before : n+1 < i
      · simpa [lt,before] using hf.2 n
      · have same : n+1 = i := by omega
        simp only [if_pos lt, if_neg before, Nat.sub_eq_zero_of_le (show n+1 ≤ i by omega), hg.1]
        exact same ▸ hf.2 n
    · have later : ¬ n+1 < i := by omega
      simp only [if_neg lt, if_neg later, Nat.sub_add_comm (show i ≤ n by omega)]
      exact hg.2 _

theorem safe_later {f : Nat → X} {i j : Nat} (hf : Path R s f)
    (safe : Safe R q y (f i)) (le : i ≤ j) : Safe R q y (f j) := by
  intro g hg k
  have start : f (i+(j-i)) = f j := by rw [Nat.add_sub_of_le le]
  have hg' : Path R (f (i+(j-i))) g := start.symm ▸ hg
  have h := splice (suffix hf i) (j-i) hg'
  have atK := safe _ h (j-i+k)
  simpa [show ¬ j-i+k < j-i by omega] using atK

theorem deadline_cert {N : Nat} (d : Deadline R s q y N) : Certifiable R s q y := by
  intro f hf
  refine ⟨N,?_⟩
  intro g hg k
  have prop := d _ (splice hf N hg) (N+k) (by omega)
  simpa [show ¬ N+k < N by omega] using prop

theorem cert_clean (c : Certifiable R s q y) : Clean R s q y := by
  intro f ok i j lt eq k ik
  let p := j-i
  have hp : 0 < p := by unfold p; omega
  have back : f (i+p) = f i := by rw [show i+p=j by unfold p; omega, eq]
  have loop := repeat_segment ok i p hp back
  obtain ⟨N,after⟩ := c _ loop
  have large := Nat.le_mul_of_pos_right N hp
  have atI := safe_later loop after (j:=i+N*p) (by omega)
  have ret : rewind i p (i+N*p) = i := by
    rw [rewind, if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_mod_left, Nat.add_zero]
  simp only [ret] at atI
  have atK := atI _ (suffix ok i) (k-i)
  simpa [Nat.add_sub_of_le ik] using atK

theorem clean_bound (xs : List X) (finite : ∀ f, Path R s f → ∀ i, f i ∈ xs)
    (c : Clean R s q y) : Deadline R s q y (xs.length-1) := by
  intro f ok k hk
  obtain ⟨i,j,lt,le,eq⟩ :=
    repeat_in_prefix xs f xs.length rfl (fun n _ => finite f ok n)
  exact c f ok i j lt eq k (by omega)

theorem exact_criteria (xs : List X) (finite : ∀ f, Path R s f → ∀ i, f i ∈ xs) :
    (Certifiable R s q y ↔ Clean R s q y) ∧
    (Clean R s q y ↔ ∃ N, Deadline R s q y N) ∧
    ((∃ N, Deadline R s q y N) ↔ Deadline R s q y (xs.length-1)) := by
  have cb := clean_bound (R:=R) (s:=s) (q:=q) (y:=y) xs finite
  exact ⟨⟨cert_clean, fun c => deadline_cert (cb c)⟩,
    ⟨fun c => ⟨_,cb c⟩, fun ⟨_,d⟩ => cert_clean (deadline_cert d)⟩,
    ⟨fun ⟨_,d⟩ => cb (cert_clean (deadline_cert d)), fun d => ⟨_,d⟩⟩⟩

-- Removing dead ends without adding self-loops makes a universal path
-- property vacuous. With the self-loop completion, only the actual readout works.
theorem dead_end :
    Eventual (fun _ _ : Unit => False) () (fun _ => false) true ∧
    ¬ Eventual (closed (fun _ _ : Unit => False)) () (fun _ => false) true := by
  constructor
  · exact fun f ok => False.elim (ok.2 0)
  · intro bad
    have good : Eventual (closed (fun _ _ : Unit => False)) () (fun _ => false) false :=
      fun _ _ => ⟨0,fun _ _ => rfl⟩
    exact Bool.false_ne_true (target_unique (serial_closed _) good bad)

-- Three configurations. Waiting at A is optional, B is observed for one step.
inductive Place where | A | B | C
deriving DecidableEq
open Place

def arrows : Place → Place → Prop
  | A,t => t = A ∨ t = B
  | B,t => t = C
  | C,t => t = C

def read : Place → Bool
  | B => true
  | _ => false

theorem three_states :
    Eventual arrows A read false ∧ ¬ Certifiable arrows A read false ∧
    ¬ ∃ N, Deadline arrows A read false N := by
  have weak : Eventual arrows A read false := by
    intro f ok
    by_cases visits : ∃ i, f i = B
    · obtain ⟨i,hi⟩ := visits
      have stays (n : Nat) (hn : i+1 ≤ n) : f n = C := by
        induction n with
        | zero => omega
        | succ n ih =>
          have link := ok.2 n
          by_cases eq : n = i
          · rw [eq,hi] at link
            subst n; exact link
          · rw [ih (by omega)] at link
            exact link
      exact ⟨i+1,fun n hn => by rw [stays n hn]; rfl⟩
    · refine ⟨0,?_⟩
      intro n _
      cases h : f n with
      | A => rfl
      | C => rfl
      | B => exact False.elim (visits ⟨n,h⟩)
  have no : ¬ Certifiable arrows A read false := by
    intro c
    obtain ⟨_,safe⟩ := c (fun _ => A) ⟨rfl, fun _ => Or.inl rfl⟩
    let go : Nat → Place := fun n =>
      match n with | 0 => A | 1 => B | _ => C
    have path : Path arrows A go := by
      refine ⟨rfl,?_⟩
      rintro (_ | _ | n)
      · exact Or.inr rfl
      · rfl
      · rfl
    exact Bool.false_ne_true (safe go path 1).symm
  exact ⟨weak,no,fun ⟨_,d⟩ => no (deadline_cert d)⟩

-- A total deterministic chain 0,...,m with only m reading true.
-- All m+1 states occur; the sharp deadline is exactly m.
def chain (m i j : Nat) := j = min (i+1) m
def atEnd (m i : Nat) : Bool := decide (i=m)

theorem sharp_chain (m : Nat) :
    (∀ f, Path (chain m) 0 f → ∀ k, f k ∈ List.range (m+1)) ∧
    (∀ N, Deadline (chain m) 0 (atEnd m) true N ↔ m ≤ N) := by
  have pos (f : Nat → Nat) (h : Path (chain m) 0 f) (k : Nat) : f k = min k m := by
    induction k with
    | zero => simpa using h.1
    | succ k ih =>
      have hn : f (k+1) = min (f k + 1) m := h.2 k
      omega
  constructor
  · intro f h k
    rw [List.mem_range,pos f h]
    omega
  · intro N
    constructor
    · intro d
      have p : Path (chain m) 0 (fun k => min k m) := by
        refine ⟨by simp,?_⟩
        intro n
        change min (n+1) m = min (min n m + 1) m
        omega
      have ready := d _ p N (Nat.le_refl N)
      simp [atEnd] at ready
      omega
    · intro le f h n hn
      have : f n = m := by rw [pos f h]; omega
      simp [atEnd,this]

#print axioms target_unique
#print axioms exact_criteria
#print axioms dead_end
#print axioms three_states
#print axioms sharp_chain

end Durable
