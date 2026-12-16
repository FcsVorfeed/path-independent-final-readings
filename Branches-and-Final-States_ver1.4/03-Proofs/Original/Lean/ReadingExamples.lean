/- 
  纸条与纸带。这里只描述已经给定的两个
  筛选条件，以及任选一位后纸带怎样写入。没有生成第一次选择的规则。
-/
namespace ReadingExamples

def keep {α : Type} (s q : α → Prop) (a : α) : Prop := s a ∧ q a

theorem order {α : Type} (s q r : α → Prop) (a : α) :
    keep (keep s q) r a ↔ keep (keep s r) q a := by
  constructor
  · rintro ⟨⟨hs, hq⟩, hr⟩
    exact ⟨⟨hs, hr⟩, hq⟩
  · rintro ⟨⟨hs, hr⟩, hq⟩
    exact ⟨⟨hs, hq⟩, hr⟩

theorem twice {α : Type} (s q : α → Prop) (a : α) :
    keep (keep s q) q a ↔ keep s q a :=
  ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩

def choices (a : Nat) : Prop := a = 2 ∨ a = 3 ∨ a = 6
def evenNote (a : Nat) : Prop := a % 2 = 0
def thirdNote (a : Nat) : Prop := a % 3 = 0

theorem six (a : Nat) : keep (keep choices evenNote) thirdNote a ↔ a = 6 := by
  constructor
  · rintro ⟨⟨h, he⟩, ht⟩
    rcases h with h | h | h
    · subst a
      exact False.elim ((by decide : (2 : Nat) % 3 ≠ 0) ht)
    · subst a
      exact False.elim ((by decide : (3 : Nat) % 2 ≠ 0) he)
    · exact h
  · intro h
    subst a
    exact ⟨⟨Or.inr (Or.inr rfl), rfl⟩, rfl⟩

/-- Cells only. The clock t ranges over all natural numbers. -/
def cells (x b : Bool) : Nat → Option Bool × Option Bool
  | 0 => (none, none)
  | 1 => (some b, none)
  | _ + 2 => (some b, some (if x then !b else b))

def readBit (p : Option Bool × Option Bool) : Option Bool :=
  match p with
  | (some l, some r) => some (l != r)
  | _ => none

theorem starts_blank (x b : Bool) :
    cells x b 0 = (none, none) ∧ cells x b 1 = (some b, none) := by
  exact ⟨rfl, rfl⟩

theorem left_fixed (x b : Bool) (n : Nat) :
    (cells x b (n + 1)).1 = some b := by
  cases n <;> rfl

theorem different_left (x : Bool) (n : Nat) :
    (cells x true (n + 1)).1 ≠ (cells x false (n + 1)).1 := by
  rw [left_fixed, left_fixed]
  decide

theorem same_relation (x b : Bool) (n : Nat) :
    readBit (cells x b (n + 2)) = some x := by
  cases x <;> cases b <;> rfl

end ReadingExamples
