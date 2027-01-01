module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace OneBit

abbrev Seat := Fin 5
abbrev Person := Fin 5
abbrev Row := Seat → Person

def left (p : Row) (i : Seat) : ℕ :=
  if 0 < i.val then (p ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val else 5

def right (p : Row) (i : Seat) : ℕ :=
  if h : i.val + 1 < 5 then (p ⟨i.val + 1, h⟩).val else 5

def view (p : Row) (i : Seat) : Person × ℕ × ℕ := (p i, left p i, right p i)

/-- A common announcement is just the multiplicity of each symbol. -/
def bag {k : ℕ} (slips : Seat → Fin k) : Fin k → ℕ :=
  fun c => (List.ofFn slips).count c

/-- A protocol sees its usual three entries and one Boolean, never the seat. -/
abbrev Rule (k : ℕ) := Person → ℕ → ℕ → Bool → Fin k

/-- The distinguished person 4 asks whether a chosen neighbor is at the end.
Choose right if the two visible names add to 3, and left otherwise.
The Boolean is false for all other people and at either end. -/
def hint (p : Row) (i : Seat) : Bool :=
  decide (p i = 4 ∧ left p i < 4 ∧ right p i < 4 ∧
    (if left p i + right p i = 3 then i.val = 3 else i.val = 1))

def write {k : ℕ} (f : Rule k) (p : Row) (i : Seat) : Fin k :=
  f (p i) (left p i) (right p i) (hint p i)

/-- Even the distinguished observer can forget the bit after writing.
No seat or answer is compared in the hypotheses of the decoder. -/
def Decodes {k : ℕ} (f : Rule k) : Prop :=
  ∀ (p q : Row), Function.Bijective p → Function.Bijective q →
    bag (write f p) = bag (write f q) →
    ∀ i j, view p i = view q j → p = q ∧ i = j

def translate (a y : ℕ) : ℕ := if y < 4 then Nat.xor a y else y

def act (a : ℕ) (v : Fin 3) : Fin 3 :=
  if a = 1 ∨ a = 2 then (if v = 0 then 1 else if v = 1 then 0 else 2) else v

/-- Rows and columns correspond to 1,2,3,4,5 in the normalized view.
The entry 5 is the boundary. The diagonal is unused. -/
def ordinary : ℕ → ℕ → Fin 3
  | 1,2 => 1 | 1,3 => 1 | 1,4 => 2 | 1,5 => 2
  | 2,1 => 2 | 2,3 => 0 | 2,4 => 2 | 2,5 => 0
  | 3,1 => 0 | 3,2 => 1 | 3,4 => 0 | 3,5 => 1
  | 4,1 => 1 | 4,2 => 2 | 4,3 => 1 | 4,5 => 0
  | 5,1 => 0 | 5,2 => 2 | 5,3 => 2 | 5,4 => 1
  | _,_ => 0

def marked (l r : ℕ) (b : Bool) : Fin 3 :=
  if l = 5 then act r 1 else if r = 5 then act l 0 else
    act l (match Nat.xor l r with
      | 1 => if b then 2 else 1
      | 2 => if b then 1 else 2
      | _ => if b then 0 else 1)

def protocol : Rule 3 := fun x l r b =>
  if x = 4 then marked l r b
  else act x.val (ordinary (translate x.val l) (translate x.val r))

abbrev FullRule (k : ℕ) := Seat → Person → ℕ → ℕ → Fin k

def fullWrite {k : ℕ} (f : FullRule k) (p : Row) (i : Seat) : Fin k :=
  f i (p i) (left p i) (right p i)

/-- Extra information can even consist of one's exact seat, at both stages. -/
def Labelled {k : ℕ} (f : FullRule k) : Prop :=
  ∀ (p q : Row), Function.Bijective p → Function.Bijective q →
    bag (fullWrite f p) = bag (fullWrite f q) →
    ∀ i, view p i = view q i → p = q

def transpose : Person → Person := ![0,1,2,4,3]

def SwapLaw (f : FullRule 3) (r : Row) (s : Fin 3 → Fin 3) : Prop :=
  ∀ p : Row, Function.Bijective p → ∀ i,
    fullWrite f (r ∘ transpose ∘ p) i = s (fullWrite f (r ∘ p) i)

def Forgets (f : FullRule 3) : Prop :=
  ∀ p q : Row, Function.Bijective p → Function.Bijective q →
    bag (fullWrite f p) = bag (fullWrite f q) →
    ∀ i j, view p i = view q j → p = q

def RenameLaw (f : FullRule 3) (r t : Row) (s : Fin 3 → Fin 3) : Prop :=
  ∀ p : Row, Function.Bijective p → ∀ i,
    fullWrite f (r ∘ t ∘ p) i = s (fullWrite f (r ∘ p) i)

def cycle3 : Row := ![0,1,3,4,2]
def cycle4 : Row := ![1,2,3,0,4]
def cycle5 : Row := ![1,2,3,4,0]

def backward : Seat → Seat := ![4,3,2,1,0]

/-- Reflection accompanied by a permutation of the names, fixing the symbols. -/
def Reflects (f : FullRule 3) (r t : Row) : Prop :=
  ∀ p : Row, Function.Bijective p → ∀ i,
    fullWrite f (r ∘ t ∘ p ∘ backward) i = fullWrite f (r ∘ p) (backward i)

theorem ternary : Decodes protocol := by
  sorry

theorem lower {k : ℕ} (f : FullRule k) (hf : Labelled f) : 3 ≤ k := by
  sorry

theorem optimum : (∃ f : Rule 3, Decodes f) ∧
    ∀ k : ℕ, (∃ f : Rule k, Decodes f) → 3 ≤ k := by
  sorry

theorem no_transposition (f : FullRule 3) (hf : Labelled f)
    (r : Row) (hr : Function.Bijective r)
    (s : Fin 3 → Fin 3) (hs : Function.Involutive s) : ¬ SwapLaw f r s := by
  sorry

theorem no_three_cycle (f : FullRule 3) (hf : Labelled f) (r : Row)
    (hr : Function.Bijective r) (s : Fin 3 → Fin 3) : ¬ RenameLaw f r cycle3 s := by
  sorry

theorem no_four_fixed (f : FullRule 3) (hf : Forgets f) (r : Row)
    (hr : Function.Bijective r) : ¬ RenameLaw f r cycle4 id := by
  sorry

theorem no_five_cycle (f : FullRule 3) (hf : Forgets f) (r : Row)
    (hr : Function.Bijective r) (s : Fin 3 → Fin 3) : ¬ RenameLaw f r cycle5 s := by
  sorry

theorem no_reflected_swap (f : FullRule 3) (hf : Forgets f) (r : Row)
    (hr : Function.Bijective r) : ¬ Reflects f r ![1,0,2,3,4] := by
  sorry

theorem no_reflected_double (f : FullRule 3) (hf : Forgets f) (r : Row)
    (hr : Function.Bijective r) : ¬ Reflects f r ![1,0,3,2,4] := by
  sorry

end OneBit

namespace OneBit
namespace Marked

abbrev Slot := Fin 44
abbrev Color := Fin 3
abbrev Table := Slot → Color

def position (p : Row) : Seat :=
  if p 0 = 4 then 0 else if p 1 = 4 then 1 else
  if p 2 = 4 then 2 else if p 3 = 4 then 3 else 4

def encode (i : Seat) (l r : ℕ) : Slot :=
  let j := if i = 0 then r else if i = 4 then 4+l else
    8 + 3*(3*l + r - (if r > l then 1 else 0)) + (i.val - 1)
  ⟨j % 44, Nat.mod_lt _ (by decide)⟩

def slot (p : Row) : Slot :=
  encode (position p) (left p (position p)) (right p (position p))

def slips (p : Row) (c : Color) (i : Seat) : Color :=
  if p i = 4 then c else write protocol p i

def announce (m : Table) (p : Row) := bag (slips p (m (slot p)))

/-- If remember is true then the marked decoder also knows its seat. -/
def Reads (remember : Bool) (m : Table) : Prop :=
  ∀ p q : Row, Function.Bijective p → Function.Bijective q →
    announce m p = announce m q → ∀ i j, view p i = view q j →
    (remember = true → p i = 4 → i = j) → p = q ∧ i = j

def canonical : Table := fun j =>
  ⟨(544597755412264963408 / 3^j.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Exactly four entries have a second option. -/
def allowed (u : Slot) : List Color :=
  if u = 15 ∨ u = 21 ∨ u = 30 ∨ u = 36 then [canonical u,2] else [canonical u]

def Admissible (m : Table) : Prop := ∀ u, m u ∈ allowed u

/-- For each fixed ordered interior view d, there are three possible seats. -/
def atSeat (d : Fin 12) (k : Fin 3) : Slot := ⟨8+3*d.val+k.val,
    Nat.lt_succ_of_le (Nat.add_le_add
      (Nat.add_le_add (Nat.le_refl 8) (Nat.mul_le_mul_left 3 (Nat.le_of_lt_succ d.isLt)))
      (Nat.le_of_lt_succ k.isLt))⟩

/-- At most two different outputs are used at each interior view. -/
def Binary (m : Table) : Prop :=
  ∀ d : Fin 12, m (atSeat d 0) = m (atSeat d 1) ∨
    m (atSeat d 0) = m (atSeat d 2) ∨ m (atSeat d 1) = m (atSeat d 2)

/-- A fixed Boolean question necessarily identifies two interior seats,
independently of both neighbors. -/
def FixedPair (m : Table) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ ∀ d : Fin 12, m (atSeat d i) = m (atSeat d j)

abbrev Flags := Fin 4 → Bool

def variant (b : Flags) (u : Slot) : Color :=
  if (u = 15 ∧ b 0) ∨ (u = 21 ∧ b 1) ∨ (u = 30 ∧ b 2) ∨ (u = 36 ∧ b 3)
    then 2 else canonical u

theorem classification (m : Table) :
    (Reads true m ↔ Admissible m) ∧ (Reads false m ↔ Admissible m) := by
  sorry

theorem exactly_sixteen :
    ∃ e : (Fin 4 → Bool) ≃ {m : Table // Reads true m}, ∀ b, (e b).1 = variant b := by
  sorry

theorem each_view_varies {m : Table} (h : Reads true m) (d : Fin 12) :
    m (atSeat d 0) ≠ m (atSeat d 2) := by
  sorry

theorem unique_binary (m : Table) :
    Reads true m ∧ Binary m ↔ m = canonical := by
  sorry

theorem no_fixed_question {m : Table} (h : Reads true m)
    (question : Fin 3 → Bool) (encodeAnswer : Fin 12 → Bool → Color) :
    ¬ ∀ (d : Fin 12) (i : Fin 3), m (atSeat d i) = encodeAnswer d (question i) := by
  sorry

end Marked
end OneBit
