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

end Marked
end OneBit

/- OneBit.lean -/
/-
Five sages in a row, with one private yes/no answer for just one writer.
Inspired by Khovanova and Knop, arXiv:2610.33032, Question 12.
Names and positions are numbered 0 to 4. 5 denotes an absent neighbor.
This is a variant of the problem without seat labels.
-/

namespace OneBit

theorem no_other_hint (p : Row) (i : Seat) (h : p i ≠ 4) : hint p i = false := by
  simp [hint,h]

theorem one_recipient (p : Row) (hp : Function.Injective p) {i j : Seat}
    (hi : hint p i = true) (hj : hint p j = true) : i = j := by
  have h1 : p i = 4 := (of_decide_eq_true hi).1
  have h2 : p j = 4 := (of_decide_eq_true hj).1
  exact hp (h1.trans h2.symm)

theorem other_writers (x : Person) (hx : x ≠ 4) (l r : ℕ) (b c : Bool) :
    protocol x l r b = protocol x l r c := by simp [protocol,hx]

/-- A finite audit. Its input is a list of all rows and observer positions. -/
def asRow (xs : List Person) : Row := fun i => xs[i.val]?.getD 0
def rows : List Row := (List.finRange 5).permutations'.map asRow
def cases5 : List (Row × Seat) := rows.product (List.finRange 5)

theorem mem_cases (p : Row) (hp : Function.Bijective p) (i : Seat) : (p,i) ∈ cases5 := by
  refine List.mem_product.mpr ⟨List.mem_map.mpr ⟨List.ofFn p, ?_, ?_⟩,List.mem_finRange i⟩
  · rw [List.mem_permutations']
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hp.injective)
      (by decide : (List.finRange 5).Nodup)).mpr
    intro x
    exact iff_of_true (List.mem_ofFn.mpr (hp.surjective x)) (List.mem_finRange _)
  · funext j
    fin_cases j <;> rfl

/-- Only equal observations needing equal keys is used, not the converse. -/
def key (case5 : Row × Seat) : ℕ :=
  let p := case5.1
  let i := case5.2
  let h := bag (write protocol p)
  let v := view p i
  ((((v.1.val * 6 + v.2.1) * 6 + v.2.2) * 6 + h 0) * 6 + h 1) * 6 + h 2

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem check600 : (cases5.map key).Nodup := by decide +kernel

theorem ternary : Decodes protocol := by
  intro p q hp hq he i j hv
  have eq : key (p,i) = key (q,j) := by
    simp only [key, he, hv]
  have inj := (List.nodup_map_iff_inj_on (check600.of_map _)).mp check600
  exact Prod.mk.inj (inj _ (mem_cases _ hp i) _ (mem_cases _ hq j) eq)

end OneBit

/- Optimal.lean -/
namespace OneBit

/-- The six rows with an identical view for the leftmost person. -/
private def sample : Fin 6 → Row :=
  ![![0,1,2,3,4], ![0,1,2,4,3], ![0,1,3,2,4],
    ![0,1,3,4,2], ![0,1,4,2,3], ![0,1,4,3,2]]

private theorem row_ok (x : Fin 6) : Function.Bijective (sample x) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  exact (by decide : ∀ y : Fin 6, ∀ i j : Seat, sample y i = sample y j → i = j) x

private theorem sample_inj : Function.Injective sample := by
  intro a b h
  exact (by decide : ∀ x y : Fin 6, sample x 2 = sample y 2 →
    sample x 3 = sample y 3 → x = y) a b (congrFun h _) (congrFun h _)

private theorem same_endpoint : ∀ a : Fin 6, view (sample a) 0 = (0,5,1) := by decide

private theorem sum_bounded {k : ℕ} (hk : k ≤ 2) (xs : List (Fin k)) :
    (xs.map Fin.val).sum ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem count_via_sum {k : ℕ} (hk : k ≤ 2) (xs : List (Fin k)) (c : Fin k) :
    xs.count c = if c.val = 1 then (xs.map Fin.val).sum else xs.length - (xs.map Fin.val).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := sum_bounded hk xs
    simp only [List.count_cons, List.map_cons, List.sum_cons, List.length_cons, ih,
      beq_iff_eq, Fin.ext_iff]
    split_ifs <;> omega

private def tailScore {k : ℕ} (hk : k ≤ 2) (a : Seat → Fin k) : Fin 5 :=
  ⟨([a 1, a 2, a 3, a 4].map Fin.val).sum, by
    have h := sum_bounded hk [a 1, a 2, a 3, a 4]
    exact Nat.lt_succ_of_le h⟩

private theorem equal_bags {k : ℕ} (hk : k ≤ 2) (a b : Seat → Fin k)
    (h0 : a 0 = b 0) (ht : tailScore hk a = tailScore hk b) : bag a = bag b := by
  funext c
  have h : ([a 1,a 2,a 3,a 4].map Fin.val).sum =
      ([b 1,b 2,b 3,b 4].map Fin.val).sum := congrArg Fin.val ht
  have hs : ((List.ofFn a).map Fin.val).sum = ((List.ofFn b).map Fin.val).sum := by
    change (a 0).val + ([a 1,a 2,a 3,a 4].map Fin.val).sum =
      (b 0).val + ([b 1,b 2,b 3,b 4].map Fin.val).sum
    rw [h0,h]
  simp only [bag, count_via_sum hk, List.length_ofFn, hs]

theorem lower {k : ℕ} (f : FullRule k) (hf : Labelled f) : 3 ≤ k := by
  by_contra! h
  have h2 : k ≤ 2 := by omega
  let s : Fin 6 → Fin 5 := fun x => tailScore h2 (fullWrite f (sample x))
  have inj : Function.Injective s := by
    intro a b he
    have hv := (same_endpoint a).trans (same_endpoint b).symm
    have h0 : fullWrite f (sample a) 0 = fullWrite f (sample b) 0 :=
      congrArg (fun v : Person × ℕ × ℕ => f 0 v.1 v.2.1 v.2.2) hv
    exact sample_inj (hf _ _ (row_ok a) (row_ok b) (equal_bags h2 _ _ h0 he) 0 hv)
  have hcard := Fintype.card_le_of_injective _ inj
  simp at hcard

def withLabels {k : ℕ} (f : Rule k) : FullRule k := fun i x l r =>
  f x l r (decide (x = 4 ∧ l < 4 ∧ r < 4 ∧ (if l + r = 3 then i.val = 3 else i.val = 1)))

theorem labelled_of_decodes {k : ℕ} (f : Rule k) (hf : Decodes f) : Labelled (withLabels f) := by
  intro p q hp hq h i hv
  exact (hf p q hp hq h i i hv).1

theorem optimum : (∃ f : Rule 3, Decodes f) ∧
    ∀ k : ℕ, (∃ f : Rule k, Decodes f) → 3 ≤ k := by
  refine ⟨⟨protocol,ternary⟩, ?_⟩
  rintro k ⟨f,hf⟩
  exact lower _ (labelled_of_decodes f hf)

end OneBit

/- Transposition.lean -/
/-
Even in the fully labelled version a ternary solution cannot allow an
exchange of just two names accompanied by an involution of the symbols.
-/

namespace OneBit

private def firstThree : Fin 6 → Row :=
  ![![0,1,2,3,4], ![0,2,1,3,4], ![1,0,2,3,4],
    ![1,2,0,3,4], ![2,0,1,3,4], ![2,1,0,3,4]]

private theorem firstThree_ok (x : Fin 6) : Function.Bijective (firstThree x) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  exact (by decide : ∀ y : Fin 6, ∀ i j : Seat, firstThree y i = firstThree y j → i = j) x

private theorem transpose_ok : Function.Bijective transpose := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  exact (by decide : ∀ i j : Seat, transpose i = transpose j → i = j)

private theorem firstThree_inj : Function.Injective firstThree := by
  intro x y e
  exact (by decide : ∀ a b : Fin 6, firstThree a 0 = firstThree b 0 →
    firstThree a 1 = firstThree b 1 → a = b) x y (congrFun e _) (congrFun e _)

private theorem fixed_view (r : Row) (x : Fin 6) (i : Seat) (h : i = 0 ∨ i = 1) :
    view (r ∘ transpose ∘ firstThree x) i = view (r ∘ firstThree x) i := by
  rcases h with rfl | rfl <;> fin_cases x <;> rfl

private theorem fixed_end (r : Row) (x : Fin 6) :
    view (r ∘ firstThree x) 4 = (r 4,(r 3).val,5) := by
  fin_cases x <;> rfl

private theorem by_view (f : FullRule 3) {p q : Row} {i : Seat}
    (h : view p i = view q i) : fullWrite f p i = fullWrite f q i :=
  congrArg (fun v : Person × ℕ × ℕ => f i v.1 v.2.1 v.2.2) h

private theorem fixed_unique (s : Fin 3 → Fin 3) (hs : Function.Involutive s)
    (hn : ¬ ∀ c, s c = c) (a b : Fin 3) (ha : s a = a) (hb : s b = b) : a = b := by
  let v (x y z : Fin 3) := ![x,y,z]
  have all : ∀ x y z : Fin 3, (∀ c, v x y z (v x y z c) = c) →
      (¬ ∀ c, v x y z c = c) → ∀ i j, v x y z i = i → v x y z j = j → i = j := by decide
  have e : v (s 0) (s 1) (s 2) = s := by funext c; fin_cases c <;> rfl
  have use := all (s 0) (s 1) (s 2)
  rw [e] at use
  exact use hs hn a b ha hb

/-- The six unordered pairs of ternary symbols with repetition. -/
private def pairCode : Fin 3 → Fin 3 → Fin 6 :=
  ![![0,1,2], ![1,3,4], ![2,4,5]]

private theorem pair_ok : ∀ a b c d : Fin 3, pairCode a b = pairCode c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide

private theorem end_bag {a b : Seat → Fin 3}
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h4 : a 4 = b 4)
    (e : pairCode (a 2) (a 3) = pairCode (b 2) (b 3)) : bag a = bag b := by
  funext c
  change [a 0,a 1,a 2,a 3,a 4].count c = [b 0,b 1,b 2,b 3,b 4].count c
  rw [h0,h1,h4]
  rcases pair_ok _ _ _ _ e with ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,k]
  · rw [h,k]
    simp only [List.count_cons]
    omega

private theorem symmetric_bag (s : Fin 3 → Fin 3) (hs : Function.Involutive s)
    (a : Seat → Fin 3) (h : s (a 0) = a 0) (h1 : s (a 1) = a 1)
    (e : pairCode (a 2) (a 3) = pairCode (a 0) (s (a 4))) :
    bag (s ∘ a) = bag a := by
  funext c
  change [s (a 0),s (a 1),s (a 2),s (a 3),s (a 4)].count c =
    [a 0,a 1,a 2,a 3,a 4].count c
  rcases pair_ok _ _ _ _ e with ⟨u,v⟩ | ⟨u,v⟩ <;>
    rw [u,v] <;> simp only [h,h1,hs (a 4),List.count_cons] <;> omega

/-- No solution, even with all seat labels, can have a transposition symmetry. -/
theorem no_transposition (f : FullRule 3) (hf : Labelled f)
    (r : Row) (hr : Function.Bijective r)
    (s : Fin 3 → Fin 3) (hs : Function.Involutive s) : ¬ SwapLaw f r s := by
  intro law
  let p (x : Fin 6) := r ∘ firstThree x
  let a (x : Fin 6) := fullWrite f (p x)
  have valid (x : Fin 6) : Function.Bijective (p x) := hr.comp (firstThree_ok x)
  have neq (x : Fin 6) : bag (s ∘ a x) ≠ bag (a x) := by
    intro he
    have hw : fullWrite f (r ∘ transpose ∘ firstThree x) = s ∘ a x :=
      funext (law _ (firstThree_ok x))
    rw [← hw] at he
    have eq := hf _ _ (hr.comp (transpose_ok.comp (firstThree_ok x))) (valid x)
      he 0 (fixed_view r x 0 (Or.inl rfl))
    have hn := hr.injective (congrFun eq 4)
    fin_cases x <;> exact (by decide : (3 : Person) ≠ 4) hn
  have hn : ¬ ∀ c, s c = c := by
    intro he
    apply neq 0
    exact congrArg bag (funext fun i => he (a 0 i))
  have fix (x : Fin 6) (i : Seat) (hi : i = 0 ∨ i = 1) : s (a x i) = a x i :=
    (law _ (firstThree_ok x) i).symm.trans (by_view f (fixed_view r x i hi))
  have f0 (x : Fin 6) := fix x 0 (Or.inl rfl)
  have f1 (x : Fin 6) := fix x 1 (Or.inr rfl)
  have v4 (x y : Fin 6) : view (p x) 4 = view (p y) 4 :=
    (fixed_end r x).trans (fixed_end r y).symm
  let g (x : Fin 6) := pairCode (a x 2) (a x 3)
  have ig : Function.Injective g := by
    intro x y hxy
    have hb : bag (a x) = bag (a y) := end_bag
      (fixed_unique s hs hn _ _ (f0 x) (f0 y))
      (fixed_unique s hs hn _ _ (f1 x) (f1 y)) (by_view f (v4 x y)) hxy
    have he := hf _ _ (valid x) (valid y) hb 4 (v4 x y)
    exact firstThree_inj (funext fun i => hr.injective (congrFun he i))
  have onto := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨ig,rfl⟩).surjective
  obtain ⟨x,hx⟩ := onto (pairCode (a 0 0) (s (a 0 4)))
  apply neq x
  apply symmetric_bag s hs _ (f0 x) (f1 x)
  have u : a 0 0 = a x 0 := fixed_unique s hs hn _ _ (f0 0) (f0 x)
  have v : a 0 4 = a x 4 := by_view f (v4 0 x)
  rw [u,v] at hx
  exact hx

end OneBit

/- Cycles.lean -/
/- Short symmetry obstructions. Coordinates are changed by any bijection r. -/

namespace OneBit

private theorem bij (p : Row) (hi : ∀ i j, p i = p j → i = j) : Function.Bijective p :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun {_ _} => hi _ _,rfl⟩

private theorem fix3 (s : Fin 3 → Fin 3) (a c : Fin 3)
    (ha : s a = a) (hc : s (s (s c)) = c) : s c = c := by
  let v (x y z : Fin 3) := ![x,y,z]
  have h : ∀ x y z i j : Fin 3, v x y z i = i →
      v x y z (v x y z (v x y z j)) = j → v x y z j = j := by decide +kernel
  have e : v (s 0) (s 1) (s 2) = s := by funext i; fin_cases i <;> rfl
  have he := h (s 0) (s 1) (s 2) a c
  rw [e] at he
  exact he ha hc

private theorem fix5 (s : Fin 3 → Fin 3) (c : Fin 3)
    (hc : s (s (s (s (s c)))) = c) : s c = c := by
  let v (x y z : Fin 3) := ![x,y,z]
  have h : ∀ x y z i : Fin 3,
      v x y z (v x y z (v x y z (v x y z (v x y z i)))) = i → v x y z i = i :=
    by decide +kernel
  have e : v (s 0) (s 1) (s 2) = s := by funext i; fin_cases i <;> rfl
  have he := h (s 0) (s 1) (s 2) c
  rw [e] at he
  exact he hc

theorem no_three_cycle (f : FullRule 3) (hf : Labelled f) (r : Row)
    (hr : Function.Bijective r) (s : Fin 3 → Fin 3) : ¬ RenameLaw f r cycle3 s := by
  intro law
  have ht := bij cycle3 (by decide)
  have e : r ∘ cycle3 ∘ cycle3 ∘ cycle3 = r := by funext i; fin_cases i <;> rfl
  have he (i : Seat) : fullWrite f (r ∘ cycle3) i = s (fullWrite f r i) :=
    law id Function.bijective_id i
  have ha : s (fullWrite f r 0) = fullWrite f r 0 := (he 0).symm
  have hw : fullWrite f (r ∘ cycle3) = fullWrite f r := by
    funext i
    rw [he]
    apply fix3 s _ _ ha
    rw [← he, ← law _ ht, ← law _ (ht.comp ht), e]
  have eq := hf _ _ (hr.comp ht) hr (congrArg bag hw) 0 rfl
  exact (by decide : (3 : Person) ≠ 2) (hr.injective (congrFun eq 2))

theorem no_four_fixed (f : FullRule 3) (hf : Forgets f) (r : Row)
    (hr : Function.Bijective r) : ¬ RenameLaw f r cycle4 id := by
  intro law
  have hw : fullWrite f (r ∘ cycle4) = fullWrite f r :=
    funext (law id Function.bijective_id)
  have eq := hf _ _ (hr.comp (bij cycle4 (by decide))) hr (congrArg bag hw) 1 2 rfl
  exact (by decide : (1 : Person) ≠ 0) (hr.injective (congrFun eq 0))

theorem no_five_cycle (f : FullRule 3) (hf : Forgets f) (r : Row)
    (hr : Function.Bijective r) (s : Fin 3 → Fin 3) : ¬ RenameLaw f r cycle5 s := by
  intro law
  have ht := bij cycle5 (by decide)
  have e : r ∘ cycle5 ∘ cycle5 ∘ cycle5 ∘ cycle5 ∘ cycle5 = r := by
    funext i; fin_cases i <;> rfl
  have he (i : Seat) : fullWrite f (r ∘ cycle5) i = s (fullWrite f r i) :=
    law id Function.bijective_id i
  have hw : fullWrite f (r ∘ cycle5) = fullWrite f r := by
    funext i
    rw [he]
    apply fix5
    rw [← he, ← law _ ht, ← law _ (ht.comp ht), ← law _ (ht.comp (ht.comp ht)),
      ← law _ (ht.comp (ht.comp (ht.comp ht))), e]
  have eq := hf _ _ (hr.comp ht) hr (congrArg bag hw) 1 2 rfl
  exact (by decide : (1 : Person) ≠ 0) (hr.injective (congrFun eq 0))

private theorem same_bag_backwards (w : Seat → Fin 3) : bag (w ∘ backward) = bag w := by
  funext c
  change [w 4,w 3,w 2,w 1,w 0].count c = [w 0,w 1,w 2,w 3,w 4].count c
  simp only [List.count_cons]
  omega

private theorem reflection_collision {f : FullRule 3} {r t p : Row}
    (hf : Forgets f) (hr : Function.Bijective r) (ht : Function.Bijective t)
    (hp : Function.Bijective p) (law : Reflects f r t) {i j : Seat}
    (hv : view (r ∘ t ∘ p ∘ backward) i = view (r ∘ p) j) :
    t (p 4) = p 0 := by
  have hw : fullWrite f (r ∘ t ∘ p ∘ backward) = fullWrite f (r ∘ p) ∘ backward :=
    funext (law p hp)
  have he := (congrArg bag hw).trans (same_bag_backwards _)
  have hb := bij backward (by decide)
  have eq := hf _ _ (hr.comp (ht.comp (hp.comp hb))) (hr.comp hp) he i j hv
  exact hr.injective (congrFun eq 0)

theorem no_reflected_swap (f : FullRule 3) (hf : Forgets f) (r : Row)
    (hr : Function.Bijective r) : ¬ Reflects f r ![1,0,2,3,4] := by
  intro law
  have he := reflection_collision (p := ![0,2,1,3,4]) (i := 3) (j := 1)
    hf hr (bij _ (by decide)) (bij _ (by decide)) law rfl
  exact (by decide : (4 : Person) ≠ 0) he

theorem no_reflected_double (f : FullRule 3) (hf : Forgets f) (r : Row)
    (hr : Function.Bijective r) : ¬ Reflects f r ![1,0,3,2,4] := by
  intro law
  have he := reflection_collision (p := ![0,1,2,4,3]) (i := 1) (j := 3)
    hf hr (bij _ (by decide)) (bij _ (by decide)) law rfl
  exact (by decide : (2 : Person) ≠ 0) he

end OneBit

/- Marked.lean -/
/-
Fix the four ordinary writers of OneBit.protocol. Give player 4 the
exact seat, without imposing any symmetry or restriction on that player.
-/

namespace OneBit
namespace Marked

theorem position_eq {p : Row} (hp : Function.Injective p) {i : Seat} (hi : p i = 4) :
    position p = i := by
  unfold position
  split_ifs with h0 h1 h2 h3
  · exact hp (h0.trans hi.symm)
  · exact hp (h1.trans hi.symm)
  · exact hp (h2.trans hi.symm)
  · exact hp (h3.trans hi.symm)
  · fin_cases i <;> first | rfl | contradiction

theorem local_slot {p : Row} (hp : Function.Injective p) {i : Seat} (hi : p i = 4) :
    slot p = encode i (left p i) (right p i) := by
  simp only [slot,position_eq hp hi]

theorem withRecall {m : Table} (h : Reads false m) : Reads true m := by
  intro p q hp hq he i j hv _
  exact h p q hp hq he i j hv (by simp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
private theorem canonical_cases : (rows.all fun p =>
    decide (canonical (slot p) = write protocol p (position p))) = true := by decide +kernel

theorem same_protocol (p : Row) (hp : Function.Bijective p) :
    slips p (canonical (slot p)) = write protocol p := by
  funext i
  unfold slips
  split_ifs with h
  · have mem := (List.mem_product.mp (mem_cases p hp i)).1
    have e : canonical (slot p) = write protocol p (position p) :=
      of_decide_eq_true (List.all_eq_true.mp canonical_cases p mem)
    rwa [position_eq hp.injective h] at e
  · rfl

theorem canonical_reads : Reads false canonical := by
  intro p q hp hq he i j hv _
  rw [announce, announce, same_protocol p hp, same_protocol q hq] at he
  exact ternary p q hp hq he i j hv

end Marked
end OneBit

/- Pruning.lean -/
/-
A kernel-checked certificate of the necessary restrictions on the 44 slots.
The list is untrusted input. The checker verifies the actual rows, observers
and bags on each step. It imports no external search or computation.
-/

namespace OneBit.Marked
namespace Pruning

abbrev Ban := Slot × Color

/-- Each six-digit block stores a five-person row followed by its observer
seat. Leading zeros are implicit. The separator in the data is cosmetic. -/
private def unpack (w : ℕ) : Row × Seat :=
  (fun i => ⟨(w / 10^(5-i.val) % 10) % 5, by omega⟩, ⟨w%5, by omega⟩)

private abbrev rowOK (p : Row) := ∀ i j : Seat, p i = p j → i = j

private theorem ok_bij {p : Row} (h : rowOK p) : Function.Bijective p :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun {_ _} => h _ _,rfl⟩

/-- A single witness shows that the two slot assignments cannot coexist. -/
private abbrev collision (u v : Ban) (w : ℕ) : Prop :=
  let a := unpack (w / 1000000)
  let b := unpack (w % 1000000)
  rowOK a.1 ∧ rowOK b.1 ∧ (∃ i : Seat, a.1 i ≠ b.1 i) ∧
    slot a.1 = u.1 ∧ slot b.1 = v.1 ∧ view a.1 a.2 = view b.1 b.2 ∧
    (a.1 a.2 = 4 → a.2 = b.2) ∧
    ∀ c : Color, bag (slips a.1 u.2) c = bag (slips b.1 v.2) c

private theorem collision_sound {m : Table} (h : Reads true m) {u v : Ban} {w : ℕ}
    (hw : collision u v w) (hu : m u.1 = u.2) (hv : m v.1 = v.2) : False := by
  obtain ⟨ha,hb,⟨i,hi⟩,e,f,he,hr,hg⟩ := hw
  have be := funext hg
  rw [← hu, ← hv, ← e, ← f] at be
  exact hi (congrFun (h _ _ (ok_bij ha) (ok_bij hb) be _ _ he (fun _ => hr)).1 i)

/-- To remove one color at t, choose a second slot j. For each of its
three colors, cite an earlier exclusion or supply a collision. -/
private structure Step where
  t : Ban
  j : Slot
  evidence : Color → ℕ

private abbrev justified (seen : List Ban) (s : Step) : Prop :=
  ∀ c : Color, (s.j,c) ∈ seen ∨ collision s.t (s.j,c) (s.evidence c)

private def check (seen : List Ban) : List Step → Bool
  | [] => true
  | s :: ss => decide (justified seen s) && check (s.t :: seen) ss

private def excluded (m : Table) (seen : List Ban) : Prop :=
  ∀ u ∈ seen, m u.1 ≠ u.2

private theorem sound {m : Table} (h : Reads true m) (seen : List Ban) (ss : List Step)
    (hx : excluded m seen) (hc : check seen ss = true) : excluded m (ss.map Step.t) := by
  induction ss generalizing seen with
  | nil => simp [excluded]
  | cons s ss ih =>
    obtain ⟨hj,hc'⟩ := Bool.and_eq_true_iff.mp hc
    have ht : m s.t.1 ≠ s.t.2 := by
      intro hu
      rcases (of_decide_eq_true hj : justified seen s) (m s.j) with he | he
      · exact hx _ he rfl
      · exact collision_sound h he hu rfl
    have hall := ih (s.t :: seen) (by
      intro u hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ht
      · exact hx _ hmem) hc'
    intro u hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ht
    · exact hall _ hmem

private def steps : List Step := [
  ⟨(0, 2), 4, ![403213_321041, 401323_132041, 402313_231041]⟩,
  ⟨(1, 2), 0, ![410324_401324, 412302_401233, 0]⟩,
  ⟨(2, 2), 5, ![423102_023142, 420312_203141, 420132_320142]⟩,
  ⟨(3, 2), 2, ![430122_423013, 432104_423104, 0]⟩,
  ⟨(4, 1), 0, ![213041_402133, 231041_402313, 0]⟩,
  ⟨(5, 0), 1, ![320141_413203, 302141_413023, 0]⟩,
  ⟨(5, 2), 4, ![230140_231040, 0, 230141_123042]⟩,
  ⟨(6, 0), 1, ![013242_413202, 103241_410322, 0]⟩,
  ⟨(7, 1), 0, ![012341_401232, 102342_402312, 0]⟩,
  ⟨(7, 2), 5, ![0, 102342_023141, 0]⟩,
  ⟨(9, 0), 7, ![204130_201340, 0, 0]⟩,
  ⟨(10, 2), 4, ![320412_312043, 0, 320410_321040]⟩,
  ⟨(12, 0), 4, ![304211_213043, 0, 104231_321043]⟩,
  ⟨(12, 1), 7, ![104230_102340, 0, 0]⟩,
  ⟨(13, 0), 12, ![0, 0, 310422_104231]⟩,
  ⟨(13, 1), 4, ![130422_123043, 0, 310421_231042]⟩,
  ⟨(14, 2), 5, ![0, 043213_032142, 0]⟩,
  ⟨(15, 0), 4, ![104321_231043, 0, 204311_312043]⟩,
  ⟨(16, 2), 12, ![0, 0, 210432_104231]⟩,
  ⟨(17, 1), 12, ![0, 0, 140234_104234]⟩,
  ⟨(18, 1), 5, ![0, 214031_302143, 0]⟩,
  ⟨(18, 2), 13, ![0, 0, 314020_310420]⟩,
  ⟨(19, 1), 5, ![0, 231400_230140, 0]⟩,
  ⟨(19, 2), 5, ![0, 231402_203143, 0]⟩,
  ⟨(21, 1), 18, ![314200_314020, 0, 0]⟩,
  ⟨(22, 0), 13, ![0, 0, 301424_130424]⟩,
  ⟨(22, 2), 5, ![0, 031422_023143, 0]⟩,
  ⟨(24, 0), 18, ![214300_214030, 0, 0]⟩,
  ⟨(24, 1), 22, ![0, 014321_301422, 0]⟩,
  ⟨(25, 0), 5, ![0, 021432_032143, 0]⟩,
  ⟨(25, 1), 18, ![021432_214031, 0, 0]⟩,
  ⟨(26, 2), 18, ![240312_214033, 0, 0]⟩,
  ⟨(27, 0), 18, ![124033_214033, 0, 0]⟩,
  ⟨(27, 1), 6, ![0, 124031_031243, 324011_103243]⟩,
  ⟨(28, 0), 19, ![312404_231404, 0, 0]⟩,
  ⟨(28, 1), 27, ![0, 0, 132402_324011]⟩,
  ⟨(29, 2), 13, ![0, 0, 241303_130421]⟩,
  ⟨(30, 1), 5, ![0, 324100_320140, 0]⟩,
  ⟨(31, 0), 22, ![0, 302410_301420, 0]⟩,
  ⟨(31, 2), 27, ![0, 0, 032412_324011]⟩,
  ⟨(33, 1), 5, ![0, 024310_023140, 0]⟩,
  ⟨(33, 2), 24, ![0, 0, 124303_214303]⟩,
  ⟨(34, 2), 25, ![0, 0, 102434_021434]⟩,
  ⟨(35, 2), 25, ![0, 0, 340213_021431]⟩,
  ⟨(36, 0), 18, ![134023_314023, 0, 0]⟩,
  ⟨(37, 1), 28, ![0, 0, 123404_312404]⟩,
  ⟨(37, 2), 7, ![213402_201343, 0, 0]⟩,
  ⟨(39, 0), 37, ![234101_123402, 0, 0]⟩,
  ⟨(39, 1), 7, ![234101_102343, 0, 0]⟩,
  ⟨(40, 0), 39, ![0, 0, 023412_234101]⟩,
  ⟨(40, 1), 5, ![0, 023410_023140, 0]⟩,
  ⟨(41, 0), 27, ![0, 0, 342014_324014]⟩,
  ⟨(42, 0), 7, ![134201_201343, 0, 0]⟩,
  ⟨(42, 2), 12, ![0, 0, 034213_304213]⟩,
  ⟨(43, 0), 7, ![013420_012340, 0, 0]⟩,
  ⟨(43, 2), 13, ![0, 0, 013424_130424]⟩,
  ⟨(0, 0), 19, ![403213_321401, 0, 0]⟩,
  ⟨(1, 1), 5, ![0, 413203_320141, 0]⟩,
  ⟨(2, 1), 5, ![0, 420132_320142, 0]⟩,
  ⟨(3, 0), 5, ![0, 432012_320141, 0]⟩,
  ⟨(4, 2), 5, ![0, 321040_320140, 0]⟩,
  ⟨(6, 2), 4, ![013242_132041, 0, 0]⟩,
  ⟨(8, 0), 24, ![0, 0, 041324_014324]⟩,
  ⟨(8, 1), 0, ![0, 041233_401233, 0]⟩,
  ⟨(9, 2), 12, ![0, 0, 304120_304210]⟩,
  ⟨(10, 0), 1, ![230411_412303, 0, 0]⟩,
  ⟨(11, 0), 2, ![042132_421301, 0, 0]⟩,
  ⟨(11, 2), 42, ![0, 042132_034213, 0]⟩,
  ⟨(14, 0), 0, ![0, 043213_403213, 0]⟩,
  ⟨(16, 1), 25, ![0, 0, 210434_021434]⟩,
  ⟨(17, 0), 1, ![140323_410323, 0, 0]⟩,
  ⟨(20, 1), 1, ![142303_412303, 0, 0]⟩,
  ⟨(20, 2), 17, ![0, 0, 142030_140320]⟩,
  ⟨(23, 1), 20, ![143200_142300, 0, 0]⟩,
  ⟨(23, 2), 20, ![143200_142030, 0, 0]⟩,
  ⟨(26, 1), 0, ![0, 240312_403121, 0]⟩,
  ⟨(29, 1), 26, ![241030_240310, 0, 0]⟩,
  ⟨(32, 0), 29, ![243010_241300, 0, 0]⟩,
  ⟨(32, 1), 33, ![243102_024313, 0, 0]⟩,
  ⟨(34, 1), 3, ![0, 012431_430123, 0]⟩,
  ⟨(35, 0), 0, ![0, 340212_402131, 0]⟩,
  ⟨(38, 0), 23, ![341204_143204, 0, 0]⟩,
  ⟨(38, 2), 35, ![0, 341020_340210, 0]⟩,
  ⟨(41, 1), 3, ![0, 342103_432103, 0]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem checked : check [] steps = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem cover : ∀ u : Slot, ∀ c : Color, c ∈ allowed u ∨
    (u,c) ∈ steps.map Step.t := by decide +kernel

theorem necessary {m : Table} (h : Reads true m) : Admissible m := by
  have hx := sound h [] steps (by simp [excluded]) checked
  intro u
  exact (cover u (m u)).resolve_right fun he => hx _ he rfl

end Pruning
end OneBit.Marked

/- Flexible.lean -/
/- Sufficiency for every allowed table at once. -/

namespace OneBit.Marked

abbrev Observation := (Row × Seat) × Color

def expanded : List Observation :=
  cases5.flatMap (fun t => (allowed (slot t.1)).map fun c => (t,c))

private theorem expanded_mem (m : Table) (ha : Admissible m) (p : Row)
    (hp : Function.Bijective p) (i : Seat) : ((p,i), m (slot p)) ∈ expanded :=
  List.mem_flatMap.mpr ⟨(p,i),mem_cases p hp i,
    List.mem_map.mpr ⟨m (slot p), ha _,rfl⟩⟩

def pack (v : Person × ℕ × ℕ) (b : Color → ℕ) : ℕ :=
  (((v.1.val * 6 + v.2.1) * 6 + v.2.2) * 6 + b 0) * 6 + b 1

def observation (t : Observation) : ℕ :=
  pack (view t.1.1 t.1.2) (bag (slips t.1.1 t.2))

/-- Only compare the marked observer against rows compatible with the same
table entry for the middle seat. That entry depends on the observed pair
and the fixed public table, even if the actual seat is unknown. -/
private def middle (v : Person × ℕ × ℕ) := encode 2 v.2.1 v.2.2

private def pool (b : Bool) := expanded.filter fun t =>
  let v := view t.1.1 t.1.2
  decide (v.1 = 4 → slot t.1.1 = middle v → decide (t.2 = 2) = b)

private theorem pool_mem {m : Table} (ha : Admissible m) (p : Row)
    (hp : Function.Bijective p) (i : Seat) :
    ((p,i),m (slot p)) ∈ pool (decide (m (middle (view p i)) = 2)) := by
  apply List.mem_filter.mpr
  refine ⟨expanded_mem _ ha p hp i,decide_eq_true ?_⟩
  intro _ he
  exact congrArg (fun j => decide (m j = 2)) he

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem check_pools (b : Bool) : ((pool b).map observation).Nodup := by
  cases b <;> decide +kernel

theorem sufficient {m : Table} (ha : Admissible m) : Reads false m := by
  intro p q hp hq he i j hv _
  have e : observation ((p,i),m (slot p)) = observation ((q,j),m (slot q)) :=
    congrArg₂ pack hv he
  have ck := check_pools (decide (m (middle (view q j)) = 2))
  have inj := (List.nodup_map_iff_inj_on (ck.of_map _)).mp ck
  have h1 := pool_mem ha p hp i
  rw [hv] at h1
  exact Prod.mk.inj (Prod.mk.inj
    (inj _ h1 _ (pool_mem ha q hq j) e)).1

end OneBit.Marked

/- Rigidity.lean -/
/-
Sharp classification for the displayed ordinary table.
The marker may use any seat-dependent rule. The results here do not
rely on the independent computer enumeration of other ordinary tables.
-/

namespace OneBit.Marked

theorem classification (m : Table) :
    (Reads true m ↔ Admissible m) ∧ (Reads false m ↔ Admissible m) :=
  ⟨⟨Pruning.necessary,fun h => withRecall (sufficient h)⟩,
    ⟨fun h => Pruning.necessary (withRecall h),sufficient⟩⟩

private def recover (m : Table) : Flags :=
  fun i => decide (m (![15,21,30,36] i) = 2)

private theorem allowed_variant (b : Flags) : Admissible (variant b) := by
  intro u
  unfold variant allowed
  split_ifs <;> simp_all

private theorem left_inv (b : Flags) : recover (variant b) = b := by
  funext i
  fin_cases i <;> simp [recover,variant]
  all_goals intro h; exfalso; revert h; decide

private theorem right_inv (m : Table) (h : Admissible m) : variant (recover m) = m := by
  funext u
  have hu := h u
  unfold allowed at hu
  split at hu
  next e =>
    rcases e with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu <;>
      rcases hu with h | h <;> simp [variant,recover,h] <;> decide
  next e =>
    simp only [List.mem_singleton] at hu
    simp only [variant]
    split
    · grind
    · exact hu.symm

/-- Four Boolean choices, each independently recoverable from a winning table. -/
private def allWinners : Flags ≃ {m : Table // Reads true m} where
  toFun b := ⟨variant b, withRecall (sufficient (allowed_variant b))⟩
  invFun y := recover y.1
  left_inv := left_inv
  right_inv y := Subtype.ext (right_inv y.1 (Pruning.necessary y.2))

theorem exactly_sixteen :
    ∃ e : (Fin 4 → Bool) ≃ {m : Table // Reads true m}, ∀ b, (e b).1 = variant b :=
  ⟨allWinners,fun _ => rfl⟩

private theorem limited (d : Fin 12) (a b c : Color)
    (ha : a ∈ allowed (atSeat d 0)) (hb : b ∈ allowed (atSeat d 1))
    (hc : c ∈ allowed (atSeat d 2)) (he : a = b ∨ a = c ∨ b = c) :
    b = canonical (atSeat d 1) := by
  exact (by decide +kernel : ∀ z : Fin 12, ∀ u v w : Color,
    u ∈ allowed (atSeat z 0) → v ∈ allowed (atSeat z 1) →
    w ∈ allowed (atSeat z 2) → (u = v ∨ u = w ∨ v = w) →
    v = canonical (atSeat z 1)) d a b c ha hb hc he

theorem binary_unique {m : Table} (h : Reads true m) (hb : Binary m) : m = canonical := by
  have ha := Pruning.necessary h
  funext u
  have cover : ∀ j : Slot, allowed j = [canonical j] ∨
      ∃ d : Fin 12, j = atSeat d 1 := by decide +kernel
  rcases cover u with he | ⟨d,rfl⟩
  · have hu := ha u
    rwa [he,List.mem_singleton] at hu
  · exact limited d _ _ _ (ha _) (ha _) (ha _) (hb d)

/-- For every ordered pair of distinct neighbours, even the seat-aware
writer must distinguish at least two positions. -/
theorem each_view_varies {m : Table} (h : Reads true m) (d : Fin 12) :
    m (atSeat d 0) ≠ m (atSeat d 2) := by
  have ha := Pruning.necessary h
  exact (by decide +kernel : ∀ z : Fin 12, ∀ a b : Color,
    a ∈ allowed (atSeat z 0) → b ∈ allowed (atSeat z 2) → a ≠ b) d _ _ (ha _) (ha _)

theorem unique_binary (m : Table) :
    Reads true m ∧ Binary m ↔ m = canonical := by
  refine ⟨fun h => binary_unique h.1 h.2, ?_⟩
  rintro rfl
  exact ⟨withRecall canonical_reads, by unfold Binary; decide +kernel⟩

private theorem fixed_binary {m : Table} (h : FixedPair m) : Binary m := by
  obtain ⟨i,j,hij,e⟩ := h
  intro d
  specialize e d
  fin_cases i <;> fin_cases j <;>
    first
    | contradiction
    | exact Or.inl e
    | exact Or.inl e.symm
    | exact Or.inr (Or.inl e)
    | exact Or.inr (Or.inl e.symm)
    | exact Or.inr (Or.inr e)
    | exact Or.inr (Or.inr e.symm)

theorem no_fixed_pair {m : Table} (h : Reads true m) : ¬ FixedPair m := by
  intro hf
  have he := binary_unique h (fixed_binary hf)
  subst m
  exact (by unfold FixedPair; decide +kernel : ¬ FixedPair canonical) hf

/-- No single Boolean function of the interior seat works, even if the
marked observer remembers the entire seat while decoding. -/
theorem no_fixed_question {m : Table} (h : Reads true m)
    (question : Fin 3 → Bool) (encodeAnswer : Fin 12 → Bool → Color) :
    ¬ ∀ (d : Fin 12) (i : Fin 3), m (atSeat d i) = encodeAnswer d (question i) := by
  intro use
  have noninj : ¬ Function.Injective question := by
    intro hi
    have hh := Fintype.card_le_of_injective question hi
    simp at hh
  unfold Function.Injective at noninj
  push Not at noninj
  obtain ⟨i,j,e,hij⟩ := noninj
  apply no_fixed_pair h
  exact ⟨i,j,hij,fun d => by rw [use,use,e]⟩

end OneBit.Marked
