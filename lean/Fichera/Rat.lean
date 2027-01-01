import Init

/-!
# Constructive Exact Rationals, Ordered Fields, and Certified Bounds for `pi` and `exp(-x)`

Pure `import Init` formalization with zero `Classical.choice`, zero unproven axioms or sorry terms, and zero floats.
All concrete rational certificates reduce cleanly inside the Lean kernel via `decide`.
-/

namespace Fichera

/-- Unnormalized exact rational number `num / den` with strictly positive denominator. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

/-- Construct a rational number from an integer numerator and positive natural denominator. -/
def mk' (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q :=
  ⟨n, d, hd⟩

/-- Embed an integer as a rational number. -/
def ofInt (n : Int) : Q :=
  ⟨n, 1, Nat.zero_lt_one⟩

/-- Embed a natural number as a rational number. -/
def ofNat (n : Nat) : Q :=
  ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩

def zero : Q := ofInt 0
def one : Q := ofInt 1

/-- Value equivalence on unnormalized rationals. -/
def equiv (a b : Q) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

/-- Non-strict order on rationals. -/
def le (a b : Q) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

/-- Strict order on rationals. -/
def lt (a b : Q) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

instance instDecidableEquiv (a b : Q) : Decidable (equiv a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den))

instance instDecidableLe (a b : Q) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den))

instance instDecidableLt (a b : Q) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den))

/-- Exact rational addition. -/
def add (a b : Q) : Q :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational negation. -/
def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Exact rational subtraction. -/
def sub (a b : Q) : Q :=
  add a (neg b)

/-- Exact rational multiplication. -/
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational square. -/
def sq (a : Q) : Q :=
  mul a a

/-- Exact natural power of a rational number. -/
def pow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => mul a (pow a n)

theorem ofNat_den_pos (a : Q) : (0 : Int) < Int.ofNat a.den :=
  Int.ofNat_lt.mpr a.den_pos

theorem toNat_pos_of_pos {z : Int} (hz : (0 : Int) < z) : 0 < z.toNat := by
  cases z with
  | ofNat n =>
    simp only [Int.toNat]
    exact Int.ofNat_lt.mp hz
  | negSucc n =>
    have h1 : Int.negSucc n < (0 : Int) := Int.negSucc_lt_zero n
    exact False.elim (Int.lt_irrefl 0 (Int.lt_trans hz h1))

theorem ofNat_toNat_of_pos {z : Int} (hz : (0 : Int) < z) : Int.ofNat z.toNat = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    have h1 : Int.negSucc n < (0 : Int) := Int.negSucc_lt_zero n
    exact False.elim (Int.lt_irrefl 0 (Int.lt_trans hz h1))

/-- Exact rational reciprocal for strictly positive rationals. -/
def invPos (a : Q) (ha : (0 : Int) < a.num) : Q :=
  ⟨Int.ofNat a.den, a.num.toNat, toNat_pos_of_pos ha⟩

/-- Exact rational division by a strictly positive rational. -/
def divPos (a b : Q) (hb : (0 : Int) < b.num) : Q :=
  mul a (invPos b hb)

theorem nonneg_iff (a : Q) : le zero a ↔ (0 : Int) ≤ a.num := by
  unfold le zero ofInt
  change (0 : Int) * Int.ofNat a.den ≤ a.num * 1 ↔ (0 : Int) ≤ a.num
  rw [Int.zero_mul, Int.mul_one]

theorem pos_iff (a : Q) : lt zero a ↔ (0 : Int) < a.num := by
  unfold lt zero ofInt
  change (0 : Int) * Int.ofNat a.den < a.num * 1 ↔ (0 : Int) < a.num
  rw [Int.zero_mul, Int.mul_one]

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_of_lt {a b : Q} (h : lt a b) : le a b := Int.le_of_lt h

theorem equiv_refl (a : Q) : equiv a a := rfl

theorem equiv_symm {a b : Q} (h : equiv a b) : equiv b a := h.symm

theorem le_of_equiv {a b : Q} (h : equiv a b) : le a b := by
  unfold le
  rw [h]
  exact Int.le_refl _

private theorem int_le_of_mul_pos_right {x y c : Int} (hc : (0 : Int) < c)
    (h : x * c ≤ y * c) : x ≤ y := by
  if hlt : y < x then
    exact False.elim (Int.not_le.mpr (Int.mul_lt_mul_of_pos_right hlt hc) h)
  else
    exact Int.not_lt.mp hlt

private theorem int_lt_of_mul_pos_right {x y c : Int} (hc : (0 : Int) < c)
    (h : x * c < y * c) : x < y := by
  if hle : y ≤ x then
    exact False.elim (Int.not_le.mpr h (Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hc)))
  else
    exact Int.not_le.mp hle

private theorem int_eq_of_mul_pos_right {x y c : Int} (hc : (0 : Int) < c)
    (h : x * c = y * c) : x = y := by
  have h1 : x ≤ y := int_le_of_mul_pos_right hc (h ▸ Int.le_refl _)
  have h2 : y ≤ x := int_le_of_mul_pos_right hc (h.symm ▸ Int.le_refl _)
  exact Int.le_antisymm h1 h2

theorem equiv_trans {a b c : Q} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  apply int_eq_of_mul_pos_right (ofNat_den_pos b)
  calc
    a.num * Int.ofNat c.den * Int.ofNat b.den
      = a.num * Int.ofNat b.den * Int.ofNat c.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den), ← Int.mul_assoc]
    _ = b.num * Int.ofNat a.den * Int.ofNat c.den := by rw [hab]
    _ = b.num * Int.ofNat c.den * Int.ofNat a.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc]
    _ = c.num * Int.ofNat b.den * Int.ofNat a.den := by rw [hbc]
    _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  apply int_le_of_mul_pos_right (ofNat_den_pos b)
  have h1 : a.num * Int.ofNat b.den * Int.ofNat c.den ≤ b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (ofNat_den_pos c))
  have h2 : b.num * Int.ofNat c.den * Int.ofNat a.den ≤ c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (ofNat_den_pos a))
  have e1 : a.num * Int.ofNat c.den * Int.ofNat b.den = a.num * Int.ofNat b.den * Int.ofNat c.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
  have e2 : b.num * Int.ofNat a.den * Int.ofNat c.den = b.num * Int.ofNat c.den * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
  have e3 : c.num * Int.ofNat b.den * Int.ofNat a.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  rw [e1, ← e3]
  exact Int.le_trans h1 (e2 ▸ h2)

theorem lt_of_lt_of_le {a b c : Q} (hab : lt a b) (hbc : le b c) : lt a c := by
  unfold lt le at *
  apply int_lt_of_mul_pos_right (ofNat_den_pos b)
  have h1 : a.num * Int.ofNat b.den * Int.ofNat c.den < b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_lt_mul_of_pos_right hab (ofNat_den_pos c)
  have h2 : b.num * Int.ofNat c.den * Int.ofNat a.den ≤ c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (ofNat_den_pos a))
  have e1 : a.num * Int.ofNat c.den * Int.ofNat b.den = a.num * Int.ofNat b.den * Int.ofNat c.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
  have e2 : b.num * Int.ofNat a.den * Int.ofNat c.den = b.num * Int.ofNat c.den * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
  have e3 : c.num * Int.ofNat b.den * Int.ofNat a.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  rw [e1, ← e3]
  exact Int.lt_of_lt_of_le h1 (e2 ▸ h2)

theorem lt_of_le_of_lt {a b c : Q} (hab : le a b) (hbc : lt b c) : lt a c := by
  unfold lt le at *
  apply int_lt_of_mul_pos_right (ofNat_den_pos b)
  have h1 : a.num * Int.ofNat b.den * Int.ofNat c.den ≤ b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (ofNat_den_pos c))
  have h2 : b.num * Int.ofNat c.den * Int.ofNat a.den < c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_lt_mul_of_pos_right hbc (ofNat_den_pos a)
  have e1 : a.num * Int.ofNat c.den * Int.ofNat b.den = a.num * Int.ofNat b.den * Int.ofNat c.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
  have e2 : b.num * Int.ofNat a.den * Int.ofNat c.den = b.num * Int.ofNat c.den * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
  have e3 : c.num * Int.ofNat b.den * Int.ofNat a.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  rw [e1, ← e3]
  exact Int.lt_of_le_of_lt h1 (e2 ▸ h2)

theorem lt_trans {a b c : Q} (hab : lt a b) (hbc : lt b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem add_comm (a b : Q) : equiv (add a b) (add b a) := by
  unfold equiv add
  simp only
  rw [Int.add_comm, Nat.mul_comm a.den b.den]

theorem mul_comm (a b : Q) : equiv (mul a b) (mul b a) := by
  unfold equiv mul
  simp only
  rw [Int.mul_comm a.num b.num, Nat.mul_comm a.den b.den]

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) := by
  unfold le mul at *
  simp only at *
  have hc0 : (0 : Int) ≤ c.num := (nonneg_iff c).mp hc
  have hd0 : (0 : Int) ≤ Int.ofNat c.den := Int.le_of_lt (ofNat_den_pos c)
  have h1 : c.num * (a.num * Int.ofNat b.den) ≤ c.num * (b.num * Int.ofNat a.den) :=
    Int.mul_le_mul_of_nonneg_left hab hc0
  have h2 : c.num * (a.num * Int.ofNat b.den) * Int.ofNat c.den ≤
      c.num * (b.num * Int.ofNat a.den) * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right h1 hd0
  have hmul_ofNat : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  have eL : c.num * a.num * Int.ofNat (c.den * b.den) =
      c.num * (a.num * Int.ofNat b.den) * Int.ofNat c.den := by
    rw [hmul_ofNat, Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den)]
    simp only [Int.mul_assoc]
  have eR : c.num * b.num * Int.ofNat (c.den * a.den) =
      c.num * (b.num * Int.ofNat a.den) * Int.ofNat c.den := by
    rw [hmul_ofNat, Int.mul_comm (Int.ofNat c.den) (Int.ofNat a.den)]
    simp only [Int.mul_assoc]
  rw [eL, eR]
  exact h2

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  have h1 : le (mul a c) (mul c a) := le_of_equiv (mul_comm a c)
  have h2 : le (mul c a) (mul c b) := mul_le_mul_of_nonneg_left hab hc
  have h3 : le (mul c b) (mul b c) := le_of_equiv (mul_comm c b)
  exact le_trans h1 (le_trans h2 h3)

theorem mul_le_mul_of_nonneg {a b c d : Q} (hab : le a b) (hcd : le c d)
    (hc : le zero c) (hb : le zero b) : le (mul a c) (mul b d) :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

theorem sq_le_sq_of_nonneg {a b : Q} (ha : le zero a) (hab : le a b) :
    le (sq a) (sq b) :=
  mul_le_mul_of_nonneg hab hab ha (le_trans ha hab)

end Q

/--
Constructive abstract ordered field structure over a carrier type `R`.
Holds for the real numbers `R` without requiring `Classical.choice` or any axioms.
-/
structure OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_of_lt : ∀ {a b}, lt a b → le a b
  lt_of_lt_of_le : ∀ {a b c}, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ {a b c}, le a b → lt b c → lt a c
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  add_lt_add_left : ∀ {a b}, lt a b → ∀ c, lt (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  inv_pos : ∀ {a}, lt zero a → lt zero (inv a)
  sq_nonneg : ∀ a, le zero (mul a a)

namespace OrderedField

variable {R : Type} (F : OrderedField R)

/-- Division in an ordered field: `a / b := a * inv b`. -/
def div (a b : R) : R := F.mul a (F.inv b)

/-- Square in an ordered field. -/
def sq (a : R) : R := F.mul a a

/-- Natural power in an ordered field. -/
def pow (a : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul a (pow a n)

/-- Natural number embedding into an ordered field. -/
def embedNat : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (embedNat n) F.one

/-- Integer embedding into an ordered field. -/
def embedInt : Int → R
  | Int.ofNat n => F.embedNat n
  | Int.negSucc n => F.neg (F.embedNat (n + 1))

/-- Exact rational embedding into an ordered field. -/
def embedQ (q : Q) : R :=
  F.div (F.embedInt q.num) (F.embedNat q.den)

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem neg_add_cancel (a : R) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg_cancel]

theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : F.add c a = F.add c b) : a = b := by
  have h1 := congrArg (F.add (F.neg c)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.add_zero, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_unique {a b : R} (h : F.add a b = F.zero) : b = F.neg a := by
  apply F.add_left_cancel (c := a)
  rw [h, F.add_neg_cancel]

theorem neg_neg (a : R) : F.neg (F.neg a) = a :=
  (F.neg_unique (F.neg_add_cancel a)).symm

theorem neg_zero : F.neg F.zero = F.zero :=
  (F.neg_unique (F.zero_add F.zero)).symm

theorem neg_add (a b : R) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm
  apply F.neg_unique
  calc
    F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add a (F.add b (F.add (F.neg a) (F.neg b))) := F.add_assoc _ _ _
    _ = F.add a (F.add (F.neg a) (F.add b (F.neg b))) := by
        rw [← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a), F.add_assoc]
    _ = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := (F.add_assoc _ _ _).symm
    _ = F.add F.zero F.zero := by rw [F.add_neg_cancel, F.add_neg_cancel]
    _ = F.zero := F.zero_add F.zero

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.neg_unique
  rw [← F.left_distrib, F.add_neg_cancel, F.mul_zero]

theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : R) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [F.neg_mul, F.mul_neg, F.neg_neg]

theorem sub_self (a : R) : F.sub a a = F.zero := by
  rw [F.sub_eq_add_neg, F.add_neg_cancel]

theorem sub_add_cancel (a b : R) : F.add (F.sub a b) b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.neg_add_cancel, F.add_zero]

theorem add_sub_cancel (a b : R) : F.sub (F.add a b) b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.add_neg_cancel, F.add_zero]

theorem mul_sub (a b c : R) : F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  rw [F.sub_eq_add_neg, F.left_distrib, F.mul_neg, F.sub_eq_add_neg]

theorem sub_mul (a b c : R) : F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_sub, F.mul_comm c a, F.mul_comm c b]

theorem inv_mul_cancel {a : R} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem inv_unique {a b : R} (ha : a ≠ F.zero) (h : F.mul a b = F.one) : b = F.inv a := by
  calc
    b = F.mul F.one b := (F.one_mul b).symm
    _ = F.mul (F.mul (F.inv a) a) b := by rw [F.inv_mul_cancel ha]
    _ = F.mul (F.inv a) (F.mul a b) := F.mul_assoc _ _ _
    _ = F.mul (F.inv a) F.one := by rw [h]
    _ = F.inv a := F.mul_one _

theorem inv_one : F.inv F.one = F.one := by
  have h1 : F.one ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ F.zero_lt_one)
  exact (F.inv_unique h1 (F.one_mul F.one)).symm

theorem inv_mul {a b : R} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  have hab : F.mul a b ≠ F.zero := by
    intro h
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, F.inv_mul_cancel ha, F.one_mul, F.mul_zero] at h1
    exact hb h1
  symm
  apply F.inv_unique hab
  calc
    F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b))
      = F.mul a (F.mul b (F.mul (F.inv a) (F.inv b))) := F.mul_assoc _ _ _
    _ = F.mul a (F.mul (F.inv a) (F.mul b (F.inv b))) := by
        rw [← F.mul_assoc b (F.inv a), F.mul_comm b (F.inv a), F.mul_assoc]
    _ = F.mul (F.mul a (F.inv a)) (F.mul b (F.inv b)) := (F.mul_assoc _ _ _).symm
    _ = F.mul F.one F.one := by rw [F.mul_inv_cancel a ha, F.mul_inv_cancel b hb]
    _ = F.one := F.one_mul F.one

theorem inv_inv {a : R} (ha : a ≠ F.zero) : F.inv (F.inv a) = a := by
  have hia : F.inv a ≠ F.zero := by
    intro h
    have h1 := F.mul_inv_cancel a ha
    rw [h, F.mul_zero] at h1
    exact F.lt_irrefl F.zero (h1 ▸ F.zero_lt_one)
  exact (F.inv_unique hia (F.inv_mul_cancel ha)).symm

theorem ne_zero_of_pos {a : R} (ha : F.lt F.zero a) : a ≠ F.zero := by
  intro h
  rw [h] at ha
  exact F.lt_irrefl F.zero ha

/-- Constructive zero-dichotomy from `lt_trichotomy` (zero `Classical.choice`). -/
theorem eq_zero_or_ne_zero (a : R) : a = F.zero ∨ a ≠ F.zero := by
  rcases F.lt_trichotomy a F.zero with hlt | heq | hgt
  · exact Or.inr (fun h => F.lt_irrefl F.zero (h ▸ hlt))
  · exact Or.inl heq
  · exact Or.inr (F.ne_zero_of_pos hgt)

/-- Difference of squares identity `y^2 - x^2 = (y - x) * (y + x)`. -/
theorem sq_sub_sq (y x : R) : F.sub (F.sq y) (F.sq x) = F.mul (F.sub y x) (F.add y x) := by
  unfold sq
  rw [F.sub_mul, F.left_distrib, F.left_distrib, F.mul_comm x y]
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.neg_add]
  let a := F.mul y y
  let b := F.mul y x
  let c := F.neg (F.mul x x)
  change F.add a c = F.add (F.add a b) (F.add (F.neg b) c)
  rw [F.add_assoc a b, ← F.add_assoc b (F.neg b) c, F.add_neg_cancel, F.zero_add]

theorem lt_trans {a b c : R} (hab : F.lt a b) (hbc : F.lt b c) : F.lt a c :=
  F.lt_of_lt_of_le hab (F.le_of_lt hbc)

theorem add_le_add_right {a b : R} (h : F.le a b) (c : R) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left h c

theorem add_lt_add_right {a b : R} (h : F.lt a b) (c : R) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left h c

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans (F.add_le_add_right h1 c) (F.add_le_add_left h2 b)

theorem add_lt_add_of_le_of_lt {a b c d : R} (h1 : F.le a b) (h2 : F.lt c d) :
    F.lt (F.add a c) (F.add b d) :=
  F.lt_of_le_of_lt (F.add_le_add_right h1 c) (F.add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : R} (h1 : F.lt a b) (h2 : F.le c d) :
    F.lt (F.add a c) (F.add b d) :=
  F.lt_of_lt_of_le (F.add_lt_add_right h1 c) (F.add_le_add_left h2 b)

theorem sub_nonneg_of_le {a b : R} (h : F.le a b) : F.le F.zero (F.sub b a) := by
  have h1 := F.add_le_add_right h (F.neg a)
  rw [F.add_neg_cancel, ← F.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (F.sub b a)) : F.le a b := by
  have h1 := F.add_le_add_right h a
  rw [F.zero_add, F.sub_add_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : R} (h : F.lt a b) : F.lt F.zero (F.sub b a) := by
  have h1 := F.add_lt_add_right h (F.neg a)
  rw [F.add_neg_cancel, ← F.sub_eq_add_neg] at h1
  exact h1

theorem lt_of_sub_pos {a b : R} (h : F.lt F.zero (F.sub b a)) : F.lt a b := by
  have h1 := F.add_lt_add_right h a
  rw [F.zero_add, F.sub_add_cancel] at h1
  exact h1

theorem neg_le_neg {a b : R} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  apply F.le_of_sub_nonneg
  rw [F.sub_eq_add_neg, F.neg_neg, F.add_comm, ← F.sub_eq_add_neg]
  exact F.sub_nonneg_of_le h

theorem neg_lt_neg {a b : R} (h : F.lt a b) : F.lt (F.neg b) (F.neg a) := by
  apply F.lt_of_sub_pos
  rw [F.sub_eq_add_neg, F.neg_neg, F.add_comm, ← F.sub_eq_add_neg]
  exact F.sub_pos_of_lt h

theorem sub_le_sub {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.sub a d) (F.sub b c) := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg]
  exact F.add_le_add h1 (F.neg_le_neg h2)

theorem mul_le_mul_of_nonneg_left {a b c : R} (hab : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  apply F.le_of_sub_nonneg
  rw [← F.mul_sub]
  exact F.mul_nonneg hc (F.sub_nonneg_of_le hab)

theorem mul_le_mul_of_nonneg_right {a b c : R} (hab : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_le_mul_of_nonneg_left hab hc

theorem mul_lt_mul_of_pos_left {a b c : R} (hab : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul c a) (F.mul c b) := by
  apply F.lt_of_sub_pos
  rw [← F.mul_sub]
  exact F.mul_pos hc (F.sub_pos_of_lt hab)

theorem mul_lt_mul_of_pos_right {a b c : R} (hab : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_lt_mul_of_pos_left hab hc

theorem mul_le_mul {a b c d : R} (hab : F.le a b) (hcd : F.le c d)
    (hc : F.le F.zero c) (hb : F.le F.zero b) :
    F.le (F.mul a c) (F.mul b d) :=
  F.le_trans (F.mul_le_mul_of_nonneg_right hab hc) (F.mul_le_mul_of_nonneg_left hcd hb)

theorem sq_le_sq_of_nonneg {a b : R} (ha : F.le F.zero a) (hab : F.le a b) :
    F.le (F.sq a) (F.sq b) :=
  F.mul_le_mul hab hab ha (F.le_trans ha hab)

theorem le_of_mul_le_mul_of_pos_right {a b c : R} (hc : F.lt F.zero c)
    (h : F.le (F.mul a c) (F.mul b c)) : F.le a b := by
  have h1 := F.mul_le_mul_of_nonneg_right h (F.le_of_lt (F.inv_pos hc))
  rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel c (F.ne_zero_of_pos hc),
      F.mul_one, F.mul_one] at h1
  exact h1

theorem lt_of_mul_lt_mul_of_pos_right {a b c : R} (hc : F.lt F.zero c)
    (h : F.lt (F.mul a c) (F.mul b c)) : F.lt a b := by
  have h1 := F.mul_lt_mul_of_pos_right h (F.inv_pos hc)
  rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel c (F.ne_zero_of_pos hc),
      F.mul_one, F.mul_one] at h1
  exact h1

theorem inv_le_inv_of_pos {a b : R} (ha : F.lt F.zero a) (hab : F.le a b) :
    F.le (F.inv b) (F.inv a) := by
  have hb : F.lt F.zero b := F.lt_of_lt_of_le ha hab
  have h1 : F.le (F.mul (F.inv b) a) (F.mul (F.inv b) b) :=
    F.mul_le_mul_of_nonneg_left hab (F.le_of_lt (F.inv_pos hb))
  rw [F.inv_mul_cancel (F.ne_zero_of_pos hb)] at h1
  have h2 := F.mul_le_mul_of_nonneg_right h1 (F.le_of_lt (F.inv_pos ha))
  rw [F.mul_assoc, F.mul_inv_cancel a (F.ne_zero_of_pos ha), F.mul_one, F.one_mul] at h2
  exact h2

theorem div_le_div_of_pos_right {a b c : R} (hab : F.le a b) (hc : F.lt F.zero c) :
    F.le (F.div a c) (F.div b c) :=
  F.mul_le_mul_of_nonneg_right hab (F.le_of_lt (F.inv_pos hc))

theorem div_le_div_of_nonneg_left {a b c : R} (ha : F.le F.zero a) (hb : F.lt F.zero b)
    (hbc : F.le b c) : F.le (F.div a c) (F.div a b) :=
  F.mul_le_mul_of_nonneg_left (F.inv_le_inv_of_pos hb hbc) ha

theorem div_le_of_le_mul {a b c : R} (hb : F.lt F.zero b) (h : F.le a (F.mul c b)) :
    F.le (F.div a b) c := by
  have h1 := F.mul_le_mul_of_nonneg_right h (F.le_of_lt (F.inv_pos hb))
  rw [F.mul_assoc, F.mul_inv_cancel b (F.ne_zero_of_pos hb), F.mul_one] at h1
  exact h1

theorem le_div_of_mul_le {a b c : R} (hc : F.lt F.zero c) (h : F.le (F.mul a c) b) :
    F.le a (F.div b c) := by
  have h1 := F.mul_le_mul_of_nonneg_right h (F.le_of_lt (F.inv_pos hc))
  rw [F.mul_assoc, F.mul_inv_cancel c (F.ne_zero_of_pos hc), F.mul_one] at h1
  exact h1

theorem div_lt_of_lt_mul {a b c : R} (hb : F.lt F.zero b) (h : F.lt a (F.mul c b)) :
    F.lt (F.div a b) c := by
  have h1 := F.mul_lt_mul_of_pos_right h (F.inv_pos hb)
  rw [F.mul_assoc, F.mul_inv_cancel b (F.ne_zero_of_pos hb), F.mul_one] at h1
  exact h1

theorem lt_div_of_mul_lt {a b c : R} (hc : F.lt F.zero c) (h : F.lt (F.mul a c) b) :
    F.lt a (F.div b c) := by
  have h1 := F.mul_lt_mul_of_pos_right h (F.inv_pos hc)
  rw [F.mul_assoc, F.mul_inv_cancel c (F.ne_zero_of_pos hc), F.mul_one] at h1
  exact h1

theorem div_lt_div_of_pos_right {a b c : R} (hab : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.div a c) (F.div b c) :=
  F.mul_lt_mul_of_pos_right hab (F.inv_pos hc)

theorem le_of_sq_le_sq_of_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b)
    (h : F.le (F.sq a) (F.sq b)) : F.le a b := by
  rcases F.lt_trichotomy F.zero a with ha_pos | ha_eq | ha_neg
  · have hsum_pos : F.lt F.zero (F.add b a) := by
      have h1 := F.add_lt_add_of_le_of_lt hb ha_pos
      rw [F.zero_add] at h1
      exact h1
    have hd := F.sub_nonneg_of_le h
    rw [F.sq_sub_sq b a] at hd
    have hsub : F.le F.zero (F.sub b a) := by
      apply F.le_of_mul_le_mul_of_pos_right hsum_pos
      rw [F.zero_mul]; exact hd
    exact F.le_of_sub_nonneg hsub
  · rw [← ha_eq]; exact hb
  · exact False.elim (F.lt_irrefl a (F.lt_of_lt_of_le ha_neg ha))

theorem lt_of_sq_lt_sq_of_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b)
    (h : F.lt (F.sq a) (F.sq b)) : F.lt a b := by
  rcases F.lt_trichotomy F.zero b with hb_pos | hb_eq | hb_neg
  · have hsum_pos : F.lt F.zero (F.add b a) := by
      have h1 := F.add_lt_add_of_lt_of_le hb_pos ha
      rw [F.zero_add] at h1
      exact h1
    have hd := F.sub_pos_of_lt h
    rw [F.sq_sub_sq b a] at hd
    have hsub : F.lt F.zero (F.sub b a) := by
      apply F.lt_of_mul_lt_mul_of_pos_right hsum_pos
      rw [F.zero_mul]; exact hd
    exact F.lt_of_sub_pos hsub
  · rw [← hb_eq] at h
    unfold sq at h
    rw [F.mul_zero] at h
    exact False.elim (F.lt_irrefl F.zero (F.lt_of_le_of_lt (F.sq_nonneg a) h))
  · exact False.elim (F.lt_irrefl b (F.lt_of_lt_of_le hb_neg hb))

theorem div_mul_cancel {a b : R} (hb : b ≠ F.zero) : F.mul (F.div a b) b = a := by
  unfold div
  rw [F.mul_assoc, F.inv_mul_cancel hb, F.mul_one]

theorem div_add_div {a b c d : R} (hb : b ≠ F.zero) (hd : d ≠ F.zero) :
    F.add (F.div a b) (F.div c d) = F.div (F.add (F.mul a d) (F.mul c b)) (F.mul b d) := by
  unfold div
  rw [F.inv_mul hb hd, F.right_distrib]
  have e1 : F.mul (F.mul a d) (F.mul (F.inv b) (F.inv d)) = F.mul a (F.inv b) := by
    calc
      F.mul (F.mul a d) (F.mul (F.inv b) (F.inv d))
        = F.mul a (F.mul d (F.mul (F.inv b) (F.inv d))) := F.mul_assoc _ _ _
      _ = F.mul a (F.mul (F.inv b) (F.mul d (F.inv d))) := by
          rw [← F.mul_assoc d (F.inv b), F.mul_comm d (F.inv b), F.mul_assoc]
      _ = F.mul a (F.mul (F.inv b) F.one) := by rw [F.mul_inv_cancel d hd]
      _ = F.mul a (F.inv b) := by rw [F.mul_one]
  have e2 : F.mul (F.mul c b) (F.mul (F.inv b) (F.inv d)) = F.mul c (F.inv d) := by
    calc
      F.mul (F.mul c b) (F.mul (F.inv b) (F.inv d))
        = F.mul c (F.mul b (F.mul (F.inv b) (F.inv d))) := F.mul_assoc _ _ _
      _ = F.mul c (F.mul (F.mul b (F.inv b)) (F.inv d)) := by rw [← F.mul_assoc b (F.inv b)]
      _ = F.mul c (F.mul F.one (F.inv d)) := by rw [F.mul_inv_cancel b hb]
      _ = F.mul c (F.inv d) := by rw [F.one_mul]
  rw [e1, e2]

theorem div_mul_div {a b c d : R} (hb : b ≠ F.zero) (hd : d ≠ F.zero) :
    F.mul (F.div a b) (F.div c d) = F.div (F.mul a c) (F.mul b d) := by
  unfold div
  rw [F.inv_mul hb hd]
  calc
    F.mul (F.mul a (F.inv b)) (F.mul c (F.inv d))
      = F.mul a (F.mul (F.inv b) (F.mul c (F.inv d))) := F.mul_assoc _ _ _
    _ = F.mul a (F.mul c (F.mul (F.inv b) (F.inv d))) := by
        rw [← F.mul_assoc (F.inv b) c, F.mul_comm (F.inv b) c, F.mul_assoc]
    _ = F.mul (F.mul a c) (F.mul (F.inv b) (F.inv d)) := (F.mul_assoc _ _ _).symm

-- Embedding homomorphisms from Nat, Int, Q into any OrderedField R

theorem embedNat_zero : F.embedNat 0 = F.zero := rfl

theorem embedNat_one : F.embedNat 1 = F.one := F.zero_add F.one

theorem embedNat_add (m n : Nat) :
    F.embedNat (m + n) = F.add (F.embedNat m) (F.embedNat n) := by
  induction n with
  | zero => simp [embedNat, F.add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    change F.add (F.embedNat (m + n)) F.one = F.add (F.embedNat m) (F.add (F.embedNat n) F.one)
    rw [ih, F.add_assoc]

theorem embedNat_mul (m n : Nat) :
    F.embedNat (m * n) = F.mul (F.embedNat m) (F.embedNat n) := by
  induction n with
  | zero => simp [embedNat, F.mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, F.embedNat_add, ih]
    change F.add (F.mul (F.embedNat m) (F.embedNat n)) (F.embedNat m) =
      F.mul (F.embedNat m) (F.add (F.embedNat n) F.one)
    rw [F.left_distrib, F.mul_one]

theorem embedNat_nonneg (n : Nat) : F.le F.zero (F.embedNat n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    change F.le F.zero (F.add (F.embedNat n) F.one)
    have h1 := F.add_le_add ih (F.le_of_lt F.zero_lt_one)
    rw [F.zero_add] at h1
    exact h1

theorem embedNat_pos {n : Nat} (hn : 0 < n) : F.lt F.zero (F.embedNat n) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
    change F.lt F.zero (F.add (F.embedNat k) F.one)
    have h1 := F.add_lt_add_of_le_of_lt (F.embedNat_nonneg k) F.zero_lt_one
    rw [F.zero_add] at h1
    exact h1

theorem embedNat_ne_zero {n : Nat} (hn : 0 < n) : F.embedNat n ≠ F.zero :=
  F.ne_zero_of_pos (F.embedNat_pos hn)

theorem embedInt_ofNat (n : Nat) : F.embedInt (Int.ofNat n) = F.embedNat n := rfl

theorem embedInt_neg (z : Int) : F.embedInt (-z) = F.neg (F.embedInt z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact F.neg_zero.symm
    | succ k => rfl
  | negSucc n =>
    change F.embedNat (n + 1) = F.neg (F.neg (F.embedNat (n + 1)))
    exact (F.neg_neg _).symm

private theorem embedNat_sub_cancel (m n : Nat) :
    F.add (F.embedInt (Int.subNatNat m n)) (F.embedNat n) = F.embedNat m := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    have hle : n ≤ m := Nat.sub_eq_zero_iff_le.mp h
    change F.add (F.embedNat (m - n)) (F.embedNat n) = F.embedNat m
    rw [← F.embedNat_add, Nat.sub_add_cancel hle]
  | succ k =>
    have hlt : m < n := Nat.lt_of_sub_eq_succ h
    have hkn : m + (k + 1) = n := by
      have := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
      rw [h] at this
      exact this
    change F.add (F.neg (F.embedNat (k + 1))) (F.embedNat n) = F.embedNat m
    rw [← hkn]
    rw [F.embedNat_add m (k + 1), F.add_comm (F.embedNat m), ← F.add_assoc,
        F.neg_add_cancel, F.zero_add]

theorem embedInt_subNatNat (m n : Nat) :
    F.embedInt (Int.subNatNat m n) = F.sub (F.embedNat m) (F.embedNat n) := by
  have h := F.embedNat_sub_cancel m n
  have h2 := congrArg (fun x => F.sub x (F.embedNat n)) h
  rw [F.add_sub_cancel] at h2
  exact h2

theorem embedInt_add (a b : Int) :
    F.embedInt (a + b) = F.add (F.embedInt a) (F.embedInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change F.embedNat (m + n) = F.add (F.embedNat m) (F.embedNat n)
      exact F.embedNat_add m n
    | negSucc n =>
      change F.embedInt (Int.subNatNat m (n + 1)) = F.add (F.embedNat m) (F.neg (F.embedNat (n + 1)))
      rw [F.embedInt_subNatNat, F.sub_eq_add_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      change F.embedInt (Int.subNatNat n (m + 1)) = F.add (F.neg (F.embedNat (m + 1))) (F.embedNat n)
      rw [F.embedInt_subNatNat, F.sub_eq_add_neg, F.add_comm]
    | negSucc n =>
      change F.neg (F.embedNat ((m + n + 1) + 1)) =
        F.add (F.neg (F.embedNat (m + 1))) (F.neg (F.embedNat (n + 1)))
      have heq : (m + n + 1) + 1 = (m + 1) + (n + 1) := by
        rw [Nat.add_assoc m n 1, Nat.add_comm n 1, ← Nat.add_assoc m 1 n, Nat.add_assoc (m + 1) n 1]
        rw [Nat.add_comm 1 n]
      rw [heq, F.embedNat_add, F.neg_add]

theorem embedInt_sub (a b : Int) :
    F.embedInt (a - b) = F.sub (F.embedInt a) (F.embedInt b) := by
  change F.embedInt (a + -b) = F.sub (F.embedInt a) (F.embedInt b)
  rw [F.embedInt_add, F.embedInt_neg, F.sub_eq_add_neg]

theorem embedInt_mul (a b : Int) :
    F.embedInt (a * b) = F.mul (F.embedInt a) (F.embedInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change F.embedNat (m * n) = F.mul (F.embedNat m) (F.embedNat n)
      exact F.embedNat_mul m n
    | negSucc n =>
      change F.embedInt (Int.negOfNat (m * (n + 1))) =
        F.mul (F.embedNat m) (F.neg (F.embedNat (n + 1)))
      rw [F.mul_neg, ← F.embedNat_mul]
      cases h : m * (n + 1) with
      | zero =>
        change F.embedNat 0 = F.neg (F.embedNat 0)
        exact F.neg_zero.symm
      | succ k => rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      change F.embedInt (Int.negOfNat ((m + 1) * n)) =
        F.mul (F.neg (F.embedNat (m + 1))) (F.embedNat n)
      rw [F.neg_mul, ← F.embedNat_mul]
      cases h : (m + 1) * n with
      | zero =>
        change F.embedNat 0 = F.neg (F.embedNat 0)
        exact F.neg_zero.symm
      | succ k => rfl
    | negSucc n =>
      change F.embedNat ((m + 1) * (n + 1)) =
        F.mul (F.neg (F.embedNat (m + 1))) (F.neg (F.embedNat (n + 1)))
      rw [F.neg_mul_neg, ← F.embedNat_mul]

theorem embedInt_nonneg {z : Int} (hz : (0 : Int) ≤ z) : F.le F.zero (F.embedInt z) := by
  cases z with
  | ofNat n => exact F.embedNat_nonneg n
  | negSucc n =>
    have h1 : Int.negSucc n < (0 : Int) := Int.negSucc_lt_zero n
    exact False.elim (Int.not_le.mpr h1 hz)

theorem embedInt_pos {z : Int} (hz : (0 : Int) < z) : F.lt F.zero (F.embedInt z) := by
  cases z with
  | ofNat n => exact F.embedNat_pos (Int.ofNat_lt.mp hz)
  | negSucc n =>
    have h1 : Int.negSucc n < (0 : Int) := Int.negSucc_lt_zero n
    exact False.elim (Int.lt_irrefl 0 (Int.lt_trans hz h1))

theorem embedInt_le_mono {a b : Int} (h : a ≤ b) : F.le (F.embedInt a) (F.embedInt b) := by
  apply F.le_of_sub_nonneg
  rw [← F.embedInt_sub]
  exact F.embedInt_nonneg (Int.sub_nonneg.mpr h)

theorem embedInt_lt_mono {a b : Int} (h : a < b) : F.lt (F.embedInt a) (F.embedInt b) := by
  apply F.lt_of_sub_pos
  rw [← F.embedInt_sub]
  exact F.embedInt_pos (Int.sub_pos.mpr h)

theorem embedQ_zero : F.embedQ Q.zero = F.zero := by
  unfold embedQ Q.zero Q.ofInt div
  rw [F.embedNat_one, F.inv_one, F.mul_one]
  rfl

theorem embedQ_one : F.embedQ Q.one = F.one := by
  unfold embedQ Q.one Q.ofInt div
  rw [F.embedNat_one, F.inv_one, F.mul_one]
  exact F.embedNat_one

theorem embedQ_ofInt (n : Int) : F.embedQ (Q.ofInt n) = F.embedInt n := by
  unfold embedQ Q.ofInt div
  rw [F.embedNat_one, F.inv_one, F.mul_one]

theorem embedQ_ofNat (n : Nat) : F.embedQ (Q.ofNat n) = F.embedNat n := by
  unfold embedQ Q.ofNat div
  rw [F.embedNat_one, F.inv_one, F.mul_one]
  rfl

theorem embedQ_add (a b : Q) :
    F.embedQ (Q.add a b) = F.add (F.embedQ a) (F.embedQ b) := by
  unfold embedQ Q.add
  have ha : F.embedNat a.den ≠ F.zero := F.embedNat_ne_zero a.den_pos
  have hb : F.embedNat b.den ≠ F.zero := F.embedNat_ne_zero b.den_pos
  rw [F.div_add_div ha hb, F.embedInt_add, F.embedInt_mul, F.embedInt_mul,
      F.embedNat_mul, F.embedInt_ofNat, F.embedInt_ofNat]

theorem embedQ_neg (a : Q) : F.embedQ (Q.neg a) = F.neg (F.embedQ a) := by
  unfold embedQ Q.neg div
  rw [F.embedInt_neg, F.neg_mul]

theorem embedQ_sub (a b : Q) :
    F.embedQ (Q.sub a b) = F.sub (F.embedQ a) (F.embedQ b) := by
  unfold Q.sub
  rw [F.embedQ_add, F.embedQ_neg, F.sub_eq_add_neg]

theorem embedQ_mul (a b : Q) :
    F.embedQ (Q.mul a b) = F.mul (F.embedQ a) (F.embedQ b) := by
  unfold embedQ Q.mul
  have ha : F.embedNat a.den ≠ F.zero := F.embedNat_ne_zero a.den_pos
  have hb : F.embedNat b.den ≠ F.zero := F.embedNat_ne_zero b.den_pos
  rw [F.div_mul_div ha hb, F.embedInt_mul, F.embedNat_mul]

theorem embedQ_sq (a : Q) : F.embedQ (Q.sq a) = F.sq (F.embedQ a) :=
  F.embedQ_mul a a

theorem embedQ_invPos (a : Q) (ha : (0 : Int) < a.num) :
    F.embedQ (Q.invPos a ha) = F.inv (F.embedQ a) := by
  unfold embedQ Q.invPos div
  have hnum : F.embedInt a.num ≠ F.zero := F.ne_zero_of_pos (F.embedInt_pos ha)
  have hden : F.embedNat a.den ≠ F.zero := F.embedNat_ne_zero a.den_pos
  have htoNat : F.embedNat a.num.toNat = F.embedInt a.num := by
    rw [← F.embedInt_ofNat, Q.ofNat_toNat_of_pos ha]
  rw [htoNat, F.embedInt_ofNat]
  rw [F.inv_mul hnum (by
    intro h
    have h1 := F.mul_inv_cancel (F.embedNat a.den) hden
    rw [h, F.mul_zero] at h1
    exact F.lt_irrefl F.zero (h1 ▸ F.zero_lt_one))]
  rw [F.inv_inv hden, F.mul_comm]

theorem embedQ_divPos (a b : Q) (hb : (0 : Int) < b.num) :
    F.embedQ (Q.divPos a b hb) = F.div (F.embedQ a) (F.embedQ b) := by
  unfold Q.divPos div
  rw [F.embedQ_mul, F.embedQ_invPos b hb]

theorem embedQ_le_mono {a b : Q} (h : Q.le a b) : F.le (F.embedQ a) (F.embedQ b) := by
  have hda : F.lt F.zero (F.embedNat a.den) := F.embedNat_pos a.den_pos
  have hdb : F.lt F.zero (F.embedNat b.den) := F.embedNat_pos b.den_pos
  have hmul_pos : F.lt F.zero (F.mul (F.embedNat a.den) (F.embedNat b.den)) :=
    F.mul_pos hda hdb
  apply F.le_of_mul_le_mul_of_pos_right hmul_pos
  have hL : F.mul (F.embedQ a) (F.mul (F.embedNat a.den) (F.embedNat b.den)) =
      F.embedInt (a.num * Int.ofNat b.den) := by
    unfold embedQ
    rw [← F.mul_assoc, F.div_mul_cancel (F.ne_zero_of_pos hda),
        F.embedInt_mul, F.embedInt_ofNat]
  have hR : F.mul (F.embedQ b) (F.mul (F.embedNat a.den) (F.embedNat b.den)) =
      F.embedInt (b.num * Int.ofNat a.den) := by
    unfold embedQ
    rw [F.mul_comm (F.embedNat a.den), ← F.mul_assoc,
        F.div_mul_cancel (F.ne_zero_of_pos hdb),
        F.embedInt_mul, F.embedInt_ofNat]
  rw [hL, hR]
  exact F.embedInt_le_mono h

theorem embedQ_lt_mono {a b : Q} (h : Q.lt a b) : F.lt (F.embedQ a) (F.embedQ b) := by
  have hda : F.lt F.zero (F.embedNat a.den) := F.embedNat_pos a.den_pos
  have hdb : F.lt F.zero (F.embedNat b.den) := F.embedNat_pos b.den_pos
  have hmul_pos : F.lt F.zero (F.mul (F.embedNat a.den) (F.embedNat b.den)) :=
    F.mul_pos hda hdb
  apply F.lt_of_mul_lt_mul_of_pos_right hmul_pos
  have hL : F.mul (F.embedQ a) (F.mul (F.embedNat a.den) (F.embedNat b.den)) =
      F.embedInt (a.num * Int.ofNat b.den) := by
    unfold embedQ
    rw [← F.mul_assoc, F.div_mul_cancel (F.ne_zero_of_pos hda),
        F.embedInt_mul, F.embedInt_ofNat]
  have hR : F.mul (F.embedQ b) (F.mul (F.embedNat a.den) (F.embedNat b.den)) =
      F.embedInt (b.num * Int.ofNat a.den) := by
    unfold embedQ
    rw [F.mul_comm (F.embedNat a.den), ← F.mul_assoc,
        F.div_mul_cancel (F.ne_zero_of_pos hdb),
        F.embedInt_mul, F.embedInt_ofNat]
  rw [hL, hR]
  exact F.embedInt_lt_mono h

theorem embedQ_equiv {a b : Q} (h : Q.equiv a b) : F.embedQ a = F.embedQ b :=
  F.le_antisymm (F.embedQ_le_mono (Q.le_of_equiv h)) (F.embedQ_le_mono (Q.le_of_equiv h.symm))

/-- 8th-power upper bound via 3 intermediate squarings (keeps rational denominators small). -/
theorem pow8_le_of_chain {e s1 s2 s4 u : R}
    (he0 : F.le F.zero e) (h1 : F.le e s1)
    (h2 : F.le (F.sq s1) s2) (h4 : F.le (F.sq s2) s4) (h8 : F.le (F.sq s4) u) :
    F.le (F.sq (F.sq (F.sq e))) u := by
  have hs1 : F.le F.zero s1 := F.le_trans he0 h1
  have hsq1 : F.le (F.sq e) s2 := F.le_trans (F.sq_le_sq_of_nonneg he0 h1) h2
  have hs2 : F.le F.zero (F.sq e) := F.sq_nonneg e
  have hsq2 : F.le (F.sq (F.sq e)) s4 := F.le_trans (F.sq_le_sq_of_nonneg hs2 hsq1) h4
  have hs4 : F.le F.zero (F.sq (F.sq e)) := F.sq_nonneg (F.sq e)
  exact F.le_trans (F.sq_le_sq_of_nonneg hs4 hsq2) h8

/-- 8th-power lower bound via 3 intermediate squarings. -/
theorem le_pow8_of_chain {e s1 s2 s4 l : R}
    (hs10 : F.le F.zero s1) (h1 : F.le s1 e)
    (h2 : F.le s2 (F.sq s1)) (h4 : F.le s4 (F.sq s2)) (h8 : F.le l (F.sq s4))
    (hs20 : F.le F.zero s2) (hs40 : F.le F.zero s4) :
    F.le l (F.sq (F.sq (F.sq e))) := by
  have hsq1 : F.le s2 (F.sq e) := F.le_trans h2 (F.sq_le_sq_of_nonneg hs10 h1)
  have hsq2 : F.le s4 (F.sq (F.sq e)) := F.le_trans h4 (F.sq_le_sq_of_nonneg hs20 hsq1)
  exact F.le_trans h8 (F.sq_le_sq_of_nonneg hs40 hsq2)

/-- 16th-power upper bound via 4 intermediate squarings (keeps rational denominators small). -/
theorem pow16_le_of_chain {e s1 s2 s4 s8 u : R}
    (he0 : F.le F.zero e) (h1 : F.le e s1)
    (h2 : F.le (F.sq s1) s2) (h4 : F.le (F.sq s2) s4)
    (h8 : F.le (F.sq s4) s8) (h16 : F.le (F.sq s8) u) :
    F.le (F.sq (F.sq (F.sq (F.sq e)))) u := by
  have h8e : F.le (F.sq (F.sq (F.sq e))) s8 := F.pow8_le_of_chain he0 h1 h2 h4 h8
  exact F.le_trans (F.sq_le_sq_of_nonneg (F.sq_nonneg _) h8e) h16

/-- 16th-power lower bound via 4 intermediate squarings. -/
theorem le_pow16_of_chain {e s1 s2 s4 s8 l : R}
    (hs10 : F.le F.zero s1) (h1 : F.le s1 e)
    (h2 : F.le s2 (F.sq s1)) (h4 : F.le s4 (F.sq s2))
    (h8 : F.le s8 (F.sq s4)) (h16 : F.le l (F.sq s8))
    (hs20 : F.le F.zero s2) (hs40 : F.le F.zero s4) (hs80 : F.le F.zero s8) :
    F.le l (F.sq (F.sq (F.sq (F.sq e)))) := by
  have h8e : F.le s8 (F.sq (F.sq (F.sq e))) :=
    F.le_pow8_of_chain hs10 h1 h2 h4 h8 hs20 hs40
  exact F.le_trans h16 (F.sq_le_sq_of_nonneg hs80 h8e)

/-- Antitonicity of `(1 - x) / (1 + x)` on `x > -1`: used for `tanh(z) = (1 - e^{-2z})/(1 + e^{-2z})`. -/
theorem cayley_ge_of_le {e u : R} (he0 : F.le F.zero e) (heu : F.le e u) :
    F.le (F.div (F.sub F.one u) (F.add F.one u)) (F.div (F.sub F.one e) (F.add F.one e)) := by
  have h1e : F.lt F.zero (F.add F.one e) := by
    have h := F.add_lt_add_of_lt_of_le F.zero_lt_one he0
    rw [F.zero_add] at h
    exact h
  have h1u : F.lt F.zero (F.add F.one u) :=
    F.lt_of_lt_of_le h1e (F.add_le_add_left heu F.one)
  have hprod : F.lt F.zero (F.mul (F.add F.one u) (F.add F.one e)) := F.mul_pos h1u h1e
  apply F.le_of_mul_le_mul_of_pos_right hprod
  have hL : F.mul (F.div (F.sub F.one u) (F.add F.one u)) (F.mul (F.add F.one u) (F.add F.one e)) =
      F.mul (F.sub F.one u) (F.add F.one e) := by
    rw [← F.mul_assoc, F.div_mul_cancel (F.ne_zero_of_pos h1u)]
  have hR : F.mul (F.div (F.sub F.one e) (F.add F.one e)) (F.mul (F.add F.one u) (F.add F.one e)) =
      F.mul (F.sub F.one e) (F.add F.one u) := by
    rw [F.mul_comm (F.add F.one u), ← F.mul_assoc, F.div_mul_cancel (F.ne_zero_of_pos h1e)]
  rw [hL, hR]
  -- (1 - e)(1 + u) - (1 - u)(1 + e) = 2(u - e) >= 0
  apply F.le_of_sub_nonneg
  have hdiff : F.sub (F.mul (F.sub F.one e) (F.add F.one u))
                     (F.mul (F.sub F.one u) (F.add F.one e)) =
               F.add (F.sub u e) (F.sub u e) := by
    rw [F.sub_mul, F.sub_mul, F.one_mul, F.one_mul, F.left_distrib, F.left_distrib,
        F.mul_one, F.mul_one, F.mul_comm e u]
    -- Use additive cancellations:
    -- ((1 + u) - (e + u*e)) - ((1 + e) - (u + u*e)) = (u - e) + (u - e)
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg,
        F.neg_add, F.neg_add, F.neg_add, F.neg_add, F.neg_add, F.neg_neg, F.neg_neg]
    -- Goal is purely associative/commutative rearrangement of:
    -- (1 + u) + (-e + -(u*e)) + ((-1 + -e) + (u + u*e)) = (u + -e) + (u + -e)
    have h1 : F.add (F.add (F.add F.one u) (F.add (F.neg e) (F.neg (F.mul u e))))
                    (F.add (F.add (F.neg F.one) (F.neg e)) (F.add u (F.mul u e))) =
              F.add (F.add (F.add F.one (F.neg F.one)) (F.add (F.neg (F.mul u e)) (F.mul u e)))
                    (F.add (F.add u (F.neg e)) (F.add u (F.neg e))) := by
      -- Rearrange step by step using add_assoc and add_comm
      let a := F.one
      let b := u
      let c := F.neg e
      let d := F.neg (F.mul u e)
      let na := F.neg F.one
      let nd := F.mul u e
      change F.add (F.add (F.add a b) (F.add c d)) (F.add (F.add na c) (F.add b nd)) =
             F.add (F.add (F.add a na) (F.add d nd)) (F.add (F.add b c) (F.add b c))
      calc
        F.add (F.add (F.add a b) (F.add c d)) (F.add (F.add na c) (F.add b nd))
          = F.add (F.add a (F.add b (F.add c d))) (F.add na (F.add c (F.add b nd))) := by
            rw [F.add_assoc a b, F.add_assoc na c]
        _ = F.add (F.add a na) (F.add (F.add b (F.add c d)) (F.add c (F.add b nd))) := by
            rw [F.add_assoc a, ← F.add_assoc (F.add b (F.add c d)) na,
                F.add_comm (F.add b (F.add c d)) na, F.add_assoc na, ← F.add_assoc a na]
        _ = F.add (F.add a na) (F.add (F.add (F.add b c) d) (F.add (F.add b c) nd)) := by
            rw [← F.add_assoc b c d, F.add_comm c (F.add b nd), F.add_assoc b nd c,
                F.add_comm nd c, ← F.add_assoc b c nd]
        _ = F.add (F.add a na) (F.add (F.add d nd) (F.add (F.add b c) (F.add b c))) := by
            congr 1
            rw [F.add_comm (F.add b c) d, F.add_comm (F.add b c) nd,
                F.add_assoc d, ← F.add_assoc (F.add b c) nd,
                F.add_comm (F.add b c) nd, F.add_assoc nd, ← F.add_assoc d nd]
        _ = F.add (F.add (F.add a na) (F.add d nd)) (F.add (F.add b c) (F.add b c)) := by
            rw [← F.add_assoc]
    rw [h1, F.add_neg_cancel, F.neg_add_cancel, F.zero_add, F.zero_add]
    rw [F.sub_eq_add_neg]
  rw [hdiff]
  have h0 : F.le F.zero (F.sub u e) := F.sub_nonneg_of_le heu
  have h2 := F.add_le_add h0 h0
  rw [F.zero_add] at h2
  exact h2

end OrderedField

/-!
## Certified Rational Enclosure of `pi` via Exact Machin Alternating Sums
-/

/-- Certified rational lower bound on `pi`: `3.14159265358979`. -/
def pi_lo : Q := Q.mk' 314159265358979 100000000000000

/-- Certified rational upper bound on `pi`: `3.14159265358980`. -/
def pi_hi : Q := Q.mk' 314159265358980 100000000000000

theorem pi_lo_pos : Q.lt Q.zero pi_lo := by decide
theorem pi_lo_lt_pi_hi : Q.lt pi_lo pi_hi := by decide

/-- Exact rational alternating term `(-1)^k / ((2k+1) * m^(2k+1))` for `arctan(1/m)`. -/
def atanTerm (m : Nat) (hm : 0 < m) (k : Nat) : Q :=
  let p := 2 * k + 1
  let d := p * (m ^ p)
  have hd : 0 < d := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hm)
  if k % 2 = 0 then ⟨1, d, hd⟩ else ⟨-1, d, hd⟩

/-- Partial sum `sum_{k=0}^{n} (-1)^k / ((2k+1) * m^(2k+1))`. -/
def atanPartial (m : Nat) (hm : 0 < m) : Nat → Q
  | 0 => atanTerm m hm 0
  | n + 1 => Q.add (atanPartial m hm n) (atanTerm m hm (n + 1))

/-- Certified Machin lower bound: `16 * atanPartial(1/5, 9) - 4 * atanPartial(1/239, 4)`. -/
def machin_pi_lo : Q :=
  Q.sub (Q.mul (Q.ofInt 16) (atanPartial 5 (by decide) 9))
        (Q.mul (Q.ofInt 4)  (atanPartial 239 (by decide) 4))

/-- Certified Machin upper bound: `16 * atanPartial(1/5, 10) - 4 * atanPartial(1/239, 3)`. -/
def machin_pi_hi : Q :=
  Q.sub (Q.mul (Q.ofInt 16) (atanPartial 5 (by decide) 10))
        (Q.mul (Q.ofInt 4)  (atanPartial 239 (by decide) 3))

/-- Kernel-checked proof that `pi_lo < machin_pi_lo`. -/
theorem pi_lo_lt_machin_lo : Q.lt pi_lo machin_pi_lo := by decide

/-- Kernel-checked proof that `machin_pi_hi < pi_hi`. -/
theorem machin_pi_hi_lt_pi_hi : Q.lt machin_pi_hi pi_hi := by decide

/-- Square enclosure for `pi` in any ordered field. -/
theorem pi_sq_enclosure {R : Type} (F : OrderedField R) {pi : R}
    (hlo : F.le (F.embedQ pi_lo) pi) (hhi : F.le pi (F.embedQ pi_hi)) :
    F.le (F.embedQ (Q.sq pi_lo)) (F.sq pi) ∧ F.le (F.sq pi) (F.embedQ (Q.sq pi_hi)) := by
  have hpi0 : F.le F.zero (F.embedQ pi_lo) := by
    rw [← F.embedQ_zero]
    exact F.embedQ_le_mono (Q.le_of_lt pi_lo_pos)
  have hpi_nonneg : F.le F.zero pi := F.le_trans hpi0 hlo
  constructor
  · rw [F.embedQ_sq]
    exact F.sq_le_sq_of_nonneg hpi0 hlo
  · rw [F.embedQ_sq]
    exact F.sq_le_sq_of_nonneg hpi_nonneg hhi

/-!
## Exact Rational Alternating Taylor Polynomials for `exp(-x)` (`x >= 0`)

For any `x >= 0`, Taylor's remainder theorem for `exp(-x)` gives
`expNegTaylor5 x <= exp(-x) <= expNegTaylor6 x`
(for `0 <= x <= 1`, the terms alternate in sign and are nonincreasing in magnitude).
`expNegTaylor5` and `expNegTaylor6` are evaluated directly via explicit `Q.pow` terms
and nested addition (whereas `expNegTaylor` below uses Horner evaluation).
In the proof chains:
- `TailRiccati.lean` and the planar trial bounds in `OneTrace.lean` use 8th-power scaling
  `exp(-x) = (exp(-x/8))^8` (reduced arguments `<= 0.53`);
- the one-trace `exp(-2*g*a)` bounds, the `coth` tail bound (`27/40 = 0.675`), and the
  Section 7 truncation bounds (`99/320 = 0.309375` at `T = 3`, `129/200 = 0.645` at `T = 6`)
  in `OneTrace.lean` use 16th-power scaling `exp(-x) = (exp(-x/16))^16` (reduced arguments
  `<= 27/40 = 0.675`).
-/

/-- Degree-6 Taylor upper bound for `exp(-x)` (`x >= 0`): `1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120 + x^6/720`. -/
def expNegTaylor6 (x : Q) : Q :=
  let c0 := Q.ofInt 1
  let c1 := Q.neg x
  let c2 := Q.mul (Q.mk' 1 2) (Q.pow x 2)
  let c3 := Q.neg (Q.mul (Q.mk' 1 6) (Q.pow x 3))
  let c4 := Q.mul (Q.mk' 1 24) (Q.pow x 4)
  let c5 := Q.neg (Q.mul (Q.mk' 1 120) (Q.pow x 5))
  let c6 := Q.mul (Q.mk' 1 720) (Q.pow x 6)
  Q.add (Q.add (Q.add (Q.add (Q.add (Q.add c0 c1) c2) c3) c4) c5) c6

/-- Degree-5 Taylor lower bound for `exp(-x)` (`x >= 0`): `1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120`. -/
def expNegTaylor5 (x : Q) : Q :=
  let c0 := Q.ofInt 1
  let c1 := Q.neg x
  let c2 := Q.mul (Q.mk' 1 2) (Q.pow x 2)
  let c3 := Q.neg (Q.mul (Q.mk' 1 6) (Q.pow x 3))
  let c4 := Q.mul (Q.mk' 1 24) (Q.pow x 4)
  let c5 := Q.neg (Q.mul (Q.mk' 1 120) (Q.pow x 5))
  Q.add (Q.add (Q.add (Q.add (Q.add c0 c1) c2) c3) c4) c5

/-!
## Single-Common-Denominator Horner Alternating Taylor Bounds for `exp(-x)`, `sin(x)`, `cos(x)`

Horner evaluation keeps exact common denominators `deg! * x.den ^ deg` without intermediate
denominator blowup, enabling instant kernel-checked `decide` proofs across all 3 kernels.

- For `0 <= x <= 4`:
  - `expNegTaylor 15 x <= exp(-x) <= expNegTaylor 16 x` (16-term lower, 17-term upper)
  - `sinTaylorEven x <= sin(x) <= sinTaylorOdd x` (12-term lower deg 23, 13-term upper deg 25)
  - `cosTaylorEven x <= cos(x) <= cosTaylorOdd x` (12-term lower deg 22, 13-term upper deg 24)
-/

/-- Horner inner loop for `sum_{j=0}^{k} (-1)^j (p/q)^j / j!`. -/
def expNegHorner (p : Int) (q : Nat) (hq : 0 < q) :
    Nat → Int → (den : Nat) → (0 < den) → Q
  | 0, num, den, hden => ⟨num, den, hden⟩
  | k + 1, num, den, hden =>
    let newDen := (k + 1) * q * den
    have hnewDen : 0 < newDen :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) hq) hden
    let newNum := Int.ofNat newDen - p * num
    expNegHorner p q hq k newNum newDen hnewDen

/-- Exact degree-`deg` alternating Maclaurin polynomial for `exp(-x)`. -/
def expNegTaylor (deg : Nat) (x : Q) : Q :=
  expNegHorner x.num x.den x.den_pos deg 1 1 Nat.zero_lt_one

/-- 16-term (degree-15) alternating lower bound for `exp(-x)` on `[0, 4]`. -/
def expNegTaylor15 (x : Q) : Q := expNegTaylor 15 x

/-- 17-term (degree-16) alternating upper bound for `exp(-x)` on `[0, 4]`. -/
def expNegTaylor16 (x : Q) : Q := expNegTaylor 16 x

/-- Horner inner loop for `sin(x)/x = sum_{j=0}^{k} (-1)^j (p/q)^{2j} / (2j+1)!`. -/
def sinHorner (p2 : Int) (q2 : Nat) (hq2 : 0 < q2) :
    Nat → Int → (den : Nat) → (0 < den) → Q
  | 0, num, den, hden => ⟨num, den, hden⟩
  | j + 1, num, den, hden =>
    let c := (2 * (j + 1)) * (2 * (j + 1) + 1)
    have hc : 0 < c := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos j)) (Nat.succ_pos _)
    let newDen := c * q2 * den
    have hnewDen : 0 < newDen := Nat.mul_pos (Nat.mul_pos hc hq2) hden
    let newNum := Int.ofNat newDen - p2 * num
    sinHorner p2 q2 hq2 j newNum newDen hnewDen

/-- Exact `nTerms`-term alternating Maclaurin polynomial for `sin(x)`. -/
def sinTaylor (nTerms : Nat) (x : Q) : Q :=
  match nTerms with
  | 0 => Q.zero
  | m + 1 =>
    let hq2 : 0 < x.den * x.den := Nat.mul_pos x.den_pos x.den_pos
    Q.mul x (sinHorner (x.num * x.num) (x.den * x.den) hq2 m 1 1 Nat.zero_lt_one)

/-- 12-term (degree-23) alternating lower bound for `sin(x)` on `[0, 4]`. -/
def sinTaylorEven (x : Q) : Q := sinTaylor 12 x

/-- 13-term (degree-25) alternating upper bound for `sin(x)` on `[0, 4]`. -/
def sinTaylorOdd (x : Q) : Q := sinTaylor 13 x

/-- Horner inner loop for `cos(x) = sum_{j=0}^{k} (-1)^j (p/q)^{2j} / (2j)!`. -/
def cosHorner (p2 : Int) (q2 : Nat) (hq2 : 0 < q2) :
    Nat → Int → (den : Nat) → (0 < den) → Q
  | 0, num, den, hden => ⟨num, den, hden⟩
  | j + 1, num, den, hden =>
    let c := (2 * j + 1) * (2 * (j + 1))
    have hc : 0 < c := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) (Nat.succ_pos j))
    let newDen := c * q2 * den
    have hnewDen : 0 < newDen := Nat.mul_pos (Nat.mul_pos hc hq2) hden
    let newNum := Int.ofNat newDen - p2 * num
    cosHorner p2 q2 hq2 j newNum newDen hnewDen

/-- Exact `nTerms`-term alternating Maclaurin polynomial for `cos(x)`. -/
def cosTaylor (nTerms : Nat) (x : Q) : Q :=
  match nTerms with
  | 0 => Q.zero
  | m + 1 =>
    let hq2 : 0 < x.den * x.den := Nat.mul_pos x.den_pos x.den_pos
    cosHorner (x.num * x.num) (x.den * x.den) hq2 m 1 1 Nat.zero_lt_one

/-- 12-term (degree-22) alternating lower bound for `cos(x)` on `[0, 4]`. -/
def cosTaylorEven (x : Q) : Q := cosTaylor 12 x

/-- 13-term (degree-24) alternating upper bound for `cos(x)` on `[0, 4]`. -/
def cosTaylorOdd (x : Q) : Q := cosTaylor 13 x

-- Kernel-checked self-tests: Horner equivalence at x = 1/2, trig bracket width < 1e-12 at x = 1
-- and < 1e-11 at x = 3 (uniformly on [0, 4], the cosine bracket width is <= 4^24/24! < 5e-10 < 1e-9)
theorem expNegTaylor_5_test : Q.equiv (expNegTaylor 5 (Q.mk' 1 2)) (expNegTaylor5 (Q.mk' 1 2)) := by decide
theorem expNegTaylor_6_test : Q.equiv (expNegTaylor 6 (Q.mk' 1 2)) (expNegTaylor6 (Q.mk' 1 2)) := by decide
theorem sinTaylor_brackets_at_1 :
    Q.lt (sinTaylorEven Q.one) (sinTaylorOdd Q.one) ∧
    Q.lt (Q.sub (sinTaylorOdd Q.one) (sinTaylorEven Q.one)) (Q.mk' 1 1000000000000) := by decide
theorem cosTaylor_brackets_at_1 :
    Q.lt (cosTaylorEven Q.one) (cosTaylorOdd Q.one) ∧
    Q.lt (Q.sub (cosTaylorOdd Q.one) (cosTaylorEven Q.one)) (Q.mk' 1 1000000000000) := by decide
theorem sinTaylor_brackets_at_3 :
    Q.lt (sinTaylorEven (Q.ofInt 3)) (sinTaylorOdd (Q.ofInt 3)) ∧
    Q.lt (Q.sub (sinTaylorOdd (Q.ofInt 3)) (sinTaylorEven (Q.ofInt 3))) (Q.mk' 1 100000000000) := by decide
theorem cosTaylor_brackets_at_3 :
    Q.lt (cosTaylorEven (Q.ofInt 3)) (cosTaylorOdd (Q.ofInt 3)) ∧
    Q.lt (Q.sub (cosTaylorOdd (Q.ofInt 3)) (cosTaylorEven (Q.ofInt 3))) (Q.mk' 1 100000000000) := by decide

end Fichera
