/-
  BiquadraticSOS/OrderedField.lean
  Self-contained algebraic foundations (`CRing`, `OrdField`, `finSum`, `absVal`)
  for the Lean 4.16.0 formal verification of:
  "Quadratic Growth and Pataki-Barvinok Bounds for the Sum-of-Squares Rank of
   Biquadratic Forms: Disproof of the Zarankiewicz Conjecture"
-/

namespace BiquadraticSOS

class RingOps (R : Type) extends Add R, Sub R, Mul R, Neg R where
  zero : R
  one : R

instance {R : Type} [RingOps R] : OfNat R 0 := ⟨RingOps.zero⟩
instance {R : Type} [RingOps R] : OfNat R 1 := ⟨RingOps.one⟩

class CRing (R : Type) extends RingOps R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + (-a) = 0
  sub_eq : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

namespace CRing
variable {R : Type} [CRing R]

theorem add_zero (a : R) : a + 0 = a := by rw [CRing.add_comm, CRing.zero_add]
theorem neg_add (a : R) : (-a) + a = 0 := by rw [CRing.add_comm, CRing.add_neg]
theorem mul_one (a : R) : a * 1 = a := by rw [CRing.mul_comm, CRing.one_mul]
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, neg_add, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← CRing.left_distrib, CRing.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by rw [CRing.mul_comm, mul_zero]

theorem neg_unique {a b : R} (h : a + b = 0) : b = -a := by
  have h1 : a + b = a + (-a) := by rw [h, CRing.add_neg]
  exact add_left_cancel h1

theorem neg_zero : -(0 : R) = 0 := by symm; exact neg_unique (CRing.zero_add 0)
theorem neg_neg (a : R) : -(-a) = a := by symm; exact neg_unique (neg_add a)

theorem add_add_add_comm (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d)
      = a + (b + (c + d)) := CRing.add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [← CRing.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [CRing.add_comm b c]
    _ = a + (c + (b + d)) := by rw [CRing.add_assoc c b d]
    _ = (a + c) + (b + d) := by rw [← CRing.add_assoc]

theorem neg_add_rev (a b : R) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_unique
  rw [add_add_add_comm, CRing.add_neg, CRing.add_neg, CRing.zero_add]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply neg_unique; rw [← CRing.left_distrib, CRing.add_neg, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [CRing.mul_comm, mul_neg, CRing.mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [CRing.sub_eq, CRing.left_distrib, mul_neg, ← CRing.sub_eq]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [CRing.sub_eq, right_distrib, neg_mul, ← CRing.sub_eq]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [CRing.sub_eq, CRing.add_assoc, neg_add, add_zero]

def finSum : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih, add_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, CRing.zero_add]
  | succ k ih => simp only [finSum]; rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), add_add_add_comm]

theorem finSum_neg (n : Nat) (f : Fin n → R) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp [finSum, neg_zero]
  | succ k ih => simp only [finSum]; rw [ih (fun i => f i.castSucc), neg_add_rev]

theorem finSum_sub (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  have h1 : finSum n (fun i => f i - g i) = finSum n (fun i => f i + (-g i)) :=
    finSum_congr (fun i => CRing.sub_eq _ _)
  rw [h1, finSum_add, finSum_neg, ← CRing.sub_eq]

theorem mul_finSum (n : Nat) (c : R) (f : Fin n → R) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ k ih => simp only [finSum]; rw [CRing.left_distrib, ih]

theorem finSum_mul (n : Nat) (f : Fin n → R) (c : R) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  rw [CRing.mul_comm, mul_finSum]; exact finSum_congr (fun i => CRing.mul_comm _ _)

theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ k ih => simp only [finSum]; rw [ih (fun i j => f i.castSucc j), ← finSum_add]

end CRing

class OrdField (R : Type) extends CRing R, Div R, LE R, LT R where
  zero_ne_one : (0 : R) ≠ 1
  inv : R → R
  div_eq : ∀ a b : R, a / b = a * inv b
  mul_inv_cancel : ∀ {a : R}, a ≠ 0 → a * inv a = 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff : ∀ a b : R, a < b ↔ (a ≤ b ∧ a ≠ b)
  add_le_add_left : ∀ {a b : R} (c : R), a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

namespace OrdField
variable {R : Type} [OrdField R]

theorem lt_of_le_of_ne {a b : R} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := (OrdField.lt_iff a b).2 ⟨h1, h2⟩
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := ((OrdField.lt_iff a b).1 h).1
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := ((OrdField.lt_iff a b).1 h).2
theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := Ne.symm (ne_of_lt h)
theorem not_le_of_gt {a b : R} (h : b < a) : ¬ (a ≤ b) := fun hle =>
  ne_of_lt h (OrdField.le_antisymm (le_of_lt h) hle)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [CRing.add_comm a c, CRing.add_comm b c]; exact OrdField.add_le_add_left c h

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrdField.le_trans (add_le_add_right h1 c) (OrdField.add_le_add_left b h2)

theorem add_lt_add_left {a b : R} (c : R) (h : a < b) : c + a < c + b := by
  refine lt_of_le_of_ne (OrdField.add_le_add_left c (le_of_lt h)) ?_
  intro heq; exact ne_of_lt h (CRing.add_left_cancel heq)

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [CRing.add_comm a c, CRing.add_comm b c]; exact add_lt_add_left c h

theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb; rw [CRing.zero_add] at h; exact h

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + 0 < a + 0 := add_lt_add_right ha 0
  have h2 : a + 0 ≤ a + b := OrdField.add_le_add_left a (le_of_lt hb)
  rw [CRing.zero_add] at h1
  refine lt_of_le_of_ne (OrdField.le_trans (le_of_lt h1) h2) ?_
  intro heq; rw [← heq] at h2; exact not_le_of_gt h1 h2

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := OrdField.add_le_add_left (-a) h
  rw [CRing.neg_add, CRing.add_zero] at h1; exact h1

theorem neg_nonpos_of_nonneg {a : R} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := OrdField.add_le_add_left (-a) h
  rw [CRing.add_zero, CRing.neg_add] at h1; exact h1

theorem sub_nonneg {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := add_le_add_right h (-b); rw [CRing.add_neg, ← CRing.sub_eq] at h1; exact h1

theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right h b; rw [CRing.zero_add, CRing.sub_add_cancel] at h1; exact h1

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  cases OrdField.le_total 0 a with
  | inl h => exact OrdField.mul_nonneg h h
  | inr h =>
    have h2 := OrdField.mul_nonneg (neg_nonneg_of_nonpos h) (neg_nonneg_of_nonpos h)
    rw [CRing.neg_mul_neg] at h2; exact h2

theorem zero_lt_one : (0 : R) < 1 := by
  have h1 : (0 : R) ≤ 1 * 1 := sq_nonneg 1
  rw [CRing.one_mul] at h1
  exact lt_of_le_of_ne h1 OrdField.zero_ne_one

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg; rw [← CRing.mul_sub]; exact OrdField.mul_nonneg hc (sub_nonneg h)

theorem mul_nonpos_of_nonpos_of_nonneg {a b : R} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h := OrdField.mul_nonneg (neg_nonneg_of_nonpos ha) hb
  rw [CRing.neg_mul] at h
  have h2 := neg_nonpos_of_nonneg h; rw [CRing.neg_neg] at h2; exact h2

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  cases OrdField.le_total (inv a) 0 with
  | inl hle =>
    have h1 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt ha)
    rw [CRing.mul_comm, OrdField.mul_inv_cancel (ne_of_gt ha)] at h1
    exact False.elim (not_le_of_gt zero_lt_one h1)
  | inr hge =>
    refine lt_of_le_of_ne hge ?_
    intro h0
    have h1 := OrdField.mul_inv_cancel (ne_of_gt ha)
    rw [← h0, CRing.mul_zero] at h1
    exact OrdField.zero_ne_one h1

theorem finSum_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, 0 ≤ f i) : 0 ≤ CRing.finSum n f := by
  induction n with
  | zero => exact OrdField.le_refl 0
  | succ k ih => simp only [CRing.finSum]; exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_le_finSum {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    CRing.finSum n f ≤ CRing.finSum n g := by
  induction n with
  | zero => exact OrdField.le_refl 0
  | succ k ih => simp only [CRing.finSum]; exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

end OrdField

end BiquadraticSOS
