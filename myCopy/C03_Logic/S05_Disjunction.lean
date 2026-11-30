module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S05

section

variable {x y : ℝ}

example (h : y > x ^ 2) : y > 0 ∨ y < -1 := by
  left
  linarith [pow_two_nonneg x]

example (h : -y > x ^ 2 + 1) : y > 0 ∨ y < -1 := by
  right
  linarith [pow_two_nonneg x]

example (h : y > 0) : y > 0 ∨ y < -1 :=
  Or.inl h

example (h : y < -1) : y > 0 ∨ y < -1 :=
  Or.inr h

example : x < |y| → x < y ∨ x < -y := by
  rcases le_or_gt 0 y with h1 | h2
  · rw [abs_of_nonneg h1]
    intro h; left; exact h
  · rw [abs_of_neg h2]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  case inl h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  case inr h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  next h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  next h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  match le_or_gt 0 y with
    | Or.inl h =>
      rw [abs_of_nonneg h]
      intro h; left; exact h
    | Or.inr h =>
      rw [abs_of_neg h]
      intro h; right; exact h

namespace MyAbs

theorem le_abs_self (x : ℝ) : x ≤ |x| := by
  cases le_or_gt 0 x
  next h =>
    rw [abs_of_nonneg]
    linarith
  next h =>
    rw [abs_of_neg]
    linarith
    exact h

theorem neg_le_abs (x : ℝ) : -x ≤ |x| :=
  _root_.neg_le_abs x

theorem abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| :=
  _root_.abs_add_le x y

theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  cases le_or_gt 0 y
  next h =>
    rw [abs_of_nonneg h]
    constructor
    . intro h1
      left
      linarith [h, h1]
    . rintro (h1 | h2)
      . linarith
      linarith
  next h =>
    rw [abs_of_neg h]
    constructor
    . intro h1
      right; linarith
    rintro (h1 | h2)
    . linarith
    linarith

theorem abs_lt : |x| < y ↔ -y < x ∧ x < y :=
  _root_.abs_lt

end MyAbs

end

example {x : ℝ} (h : x ≠ 0) : x < 0 ∨ x > 0 := by
  rcases lt_trichotomy x 0 with xlt | xeq | xgt
  · left
    exact xlt
  · contradiction
  · right; exact xgt

example {m n k : ℕ} (h : m ∣ n ∨ m ∣ k) : m ∣ n * k := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [mul_assoc]
    apply dvd_mul_right
  · rw [mul_comm, mul_assoc]
    apply dvd_mul_right

-- In the following example, linarith will NOT close the goal. MUSt use nlinarith
example {z : ℝ} (h : ∃ x y, z = x ^ 2 + y ^ 2 ∨ z = x ^ 2 + y ^ 2 + 1) : z ≥ 0 := by
  rcases h with ⟨x, y, h | h⟩ <;> nlinarith

example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h : x^2-1=0 := by linarith
  have h : (x+1)*(x-1)=0 := by linarith
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h with h1|h2
  . right; linarith
  left; linarith

example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  exact eq_or_eq_neg_of_sq_eq_sq x y h

section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  exact sq_eq_one_iff.mp h

example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  exact eq_or_eq_neg_of_sq_eq_sq x y h

end

example (P : Prop) : ¬¬P → P := by
  intro h
  cases em P
  · assumption
  · contradiction

example (P : Prop) : ¬¬P → P := by
  intro h
  by_cases h' : P
  · assumption
  contradiction

example (P Q : Prop) : P → Q ↔ ¬P ∨ Q := by
  constructor
  . intro h
    by_cases h' : P
    . right; apply h h'
    left; assumption
  intro h h'
  rcases h with h|h''
  . contradiction
  exact h''
