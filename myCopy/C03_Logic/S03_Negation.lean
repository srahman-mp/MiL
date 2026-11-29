module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S03

section
variable (a b : ℝ)

example (h : a < b) : ¬b < a := by
  intro h'
  have : a < a := lt_trans h h'
  apply lt_irrefl a this

def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

def FnHasUb (f : ℝ → ℝ) :=
  ∃ a, FnUb f a

def FnHasLb (f : ℝ → ℝ) :=
  ∃ a, FnLb f a

variable (f : ℝ → ℝ)

example (h : ∀ a, ∃ x, f x > a) : ¬FnHasUb f := by
  intro fnub
  rcases fnub with ⟨a, fnuba⟩
  rcases h a with ⟨X, hx⟩
  have : f X ≤ a := fnuba X
  linarith

example (h : ∀ a, ∃ x, f x < a) : ¬FnHasLb f := by
  intro fnlb
  rcases fnlb with ⟨a, fa⟩
  rcases h a with ⟨X, hx⟩
  have : a ≤ f X := fa X
  linarith

example : ¬FnHasUb fun x ↦ x := by
  intro fub
  rcases fub with ⟨a, fa⟩
  -- have : a < a+1 := by linarith
  linarith [fa (a+1)]

#check (not_le_of_gt : a > b → ¬a ≤ b)
#check (not_lt_of_ge : a ≥ b → ¬a < b)
#check (lt_of_not_ge : ¬a ≥ b → a < b)
#check (le_of_not_gt : ¬a > b → a ≤ b)

example (h : Monotone f) (h' : f a < f b) : a < b := by
  apply lt_of_not_ge
  intro ba
  linarith [h ba]

example (h : a ≤ b) (h' : f b < f a) : ¬Monotone f := by
  intro mf
  linarith [mf h]

-- In this example, letting g is better than letting f
example : ¬∀ {f : ℝ → ℝ}, Monotone f → ∀ {a b},
  f a ≤ f b → a ≤ b := by
  intro h
  let g := fun x : ℝ ↦ (0 : ℝ)
  have mg : Monotone g := by
    intro a b ab
    linarith
  have h' : g 1 ≤ g 0 := le_refl _
  have : (1 : ℝ) ≤ 0 := h mg h'
  linarith

example (x : ℝ) (h : ∀ ε > 0, x < ε) : x ≤ 0 := by
  apply le_of_not_gt
  intro hx
  linarith[h x hx]

end

section
variable {α : Type*} (P : α → Prop) (Q : Prop)

example (h : ¬∃ x, P x) : ∀ x, ¬P x := by
  intro a P'
  apply h
  use a

example (h : ∀ x, ¬P x) : ¬∃ x, P x := by
  intro hp
  rcases hp with ⟨a, Pa⟩
  apply (h a); apply Pa

-- example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
--   sorry

example (h : ∃ x, ¬P x) : ¬∀ x, P x := by
  intro hp
  rcases h with ⟨a, P'⟩
  apply P' (hp a)

example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  by_contra h'
  apply h
  intro x
  show P x
  by_contra h''
  exact h' ⟨x, h''⟩

example (h : ¬¬Q) : Q := by
  by_contra nq
  apply h
  apply nq

example (h : Q) : ¬¬Q := by
  intro nq
  apply nq; apply h

end

section
variable (f : ℝ → ℝ)

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  intro a
  by_contra h'
  push Not at h'
  exact h ⟨a, h'⟩

example (h : ¬∀ a, ∃ x, f x > a) : FnHasUb f := by
  push Not at h
  exact h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  dsimp only [FnHasUb, FnUb] at h
  push Not at h
  exact h

example (h : ¬Monotone f) : ∃ x y, x ≤ y ∧ f y < f x := by
  unfold Monotone at h
  push Not at h
  apply h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  contrapose! h
  exact h

example (x : ℝ) (h : ∀ ε > 0, x ≤ ε) : x ≤ 0 := by
  contrapose! h
  use x / 2
  constructor <;> linarith

end

section
variable (a : ℕ)

example (h : 0 < 0) : a > 37 := by
  exfalso
  apply lt_irrefl 0 h

example (h : 0 < 0) : a > 37 :=
  absurd h (lt_irrefl 0)

example (h : 0 < 0) : a > 37 := by
  have h' : ¬0 < 0 := lt_irrefl 0
  contradiction

end
