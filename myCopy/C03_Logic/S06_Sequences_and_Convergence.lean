module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S06

def ConvergesTo (s : ℕ → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

example : (fun x y : ℝ ↦ (x + y) ^ 2) = fun x y : ℝ ↦ x ^ 2 + 2 * x * y + y ^ 2 := by
  ext
  ring

example (a b : ℝ) : |a| = |a - b + b| := by
  congr
  ring

example {a : ℝ} (h : 1 < a) : a < a * a := by
  convert! (mul_lt_mul_iff_left₀ _).2 h
  · rw [one_mul]
  exact lt_trans zero_lt_one h

theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _x : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  rw [sub_self, abs_zero]
  apply εpos

theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- this line is not needed but cleans up the goal a bit.
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt; intro n nmax
  have h : |s n + t n - (a + b)| = |(s n - a) + (t n - b)| := by
    ring_nf
  have nNs : n ≥ Ns := le_of_max_le_left nmax
  have nNt : n ≥ Nt := le_of_max_le_right nmax
  apply lt_of_eq_of_lt h
  calc |(s n -a) + (t n -b)|
    _ ≤ |s n -a| + |t n -b| := (abs_add_le (s n - a) (t n - b))
    _ < ε/2 + ε/2 := by linarith [hs n nNs, ht n nNt]
    _ = ε := by linarith

theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) :
    ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring
  have cp : 0 < |c| := abs_pos.mpr h
  intro ε ep
  have ecp : ε/|c| > 0 := div_pos ep cp
  rcases cs (ε/|c|) ecp with ⟨Ns, h⟩
  use Ns; dsimp; intro n nNs
  calc |c * s n - c * a|
  _ = |c*(s n - a)| := by rw [mul_sub_left_distrib c (s n) a]
  _ = |c| * |s n - a| := abs_mul c (s n - a)
  _ < |c| * (ε/|c|) := by nlinarith [h n nNs]
  _ = ε := by field

theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1
  intro n nns
  calc |s n|
  _ = |(s n - a) + a| := by abel_nf
  _ < 1 + |a| := by linarith [abs_add_le (s n - a) a, h n nns]
  _ = |a| + 1 := by abel

theorem aux {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
    ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩
  use max N₀ N₁; intro n nmax
  have nns : n ≥ N₀ := le_of_max_le_left nmax
  have nnt : n ≥ N₁ := le_of_max_le_right nmax
  calc |s n * t n -0|
  _ = |s n| * |t n -0| := by abel_nf; nlinarith [abs_mul (s n) (t n)]
  _ < B * (ε/B) := (mul_lt_mul'' (h₀ n nns) (h₁ n nnt) (abs_nonneg _) (abs_nonneg _))
  _ = ε := by field

theorem convergesTo_mul {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n * t n) (a * b) := by
  have h₁ : ConvergesTo (fun n ↦ s n * (t n + -b)) 0 := by
    apply aux cs
    convert convergesTo_add ct (convergesTo_const (-b))
    ring
  have := convergesTo_add h₁ (convergesTo_mul_const b cs)
  convert convergesTo_add h₁ (convergesTo_mul_const b cs) using 1
  · ext; ring
  ring

theorem convergesTo_unique {s : ℕ → ℝ} {a b : ℝ}
      (sa : ConvergesTo s a) (sb : ConvergesTo s b) :
    a = b := by
  by_contra abne

  have : |a - b| > 0 := by
    push Not at abne
    linarith [abs_pos.2 (sub_ne_zero_of_ne abne)]

  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩

  let N := max Na Nb
  have absa : |s N - a| < ε := by
    have h: N ≥ Na := le_max_left Na Nb
    linarith [hNa N h]
  have absb : |s N - b| < ε := by
    have h: N ≥ Nb := le_max_right Na Nb
    linarith [hNb N h]

  have : |a - b| < |a - b| := by
    calc |a-b|
    _ = |a-b + s N - s N| := by abel_nf
    _ = |(a-s N) + (s N -b)| := by abel_nf
    _ ≤ |a-s N| + |s N -b| := abs_add_le (a-s N) (s N -b)
    _ = |-(s N - a)| + |s N - b| := by ring_nf
    _ = |s N - a| + |s N - b| := by linarith [abs_neg (s N - a)]
    _ < 2 * ε := by linarith
    _ = |a - b| := by unfold ε; linarith
  exact lt_irrefl _ this

section
variable {α : Type*} [LinearOrder α]

def ConvergesTo' (s : α → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

end
