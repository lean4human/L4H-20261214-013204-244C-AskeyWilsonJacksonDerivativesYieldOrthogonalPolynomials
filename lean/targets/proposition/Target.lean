import Mathlib

open Polynomial
open scoped Topology

/-- The displayed coefficient in (1.5), with the exponent `n-1` interpreted in ℤ. -/
private noncomputable def szablowskiPrintedCdhD (a b c q : ℝ) (n : ℕ) : ℝ :=
  (a + b + c) * q ^ n + a * b * c * q ^ ((n : ℤ) - 1) * (1 - q ^ n - q ^ (n + 1))

/-- The coefficient in (1.5), filled by its punctured limit at `n=0, q=0`. -/
private noncomputable def szablowskiCdhD (a b c q : ℝ) : ℕ → ℝ
  | 0 => if q = 0 then Filter.limUnder (𝓝[≠] (0 : ℝ)) (fun r => szablowskiPrintedCdhD a b c r 0)
      else szablowskiPrintedCdhD a b c q 0
  | k + 1 => szablowskiPrintedCdhD a b c q (k + 1)

private noncomputable def szablowskiCdhF (a b c q : ℝ) (n : ℕ) : ℝ :=
  (1 - a * b * q ^ n) * (1 - a * c * q ^ n) * (1 - b * c * q ^ n)

/-- Equation (1.5), omitting the zero second term at index zero as specified in v2. -/
private noncomputable def szablowskiCdh (a b c q x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * x - szablowskiCdhD a b c q 0
  | k + 2 => (2 * x - szablowskiCdhD a b c q (k + 1)) * szablowskiCdh a b c q x (k + 1) -
      szablowskiCdhF a b c q k * (1 - q ^ (k + 1)) * szablowskiCdh a b c q x k

noncomputable def szablowskiPochhammer (z q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - z * q ^ j)

/-- The factorial of the q-integers of §1.2. -/
private noncomputable def szablowskiQFactorial (q : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), q ^ j

private noncomputable def szablowskiQBinomial (q : ℝ) (n i : ℕ) : ℝ :=
  if i ≤ n then szablowskiQFactorial q n / (szablowskiQFactorial q (n - i) * szablowskiQFactorial q i) else 0

/-- The denominator in (1.6), with its printed integer exponent. -/
noncomputable def szablowskiConnectionDenom (a b c d q : ℝ) (n i : ℕ) : ℝ :=
  szablowskiPochhammer (a * b * c * d * q ^ ((n : ℤ) + (i : ℤ) - 1)) q (n - i)

/-- The `i`-th summand of (1.6). -/
private noncomputable def szablowskiConnectionTerm (a b c d q x : ℝ) (n i : ℕ) : ℝ :=
  szablowskiQBinomial q n i * (-a) ^ (n - i) * q ^ ((n - i).choose 2) *
    (szablowskiPochhammer (b * c * q ^ i) q (n - i) * szablowskiPochhammer (b * d * q ^ i) q (n - i) *
      szablowskiPochhammer (c * d * q ^ i) q (n - i) / szablowskiConnectionDenom a b c d q n i) *
    szablowskiCdh b c d q x i

/-- Equation (1.6) using the normalization printed in v2. -/
noncomputable def szablowskiAskeyWilson (a b c d q x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), szablowskiConnectionTerm a b c d q x n i

/-- The summands on both sides of Problem 1. -/
noncomputable def szablowskiSeriesTerm (a b c d q x t : ℝ) (n : ℕ) : ℝ :=
  t ^ n / szablowskiPochhammer q q n * szablowskiAskeyWilson a b c d q x n

/-- The generating series in Problem 1, evaluated where its terms are summable. -/
noncomputable def szablowskiGenerating (a b c d q x t : ℝ) : ℝ :=
  ∑' n : ℕ, szablowskiSeriesTerm a b c d q x t n

/-- The difference quotient in Remark 3. -/
noncomputable def szablowskiJackson (q : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f (q * t) - f t) / (t * (q - 1))

/-- Remark 3's iterates, with the value at zero supplied by the power-series rule (3.1). -/
noncomputable def szablowskiJacksonIterate (a b c d q x : ℝ) : ℕ → ℝ → ℝ
  | 0 => szablowskiGenerating a b c d q x
  | k + 1 => fun t =>
      if t = 0 then szablowskiAskeyWilson a b c d q x (k + 1) / (1 - q) ^ (k + 1)
      else szablowskiJackson q (szablowskiJacksonIterate a b c d q x k) t

/-- The generating function is defined at every argument used through order `n`. -/
def szablowskiSeriesDefinedThrough (a b c d q x t : ℝ) (n : ℕ) : Prop :=
  ∀ j ≤ n, Summable (szablowskiSeriesTerm a b c d q x (q ^ j * t))

/-- A three-term polynomial recurrence with unspecified coefficients and initial member. -/
def szablowskiThreeTermRecurrence (p : ℕ → ℝ[X]) : Prop :=
  ∃ previous : ℝ[X], ∃ α β γ : ℕ → ℝ,
    (∀ n, α n ≠ 0) ∧ (∀ n, γ (n + 1) ≠ 0) ∧
    ∀ n, p (n + 1) = (C (α n) * X + C (β n)) * p n -
      C (γ n) * (if n = 0 then previous else p (n - 1))

/-- Problem 1 for the real generating series in §3 of the author's v2. -/
def wishpool_target_prop : Prop :=
  ∀ a b c d q t : ℝ, -1 < q → q < 1 → |t| < 1 →
    (∀ n i : ℕ, i ≤ n → szablowskiConnectionDenom a b c d q n i ≠ 0) →
    ∃ p : ℕ → ℝ[X], szablowskiThreeTermRecurrence p ∧
      ∀ (n : ℕ) (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
        szablowskiSeriesDefinedThrough a b c d q x t n →
        szablowskiJacksonIterate a b c d q x n t = (p n).eval x * szablowskiGenerating a b c d q x t
