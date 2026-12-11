module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Definitions for *Asymptotic behavior of permutation records*

Definitions used by the statements of the numbered results of I. Kortchemski, *Asymptotic
behavior of permutation records* (arXiv:0804.0446v3), in `PermutationRecords.Statements`.

Conventions.

* A permutation of length `n` is `σ : Equiv.Perm (Fin n)`; the paper's word `a₁ … aₙ` is
  `σ 0, …, σ (n - 1)`: positions and values are shifted down by one, which preserves their order.
  The paper's position `j` is `Fin n` index `j - 1`; sums of positions add `j.val + 1`.
* The symmetric group carries the uniform law `uniformPerm n` (counting measure normalised), for
  the discrete σ-algebra.
* An `r`-tuple `1 = v₁ < v₂ < ⋯ < v_r ≤ n` is a finite set `S ⊆ {1, …, n}` containing `1`; its
  complement in `{1, …, n}` lists the `v_{r+1} < ⋯ < v_n` of Lemmas 3.2 and 4.2.
-/

@[expose] public section

open Finset

namespace PermutationRecords

/-- The permutation `σ = 4, 7, 5, 1, 6, 8, 2, 3` of Examples 2.2 and 2.4 (values shifted down by
one: `σ 0 = 3`, …). -/
def examplePerm : Equiv.Perm (Fin 8) where
  toFun := ![3, 6, 4, 0, 5, 7, 1, 2]
  invFun := ![3, 6, 7, 0, 2, 4, 1, 5]
  left_inv := by decide
  right_inv := by decide

noncomputable section

/-! ### Records (Definitions 2.1 and 2.5) -/

/-- Definition 2.1: `σ` has a record at position `j`: `σ i < σ j` for every earlier position
`i < j`. -/
def IsRecord {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∀ i : Fin n, i < j → σ i < σ j

instance instDecidableIsRecord {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    Decidable (IsRecord σ j) := by
  unfold IsRecord; infer_instance

/-- The positions (zero-based) of the records of `σ`. -/
def recordPositions {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter (IsRecord σ)

/-- Definition 2.1: `rec σ`, the number of records of `σ`. -/
def rec {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := (recordPositions σ).card

/-- Definition 2.1: `srec σ`, the sum of the (one-based) positions of the records of `σ`. -/
def srec {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := ∑ j ∈ recordPositions σ, (j.val + 1)

/-- Definition 2.1: the generating function `T_n(q) = ∑_{σ ∈ 𝔖_n} q^{rec σ}`. -/
def recGF (n : ℕ) : Polynomial ℕ := ∑ σ : Equiv.Perm (Fin n), Polynomial.X ^ rec σ

/-- Definition 2.1: the generating function `P_n(q) = ∑_{σ ∈ 𝔖_n} q^{srec σ}`. -/
def srecGF (n : ℕ) : Polynomial ℕ := ∑ σ : Equiv.Perm (Fin n), Polynomial.X ^ srec σ

/-- Definition 2.1: `X_k(σ)`, equal to `1` if `k` (zero-based here) is the position of a record
of `σ` and to `0` otherwise. -/
def recordIndicator {n : ℕ} (k : Fin n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  if IsRecord σ k then 1 else 0

/-- `r_i(σ) = #{j < i : a_j > a_i}` (proof of Proposition 2.3 and Example 2.4). -/
def inversionCode {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (univ.filter fun j : Fin n => j < i ∧ σ i < σ j).card

/-- `c(n, k)`: the number of permutations of length `n` with `k` records (Introduction, (I)). -/
def c (n k : ℕ) : ℕ := (univ.filter fun σ : Equiv.Perm (Fin n) => rec σ = k).card

/-- Definition 2.5: `𝒞(n, k)`, the number of permutations of length `n` the sum of the
positions of whose records is `k`. -/
def bigC (n k : ℕ) : ℕ := (univ.filter fun σ : Equiv.Perm (Fin n) => srec σ = k).card

/-! ### The uniform law on the symmetric group -/

/-- The discrete σ-algebra on the symmetric group. -/
instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- The uniform law on `𝔖_n`. -/
def uniformPerm (n : ℕ) : MeasureTheory.Measure (Equiv.Perm (Fin n)) :=
  ProbabilityTheory.uniformOn Set.univ

/-! ### The rescaled functions `f_n` and `φ_n` (Introduction, (I) and (II)) -/

/-- `f_n(x)`: `c(n, ⌊n x⌋)` if `x ≥ 1/n`, and `c(n, 1)` otherwise (equation (2)). -/
def f (n : ℕ) (x : ℝ) : ℕ :=
  if (1 : ℝ) / n ≤ x then c n ⌊(n : ℝ) * x⌋₊ else c n 1

/-- `φ_n(x)`: `𝒞(n, 1)` if `x < 6/(n(n+1))`, `𝒞(n, n(n+1)/2)` if `x ≥ 1 - 2/(n(n+1))`, and
`𝒞(n, ⌊n(n+1)/2 · x⌋)` otherwise (equation (3)). For `n = 2` the first two cases overlap on
`[2/3, 1)`, where both give `1`; the first one is taken. -/
def φ (n : ℕ) (x : ℝ) : ℕ :=
  if x < 6 / ((n : ℝ) * (n + 1)) then bigC n 1
  else if 1 - 2 / ((n : ℝ) * (n + 1)) ≤ x then bigC n (n * (n + 1) / 2)
  else bigC n ⌊(n : ℝ) * (n + 1) / 2 * x⌋₊

/-! ### Conditions `(C_{k,n})` and the minimum `m(n, k)` (Definitions 4.3 and 4.4) -/

/-- Definition 4.3: the tuple `1 = v₁ < ⋯ < v_r ≤ n`, encoded as the set `S` of its entries,
satisfies `(C_{k,n})`: `S ⊆ {1, …, n}`, `1 ∈ S` and `∑_{v ∈ S} v = k` (then `r = #S ≤ n`). -/
def SatisfiesC (n k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Icc 1 n ∧ 1 ∈ S ∧ ∑ v ∈ S, v = k

/-- Definition 4.4: `m(n, k)`, the least product `v₁ ⋯ v_r` over the tuples satisfying
`(C_{k,n})`. Meaningful for `1 ≤ k ≤ n(n+1)/2`, `k ≠ 2`, `k ≠ n(n+1)/2 - 1`; junk value `0`
when no tuple satisfies `(C_{k,n})`. -/
def m (n k : ℕ) : ℕ := sInf ((fun S : Finset ℕ => ∏ v ∈ S, v) '' {S | SatisfiesC n k S})

/-- `i₀(n, k)` (equation (16)): the greatest integer `i₀` such that
`k - 1 ≥ n + (n - 1) + ⋯ + (n - i₀)`, searched in `0, …, n - 1`; junk value `0` when
`k - 1 < n`. -/
def i₀ (n k : ℕ) : ℕ :=
  Nat.findGreatest (fun i => ∑ t ∈ range (i + 1), (n - t) ≤ k - 1) (n - 1)

/-! ### Temme's quantities (Section 5) -/

/-- `ϕ(u) = ln((u+1)(u+2)⋯(u+n)) - m ln u` (equation (23)). -/
def temmePhi (n m : ℕ) (u : ℝ) : ℝ :=
  Real.log (∏ j ∈ Icc 1 n, (u + j)) - m * Real.log u

/-- `ϕ''(u) = m/u² - ∑_{j=1}^n 1/(u+j)²`, the second derivative of `temmePhi n m` for `u > 0`. -/
def temmePhi'' (n m : ℕ) (u : ℝ) : ℝ :=
  m / u ^ 2 - ∑ j ∈ Icc 1 n, 1 / (u + j) ^ 2

/-- `u₁`: the positive solution of `ϕ'(u) = 0`, that is `∑_{j=1}^n 1/(u+j) = m/u`, unique for
`1 ≤ m < n`. Defined as the supremum of the positive solutions (junk value `0` when there is
none). -/
def temmeU₁ (n m : ℕ) : ℝ :=
  sSup {u : ℝ | 0 < u ∧ ∑ j ∈ Icc 1 n, 1 / (u + j) = m / u}

/-- `t₁ = m/(n - m)`. -/
def temmeT₁ (n m : ℕ) : ℝ := (m : ℝ) / ((n : ℝ) - m)

/-- `B = ϕ(u₁) - n ln(1 + t₁) + m ln t₁`. -/
def temmeB (n m : ℕ) : ℝ :=
  temmePhi n m (temmeU₁ n m) - n * Real.log (1 + temmeT₁ n m) + m * Real.log (temmeT₁ n m)

/-- `g(t₁) = u₁⁻¹ [m(n - m)/(n ϕ''(u₁))]^{1/2}`. -/
def temmeG (n m : ℕ) : ℝ :=
  (temmeU₁ n m)⁻¹ * Real.sqrt ((m : ℝ) * ((n : ℝ) - m) / (n * temmePhi'' n m (temmeU₁ n m)))

/-- The expression `e^B g(t₁) binom(n, m)` of Theorem 5.1, which the paper presents as Temme's
approximation of `c(n, m)`. As written, `ϕ` is built from `∏_{j=1}^n (u+j)`, whose coefficient of
`u^m` is `c(n+1, m+1)` (Proposition 2.6), so the expression concerns `c(n+1, m+1)` rather than
`c(n, m)`; Proposition 5.2 is stated for the expression as written. -/
def temmeApprox (n m : ℕ) : ℝ :=
  Real.exp (temmeB n m) * temmeG n m * (n.choose m : ℝ)

end

end PermutationRecords
