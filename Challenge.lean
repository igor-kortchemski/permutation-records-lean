module

-- Mathlib modules only.
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Numbered results of *Asymptotic behavior of permutation records*

This file restates, importing only Mathlib, the numbered results of I. Kortchemski, *Asymptotic
behavior of permutation records* (arXiv:0804.0446v3; J. Combin. Theory Ser. A 116 (2009)), as
formalized in the `PermutationRecords` library, together with every definition they reach. A
checker compares this text mechanically with the formalization. Theorem 5.1 (Temme, a cited
result; Theorem A.1 in the journal) is not formalized; Proposition 5.2 and Lemma 5.3 are
Proposition A.2 and Lemma A.3 in the journal. Lemma 4.7 is stated in a corrected form (see its
docstring).

Conventions: permutations of length `n` are `Equiv.Perm (Fin n)`, with zero-based positions and
values; probabilities are under `uniformPerm n`, the uniform law on `𝔖_n`; an increasing tuple
`1 = v₁ < ⋯ < v_r ≤ n` is the finite set of its entries.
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

open Finset Filter Topology

namespace PermutationRecords

/-! ### Section 2 -/

/-- Example 2.2: `σ = 4, 7, 5, 1, 6, 8, 2, 3` has the records `4, 7, 8`, so `rec σ = 3`, and
`srec σ = 1 + 2 + 6 = 9`. -/
theorem example_2_2 :
    (recordPositions examplePerm).image (fun j => (examplePerm j).val + 1) = {4, 7, 8} ∧
      rec examplePerm = 3 ∧ srec examplePerm = 9 := by
  sorry

/-- Proposition 2.3 (Rényi): under the uniform law on `𝔖_n`, the record indicators
`X_1, …, X_n` are independent, and `P(X_k = 1) = 1/k` (position `k` is `Fin n` index `k - 1`). -/
theorem proposition_2_3 (n : ℕ) (hn : 1 ≤ n) :
    ProbabilityTheory.iIndepFun (fun k : Fin n => recordIndicator k) (uniformPerm n) ∧
      ∀ k : Fin n, (uniformPerm n).real {σ | recordIndicator k σ = 1} = 1 / ((k : ℝ) + 1) := by
  sorry

/-- Example 2.4: the image of `4, 7, 5, 1, 6, 8, 2, 3` by `σ ↦ (r_1(σ), …, r_n(σ))` is
`(0, 0, 1, 3, 1, 0, 5, 5)`. -/
theorem example_2_4 : (fun i => inversionCode examplePerm i) = ![0, 0, 1, 3, 1, 0, 5, 5] := by
  sorry

/-- Proposition 2.6: `T_n(q) = q(q+1)⋯(q+n-1) = ∑_k c(n,k) q^k` and
`P_n(q) = q(q²+1)(q³+2)⋯(qⁿ+n-1) = ∑_k 𝒞(n,k) q^k`. -/
theorem proposition_2_6 (n : ℕ) (hn : 1 ≤ n) :
    recGF n = ∏ i ∈ range n, (Polynomial.X + Polynomial.C i) ∧
      (∀ k, (recGF n).coeff k = c n k) ∧
      srecGF n = ∏ i ∈ range n, (Polynomial.X ^ (i + 1) + Polynomial.C i) ∧
      ∀ k, (srecGF n).coeff k = bigC n k := by
  sorry

/-! ### Section 3 -/

/-- Theorem 3.1: there is a constant `C` such that for every `n ≥ 2`,
`sup_{x ∈ [0,1]} |ln f_n(x) / (n ln n) - (1 - x)| ≤ C / ln n`. -/
theorem theorem_3_1 :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (f n x) / (n * Real.log n) - (1 - x)| ≤ C / Real.log n := by
  sorry

/-- Lemma 3.2: `P(rec = k) = c(n,k)/n!` equals the sum, over `1 = v₁ < ⋯ < v_k ≤ n`, of
`1/(v₁⋯v_k) · (1 - 1/v_{k+1})⋯(1 - 1/v_n)`, where `v_{k+1} < ⋯ < v_n` are the other elements of
`{1, …, n}`. -/
theorem lemma_3_2 (n k : ℕ) (hn : 1 ≤ n) :
    (uniformPerm n).real {σ | rec σ = k} = (c n k : ℝ) / n.factorial ∧
      (c n k : ℝ) / n.factorial =
        ∑ S ∈ (Icc 1 n).powerset with 1 ∈ S ∧ S.card = k,
          (∏ v ∈ S, (1 : ℝ) / v) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v) := by
  sorry

/-- Lemma 3.3: for `x ∈ [1/n, 1]` and `k = ⌊n x⌋`,
`(n - k)! / (n · n!) ≤ P(rec = k) ≤ 2ⁿ / k!`. -/
theorem lemma_3_3 (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (1 / (n : ℝ)) 1) :
    ((n - ⌊(n : ℝ) * x⌋₊).factorial : ℝ) / (n * n.factorial) ≤
        (uniformPerm n).real {σ | rec σ = ⌊(n : ℝ) * x⌋₊} ∧
      (uniformPerm n).real {σ | rec σ = ⌊(n : ℝ) * x⌋₊} ≤
        2 ^ n / (⌊(n : ℝ) * x⌋₊.factorial : ℝ) := by
  sorry

/-! ### Section 4 -/

/-- Theorem 4.1: there is a constant `C̃` such that for every `n ≥ 2`,
`sup_{x ∈ [0,1]} |ln φ_n(x) / (n ln n) - √(1 - x)| ≤ C̃ / ln n`. -/
theorem theorem_4_1 :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (φ n x) / (n * Real.log n) - Real.sqrt (1 - x)| ≤ C / Real.log n := by
  sorry

/-- Lemma 4.2: `P(srec = k) = 𝒞(n,k)/n!` equals the sum, over `1 = v₁ < ⋯ < v_r ≤ n` with
`v₁ + ⋯ + v_r = k`, of `1/(v₁⋯v_r) · (1 - 1/v_{r+1})⋯(1 - 1/v_n)`, where
`v_{r+1} < ⋯ < v_n` are the other elements of `{1, …, n}`. -/
theorem lemma_4_2 (n k : ℕ) (hn : 1 ≤ n) :
    (uniformPerm n).real {σ | srec σ = k} = (bigC n k : ℝ) / n.factorial ∧
      (bigC n k : ℝ) / n.factorial =
        ∑ S ∈ (Icc 1 n).powerset with 1 ∈ S ∧ ∑ v ∈ S, v = k,
          (∏ v ∈ S, (1 : ℝ) / v) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v) := by
  sorry

/-- Proposition 4.5: for `1 ≤ k ≤ n(n+1)/2`, `k ≠ 2`, `k ≠ n(n+1)/2 - 1`,
`1/(n m(n,k)) ≤ P(srec = k) ≤ 2ⁿ / m(n,k)`. -/
theorem proposition_4_5 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkN : k ≤ n * (n + 1) / 2)
    (hk2 : k ≠ 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    1 / ((n : ℝ) * m n k) ≤ (uniformPerm n).real {σ | srec σ = k} ∧
      (uniformPerm n).real {σ | srec σ = k} ≤ 2 ^ n / (m n k : ℝ) := by
  sorry

/-- Proposition 4.6: for `3 ≤ k ≤ n`, `n! / ((k-1) n) ≤ 𝒞(n,k) ≤ 2ⁿ n! / (k-1)`. -/
theorem proposition_4_6 (n k : ℕ) (hn : 4 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) :
    (n.factorial : ℝ) / (((k : ℝ) - 1) * n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * n.factorial / ((k : ℝ) - 1) := by
  sorry

/-- Lemma 4.7 (corrected): let `n + 1 ≤ k < n(n-1)/2`, let `S = {v₁, …, v_r}` realise the
minimum `m(n,k)`, and let `i₀ = i₀(n,k)`. If the remainder
`k - 1 - (n + (n-1) + ⋯ + (n-i₀))` is not `1`, then `n - i ∈ S` for every `0 ≤ i ≤ i₀`; in every
case, `n - i ∈ S` for every `0 ≤ i < i₀`. (As printed, the lemma claims `n - i ∈ S` for every
`i ≤ i₀` without the condition on the remainder; it fails for `n = 6`, `k = 8`, whose only
minimiser is `{1, 2, 5}`.) -/
theorem lemma_4_7 (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k) (hk' : k < n * (n - 1) / 2)
    (S : Finset ℕ) (hS : SatisfiesC n k S) (hmin : ∏ v ∈ S, v = m n k) :
    (k - 1 - ∑ t ∈ range (i₀ n k + 1), (n - t) ≠ 1 → ∀ i ≤ i₀ n k, n - i ∈ S) ∧
      ∀ i < i₀ n k, n - i ∈ S := by
  sorry

/-- Lemma 4.8: for `n + 1 ≤ k < n(n-1)/2`,
`Γ(n+1)/Γ(n-i₀) ≤ m(n,k) ≤ Γ(n+1)/Γ(n-i₀) · eⁿ`. -/
theorem lemma_4_8 (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k) (hk' : k < n * (n - 1) / 2) :
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) ≤ m n k ∧
      (m n k : ℝ) ≤
        Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) * Real.exp n := by
  sorry

/-- Proposition 4.9: for `n + 1 ≤ k < n(n-1)/2`,
`Γ(n-i₀)/(n eⁿ) ≤ 𝒞(n,k) ≤ 2ⁿ Γ(n-i₀)`. -/
theorem proposition_4_9 (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k) (hk' : k < n * (n - 1) / 2) :
    Real.Gamma ((n : ℝ) - i₀ n k) / (n * Real.exp n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * Real.Gamma ((n : ℝ) - i₀ n k) := by
  sorry

/-- Lemma 4.10: for `n(n-1)/2 ≤ k ≤ n(n+1)/2`, `k ≠ n(n+1)/2 - 1`,
`Γ(n+1)/Γ(n-i₀) ≤ m(n,k) ≤ Γ(n+1)/Γ(n-i₀) · eⁿ`. -/
theorem lemma_4_10 (n k : ℕ) (hn : 4 ≤ n) (hk : n * (n - 1) / 2 ≤ k)
    (hkN : k ≤ n * (n + 1) / 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) ≤ m n k ∧
      (m n k : ℝ) ≤
        Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) * Real.exp n := by
  sorry

/-- Proposition 4.11: for `n + 1 ≤ k ≤ n(n+1)/2`, `k ≠ n(n+1)/2 - 1`,
`Γ(n-i₀)/(n eⁿ) ≤ 𝒞(n,k) ≤ 2ⁿ Γ(n-i₀)`. -/
theorem proposition_4_11 (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k)
    (hkN : k ≤ n * (n + 1) / 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    Real.Gamma ((n : ℝ) - i₀ n k) / (n * Real.exp n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * Real.Gamma ((n : ℝ) - i₀ n k) := by
  sorry

/-- Lemma 4.12: for `n ≥ 4` and `x ∈ [2/n, 1 - 2/(n(n+1))]`, with `k = ⌊x n(n+1)/2⌋`,
`|n - i₀(n,k) - n √(1-x)| ≤ 3`. -/
theorem lemma_4_12 (n : ℕ) (hn : 4 ≤ n) (x : ℝ)
    (hx : x ∈ Set.Icc (2 / (n : ℝ)) (1 - 2 / ((n : ℝ) * (n + 1)))) :
    |(n : ℝ) - i₀ n ⌊(n : ℝ) * (n + 1) / 2 * x⌋₊ - n * Real.sqrt (1 - x)| ≤ 3 := by
  sorry

/-! ### Section 5 (appendix) -/

/-- Proposition 5.2: for `0 < x < 1` and `m = ⌊n x⌋`,
`ln(e^B g(t₁) binom(n, m)) / (n ln n) → 1 - x` as `n → ∞`. -/
theorem proposition_5_2 (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Real.log (temmeApprox n ⌊(n : ℝ) * x⌋₊) / (n * Real.log n))
      atTop (𝓝 (1 - x)) := by
  sorry

/-- Lemma 5.3: for `0 < x < 1` and `m = ⌊n x⌋`, for `n` large enough,
`x²/(6(4/3 - x)) ≤ u₁/n ≤ x/(1-x) + 1/n`. -/
theorem lemma_5_3 (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      x ^ 2 / (6 * (4 / 3 - x)) ≤ temmeU₁ n ⌊(n : ℝ) * x⌋₊ / n ∧
        temmeU₁ n ⌊(n : ℝ) * x⌋₊ / n ≤ x / (1 - x) + 1 / n := by
  sorry

end PermutationRecords
