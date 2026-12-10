module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Example2_2
public import PermutationRecords.Proofs.Proposition2_3
public import PermutationRecords.Proofs.Example2_4
public import PermutationRecords.Proofs.Proposition2_6
public import PermutationRecords.Proofs.Theorem3_1
public import PermutationRecords.Proofs.Lemma3_2
public import PermutationRecords.Proofs.Lemma3_3
public import PermutationRecords.Proofs.Theorem4_1
public import PermutationRecords.Proofs.Lemma4_2
public import PermutationRecords.Proofs.Proposition4_5
public import PermutationRecords.Proofs.Proposition4_6
public import PermutationRecords.Proofs.Lemma4_7
public import PermutationRecords.Proofs.Lemma4_8
public import PermutationRecords.Proofs.Proposition4_9
public import PermutationRecords.Proofs.Lemma4_10
public import PermutationRecords.Proofs.Proposition4_11
public import PermutationRecords.Proofs.Lemma4_12
public import PermutationRecords.Proofs.Proposition5_2
public import PermutationRecords.Proofs.Lemma5_3

/-!
# Statements of the numbered results of *Asymptotic behavior of permutation records*

The numbered results of I. Kortchemski, *Asymptotic behavior of permutation records*
(arXiv:0804.0446v3), in the paper's order, stated with the definitions of
`PermutationRecords.Defs`. Definitions 2.1, 2.5, 4.3 and 4.4 are definitions there
(`IsRecord`, `rec`, `srec`, `recGF`, `srecGF`, `recordIndicator`, `bigC`, `SatisfiesC`, `m`).
Theorem 5.1 (Temme) is a cited result, not formalized. Lemma 4.7 is formalized in a corrected
form. Section 4 assumes `n ≥ 4` from Proposition 4.6 on, as the paper does ("`n` will be
considered as an integer greater than 3").

Conventions: permutations of length `n` are `Equiv.Perm (Fin n)`, with zero-based positions and
values; probabilities are under `uniformPerm n`, the uniform law on `𝔖_n`.

Each proof refers to the declarations of the matching module `PermutationRecords.Proofs.*`,
where the proof is developed.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords

/-! ### Section 2 -/

/-- Example 2.2: `σ = 4, 7, 5, 1, 6, 8, 2, 3` has the records `4, 7, 8`, so `rec σ = 3`, and
`srec σ = 1 + 2 + 6 = 9`. -/
theorem example_2_2 :
    (recordPositions examplePerm).image (fun j => (examplePerm j).val + 1) = {4, 7, 8} ∧
      rec examplePerm = 3 ∧ srec examplePerm = 9 := by
  exact Proofs.Example2_2.main

/-- Proposition 2.3 (Rényi): under the uniform law on `𝔖_n`, the record indicators
`X_1, …, X_n` are independent, and `P(X_k = 1) = 1/k` (position `k` is `Fin n` index `k - 1`). -/
theorem proposition_2_3 (n : ℕ) (hn : 1 ≤ n) :
    ProbabilityTheory.iIndepFun (fun k : Fin n => recordIndicator k) (uniformPerm n) ∧
      ∀ k : Fin n, (uniformPerm n).real {σ | recordIndicator k σ = 1} = 1 / ((k : ℝ) + 1) := by
  exact Proofs.Proposition2_3.main n hn

/-- Example 2.4: the image of `4, 7, 5, 1, 6, 8, 2, 3` by `σ ↦ (r_1(σ), …, r_n(σ))` is
`(0, 0, 1, 3, 1, 0, 5, 5)`. -/
theorem example_2_4 : (fun i => inversionCode examplePerm i) = ![0, 0, 1, 3, 1, 0, 5, 5] := by
  exact Proofs.Example2_4.main

/-- Proposition 2.6: `T_n(q) = q(q+1)⋯(q+n-1) = ∑_k c(n,k) q^k` and
`P_n(q) = q(q²+1)(q³+2)⋯(qⁿ+n-1) = ∑_k 𝒞(n,k) q^k`. -/
theorem proposition_2_6 (n : ℕ) (hn : 1 ≤ n) :
    recGF n = ∏ i ∈ range n, (Polynomial.X + Polynomial.C i) ∧
      (∀ k, (recGF n).coeff k = c n k) ∧
      srecGF n = ∏ i ∈ range n, (Polynomial.X ^ (i + 1) + Polynomial.C i) ∧
      ∀ k, (srecGF n).coeff k = bigC n k := by
  exact Proofs.Proposition2_6.main n hn

/-! ### Section 3 -/

/-- Theorem 3.1: there is a constant `C` such that for every `n ≥ 2`,
`sup_{x ∈ [0,1]} |ln f_n(x) / (n ln n) - (1 - x)| ≤ C / ln n`. -/
theorem theorem_3_1 :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (f n x) / (n * Real.log n) - (1 - x)| ≤ C / Real.log n := by
  exact Proofs.Theorem3_1.main_of (fun n hn x hx => Proofs.Lemma3_3.main n hn x hx)

/-- Lemma 3.2: `P(rec = k) = c(n,k)/n!` equals the sum, over `1 = v₁ < ⋯ < v_k ≤ n`, of
`1/(v₁⋯v_k) · (1 - 1/v_{k+1})⋯(1 - 1/v_n)`, where `v_{k+1} < ⋯ < v_n` are the other elements of
`{1, …, n}`. -/
theorem lemma_3_2 (n k : ℕ) (hn : 1 ≤ n) :
    (uniformPerm n).real {σ | rec σ = k} = (c n k : ℝ) / n.factorial ∧
      (c n k : ℝ) / n.factorial =
        ∑ S ∈ (Icc 1 n).powerset with 1 ∈ S ∧ S.card = k,
          (∏ v ∈ S, (1 : ℝ) / v) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v) := by
  exact Proofs.Lemma3_2.main n k hn

/-- Lemma 3.3: for `x ∈ [1/n, 1]` and `k = ⌊n x⌋`,
`(n - k)! / (n · n!) ≤ P(rec = k) ≤ 2ⁿ / k!`. -/
theorem lemma_3_3 (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (1 / (n : ℝ)) 1) :
    ((n - ⌊(n : ℝ) * x⌋₊).factorial : ℝ) / (n * n.factorial) ≤
        (uniformPerm n).real {σ | rec σ = ⌊(n : ℝ) * x⌋₊} ∧
      (uniformPerm n).real {σ | rec σ = ⌊(n : ℝ) * x⌋₊} ≤
        2 ^ n / (⌊(n : ℝ) * x⌋₊.factorial : ℝ) := by
  exact Proofs.Lemma3_3.main n hn x hx

/-! ### Section 4 -/

/-- Theorem 4.1: there is a constant `C̃` such that for every `n ≥ 2`,
`sup_{x ∈ [0,1]} |ln φ_n(x) / (n ln n) - √(1 - x)| ≤ C̃ / ln n`. -/
theorem theorem_4_1 :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (φ n x) / (n * Real.log n) - Real.sqrt (1 - x)| ≤ C / Real.log n := by
  exact Proofs.Theorem4_1.main_of (fun n k hn hk hkn => Proofs.Proposition4_6.main n k hn hk hkn)
    (fun n k hn hk hkN hkN1 => Proofs.Proposition4_11.main n k hn hk hkN hkN1)

/-- Lemma 4.2: `P(srec = k) = 𝒞(n,k)/n!` equals the sum, over `1 = v₁ < ⋯ < v_r ≤ n` with
`v₁ + ⋯ + v_r = k`, of `1/(v₁⋯v_r) · (1 - 1/v_{r+1})⋯(1 - 1/v_n)`, where
`v_{r+1} < ⋯ < v_n` are the other elements of `{1, …, n}`. -/
theorem lemma_4_2 (n k : ℕ) (hn : 1 ≤ n) :
    (uniformPerm n).real {σ | srec σ = k} = (bigC n k : ℝ) / n.factorial ∧
      (bigC n k : ℝ) / n.factorial =
        ∑ S ∈ (Icc 1 n).powerset with 1 ∈ S ∧ ∑ v ∈ S, v = k,
          (∏ v ∈ S, (1 : ℝ) / v) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v) := by
  exact Proofs.Lemma4_2.main n k hn

/-- Proposition 4.5: for `1 ≤ k ≤ n(n+1)/2`, `k ≠ 2`, `k ≠ n(n+1)/2 - 1`,
`1/(n m(n,k)) ≤ P(srec = k) ≤ 2ⁿ / m(n,k)`. -/
theorem proposition_4_5 (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkN : k ≤ n * (n + 1) / 2)
    (hk2 : k ≠ 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    1 / ((n : ℝ) * m n k) ≤ (uniformPerm n).real {σ | srec σ = k} ∧
      (uniformPerm n).real {σ | srec σ = k} ≤ 2 ^ n / (m n k : ℝ) := by
  exact Proofs.Proposition4_5.main n k hn hk hkN hk2 hkN1

/-- Proposition 4.6: for `3 ≤ k ≤ n`, `n! / ((k-1) n) ≤ 𝒞(n,k) ≤ 2ⁿ n! / (k-1)`. -/
theorem proposition_4_6 (n k : ℕ) (hn : 4 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) :
    (n.factorial : ℝ) / (((k : ℝ) - 1) * n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * n.factorial / ((k : ℝ) - 1) := by
  exact Proofs.Proposition4_6.main n k hn hk hkn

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
  exact Proofs.Lemma4_7.main n k hn hk hk' S hS hmin

/-- Lemma 4.8: for `n + 1 ≤ k < n(n-1)/2`,
`Γ(n+1)/Γ(n-i₀) ≤ m(n,k) ≤ Γ(n+1)/Γ(n-i₀) · eⁿ`. -/
theorem lemma_4_8 (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k) (hk' : k < n * (n - 1) / 2) :
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) ≤ m n k ∧
      (m n k : ℝ) ≤
        Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) * Real.exp n := by
  exact Proofs.Lemma4_8.main n k hn hk hk'

/-- Proposition 4.9: for `n + 1 ≤ k < n(n-1)/2`,
`Γ(n-i₀)/(n eⁿ) ≤ 𝒞(n,k) ≤ 2ⁿ Γ(n-i₀)`. -/
theorem proposition_4_9 (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k) (hk' : k < n * (n - 1) / 2) :
    Real.Gamma ((n : ℝ) - i₀ n k) / (n * Real.exp n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * Real.Gamma ((n : ℝ) - i₀ n k) := by
  exact Proofs.Proposition4_9.main n k hn hk hk'

/-- Lemma 4.10: for `n(n-1)/2 ≤ k ≤ n(n+1)/2`, `k ≠ n(n+1)/2 - 1`,
`Γ(n+1)/Γ(n-i₀) ≤ m(n,k) ≤ Γ(n+1)/Γ(n-i₀) · eⁿ`. -/
theorem lemma_4_10 (n k : ℕ) (hn : 4 ≤ n) (hk : n * (n - 1) / 2 ≤ k)
    (hkN : k ≤ n * (n + 1) / 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) ≤ m n k ∧
      (m n k : ℝ) ≤
        Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) * Real.exp n := by
  exact Proofs.Lemma4_10.main n k hn hk hkN hkN1

/-- Proposition 4.11: for `n + 1 ≤ k ≤ n(n+1)/2`, `k ≠ n(n+1)/2 - 1`,
`Γ(n-i₀)/(n eⁿ) ≤ 𝒞(n,k) ≤ 2ⁿ Γ(n-i₀)`. -/
theorem proposition_4_11 (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k)
    (hkN : k ≤ n * (n + 1) / 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    Real.Gamma ((n : ℝ) - i₀ n k) / (n * Real.exp n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * Real.Gamma ((n : ℝ) - i₀ n k) := by
  exact Proofs.Proposition4_11.main n k hn hk hkN hkN1

/-- Lemma 4.12: for `n ≥ 4` and `x ∈ [2/n, 1 - 2/(n(n+1))]`, with `k = ⌊x n(n+1)/2⌋`,
`|n - i₀(n,k) - n √(1-x)| ≤ 3`. -/
theorem lemma_4_12 (n : ℕ) (hn : 4 ≤ n) (x : ℝ)
    (hx : x ∈ Set.Icc (2 / (n : ℝ)) (1 - 2 / ((n : ℝ) * (n + 1)))) :
    |(n : ℝ) - i₀ n ⌊(n : ℝ) * (n + 1) / 2 * x⌋₊ - n * Real.sqrt (1 - x)| ≤ 3 := by
  exact Proofs.Lemma4_12.main n hn x hx

/-! ### Section 5 (appendix) -/

/-- Proposition 5.2: for `0 < x < 1` and `m = ⌊n x⌋`,
`ln(e^B g(t₁) binom(n, m)) / (n ln n) → 1 - x` as `n → ∞`. -/
theorem proposition_5_2 (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Real.log (temmeApprox n ⌊(n : ℝ) * x⌋₊) / (n * Real.log n))
      atTop (𝓝 (1 - x)) := by
  exact Proofs.Proposition5_2.main x hx

/-- Lemma 5.3: for `0 < x < 1` and `m = ⌊n x⌋`, for `n` large enough,
`x²/(6(4/3 - x)) ≤ u₁/n ≤ x/(1-x) + 1/n`. -/
theorem lemma_5_3 (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      x ^ 2 / (6 * (4 / 3 - x)) ≤ temmeU₁ n ⌊(n : ℝ) * x⌋₊ / n ∧
        temmeU₁ n ⌊(n : ℝ) * x⌋₊ / n ≤ x / (1 - x) + 1 / n := by
  exact Proofs.Lemma5_3.main x hx

end PermutationRecords
