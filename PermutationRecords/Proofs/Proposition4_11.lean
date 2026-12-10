module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Proposition4_9
public import PermutationRecords.Proofs.Lemma4_10

/-!
# Proof of Proposition 4.11

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Proposition4_11

open PermutationRecords

/-- Proposition 4.11. -/
theorem main (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k)
    (hkN : k ≤ n * (n + 1) / 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    Real.Gamma ((n : ℝ) - i₀ n k) / (n * Real.exp n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * Real.Gamma ((n : ℝ) - i₀ n k) := by
  by_cases hk' : k < n * (n - 1) / 2
  · exact Proposition4_9.main n k hn hk hk'
  · exact Proposition4_9.main_of_gamma_bounds n k (by omega) (by omega) hkN (by omega) hkN1
      (Lemma4_10.main n k hn (by omega) hkN hkN1)

end PermutationRecords.Proofs.Proposition4_11
