module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Proposition2_3

/-!
# Proof of Proposition 2.6

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Proposition2_6

open PermutationRecords
open Proposition2_3

/-- The number-of-records generating function is a product of record weights. -/
theorem recGF_eq_sum_prod (n : ℕ) :
    recGF n = ∑ σ : Equiv.Perm (Fin n), ∏ i,
      (if IsRecord σ i then Polynomial.X else 1) := by
  unfold recGF
  apply Finset.sum_congr rfl
  intro σ hσ
  calc
    Polynomial.X ^ rec σ = ∏ _i ∈ recordPositions σ, Polynomial.X := by simp [rec]
    _ = ∏ i, (if i ∈ recordPositions σ then Polynomial.X else 1) :=
      (Fintype.prod_ite_mem _ _).symm
    _ = ∏ i, (if IsRecord σ i then Polynomial.X else 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [recordPositions]

/-- The sum-of-record-positions generating function is a product of record weights. -/
theorem srecGF_eq_sum_prod (n : ℕ) :
    srecGF n = ∑ σ : Equiv.Perm (Fin n), ∏ i,
      (if IsRecord σ i then Polynomial.X ^ ((i : ℕ) + 1) else 1) := by
  unfold srecGF
  apply Finset.sum_congr rfl
  intro σ hσ
  calc
    Polynomial.X ^ srec σ = ∏ i ∈ recordPositions σ, Polynomial.X ^ ((i : ℕ) + 1) := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
    _ = ∏ i, (if i ∈ recordPositions σ then Polynomial.X ^ ((i : ℕ) + 1) else 1) :=
      (Fintype.prod_ite_mem _ _).symm
    _ = ∏ i, (if IsRecord σ i then Polynomial.X ^ ((i : ℕ) + 1) else 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [recordPositions]

/-- Proposition 2.6. -/
theorem main (n : ℕ) (hn : 1 ≤ n) :
    recGF n = ∏ i ∈ range n, (Polynomial.X + Polynomial.C i) ∧
      (∀ k, (recGF n).coeff k = c n k) ∧
      srecGF n = ∏ i ∈ range n, (Polynomial.X ^ (i + 1) + Polynomial.C i) ∧
      ∀ k, (srecGF n).coeff k = bigC n k := by
  have _hn := hn
  classical
  have hrec : recGF n = ∏ i : Fin n, (Polynomial.X + Polynomial.C (i : ℕ)) := by
    rw [recGF_eq_sum_prod, sum_recordWeights]
    apply Finset.prod_congr rfl
    intro i hi
    simp
  have hsrec : srecGF n = ∏ i : Fin n,
      (Polynomial.X ^ ((i : ℕ) + 1) + Polynomial.C (i : ℕ)) := by
    rw [srecGF_eq_sum_prod, sum_recordWeights]
    apply Finset.prod_congr rfl
    intro i hi
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrec, Finset.prod_fin_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  · intro k
    rw [recGF, c, Polynomial.finsetSum_coeff, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro σ hσ
    simpa only [eq_comm] using (Polynomial.coeff_X_pow (R := ℕ) (rec σ) k)
  · rw [hsrec, Finset.prod_fin_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  · intro k
    rw [srecGF, bigC, Polynomial.finsetSum_coeff, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro σ hσ
    simpa only [eq_comm] using (Polynomial.coeff_X_pow (R := ℕ) (srec σ) k)

end PermutationRecords.Proofs.Proposition2_6

