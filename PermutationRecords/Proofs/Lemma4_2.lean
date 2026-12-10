module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Proposition2_3

/-!
# Proof of Lemma 4.2

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Lemma4_2

open PermutationRecords
open Proposition2_3

/-- Lemma 4.2. -/
theorem main (n k : ℕ) (hn : 1 ≤ n) :
    (uniformPerm n).real {σ | srec σ = k} = (bigC n k : ℝ) / n.factorial ∧
      (bigC n k : ℝ) / n.factorial =
        ∑ S ∈ (Icc 1 n).powerset with 1 ∈ S ∧ ∑ v ∈ S, v = k,
          (∏ v ∈ S, (1 : ℝ) / v) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v) := by
  classical
  have hreal : (uniformPerm n).real {σ | srec σ = k} = (bigC n k : ℝ) / n.factorial := by
    have hfin : (Set.toFinite {σ : Equiv.Perm (Fin n) | srec σ = k}).toFinset =
        univ.filter fun σ : Equiv.Perm (Fin n) => srec σ = k := by
      ext σ
      simp
    rw [uniformPerm_real, hfin]
    rfl
  refine ⟨hreal, ?_⟩
  have hc : bigC n k = ∑ T ∈ (univ : Finset (Fin n)).powerset with
      (⟨0, hn⟩ : Fin n) ∈ T ∧ ∑ j ∈ T, (j.val + 1) = k,
      ∏ j ∈ (univ : Finset (Fin n)) \ T, (j : ℕ) := by
    change (univ.filter fun σ : Equiv.Perm (Fin n) =>
      (∑ j ∈ recordPositions σ, (j.val + 1)) = k).card = _
    exact card_recordPredicate_eq_sum hn
      (fun T : Finset (Fin n) => ∑ j ∈ T, (j.val + 1) = k)
  rw [hc]
  simp only [Nat.cast_sum, Nat.cast_prod, Finset.sum_div]
  apply Finset.sum_bij (fun T _ => toOneBased T)
  · intro T hT
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hT ⊢
    refine ⟨toOneBased_subset T, (one_mem_toOneBased_iff hn T).mpr hT.1, ?_⟩
    simpa using hT.2
  · intro T hT U hU h
    exact toOneBased_injective h
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    have hSsub : S ⊆ Icc 1 n := hS.1
    let toZero := fun u : {x // x ∈ S} =>
      (⟨u.val - 1, by have hu := mem_Icc.mp (hSsub u.property); omega⟩ : Fin n)
    let T : Finset (Fin n) := S.attach.image toZero
    have hTS : toOneBased T = S := by
      ext v
      constructor
      · intro hv
        obtain ⟨j, hj, hjv⟩ := mem_toOneBased.mp hv
        change j ∈ S.attach.image toZero at hj
        obtain ⟨u, hu, huj⟩ := mem_image.mp hj
        have huj' : j.val = u.val - 1 := by rw [← huj]
        have huIcc := mem_Icc.mp (hSsub u.property)
        have huv : u.val = v := by omega
        simpa [huv] using u.property
      · intro hv
        have hvIcc := mem_Icc.mp (hSsub hv)
        let u : {x // x ∈ S} := ⟨v, hv⟩
        apply mem_toOneBased.mpr
        refine ⟨toZero u, mem_image.mpr ⟨u, mem_attach S u, rfl⟩, ?_⟩
        change v - 1 + 1 = v
        omega
    refine ⟨T, ?_, hTS⟩
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _), ?_, ?_⟩
    · apply (one_mem_toOneBased_iff hn T).mp
      rw [hTS]
      exact hS.2.1
    · rw [← sum_toOneBased T, hTS]
      exact hS.2.2
  · intro T hT
    rw [record_weight (toOneBased_subset T), prod_toOneBased_compl]

end PermutationRecords.Proofs.Lemma4_2

