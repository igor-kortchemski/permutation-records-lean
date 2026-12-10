module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Lemma3_3
public import PermutationRecords.Proofs.Lemma4_2

/-!
# Proof of Proposition 4.5

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Proposition4_5

open PermutationRecords

/-- Twice the sum of `{1, …, n}` is `n(n+1)`. -/
theorem two_mul_sum_Icc_one (n : ℕ) : 2 * ∑ v ∈ Icc 1 n, v = n * (n + 1) := by
  have h := Lemma4_8.sum_range_add_sum_Icc (s := 1) (n := n) (by omega)
  rw [Finset.sum_range_one, zero_add] at h
  have hG := Lemma4_8.sum_range_succ_mul_two n
  calc
    2 * ∑ v ∈ Icc 1 n, v = (∑ v ∈ range (n + 1), v) * 2 := by rw [h, Nat.mul_comm]
    _ = n * (n + 1) := hG.trans (Nat.mul_comm _ _)

/-- Twice the triangular number `n(n+1)/2` is `n(n+1)`. -/
theorem two_mul_triangular (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)

/-- Consecutive triangular numbers differ by `n+1`. -/
theorem triangular_succ (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h := two_mul_triangular n
  have h' := two_mul_triangular (n + 1)
  have hs : n + 1 + 1 = n + 2 := by omega
  simp only [hs] at h'
  have htw : 2 * ((n + 1) * (n + 2) / 2) =
      2 * (n * (n + 1) / 2 + (n + 1)) := by
    calc
      2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := h'
      _ = n * (n + 1) + 2 * (n + 1) := by ring
      _ = 2 * (n * (n + 1) / 2) + 2 * (n + 1) :=
        congrArg (fun z => z + 2 * (n + 1)) h.symm
      _ = 2 * (n * (n + 1) / 2 + (n + 1)) := by ring
  omega

/-- Every admissible integer has a tuple satisfying `(C_{k,n})`. -/
theorem exists_satisfiesC (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkN : k ≤ n * (n + 1) / 2) (hk2 : k ≠ 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    ∃ S, SatisfiesC n k S := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs : n + 1 + 1 = n + 2 := by omega
    simp only [hs] at *
    by_cases hkold : k ≤ n * (n + 1) / 2
    · by_cases hkbad : k = n * (n + 1) / 2 - 1
      · subst k
        have hn3 : 3 ≤ n := by
          by_contra h
          have hn' : n ≤ 2 := by omega
          interval_cases n <;> norm_num at *
        let S := ((Icc 1 (n + 1)).erase 2).erase n
        have h2 : (2 : ℕ) ∈ Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hnmem : n ∈ (Icc 1 (n + 1)).erase 2 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hsum2 := Finset.add_sum_erase (Icc 1 (n + 1)) (fun v : ℕ => v) h2
        have hsumn := Finset.add_sum_erase ((Icc 1 (n + 1)).erase 2) (fun v : ℕ => v) hnmem
        have htotal := two_mul_triangular (n + 1)
        have htotalOld := two_mul_triangular n
        have hSumTotal := two_mul_sum_Icc_one (n + 1)
        have hshift := triangular_succ n
        have hSumN : ∑ v ∈ Icc 1 (n + 1), v = (n + 1) * (n + 2) / 2 := by
          have htw : 2 * (∑ v ∈ Icc 1 (n + 1), v) = 2 * ((n + 1) * (n + 2) / 2) :=
            hSumTotal.trans htotal.symm
          omega
        refine ⟨S, ?_, ?_, ?_⟩
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        · simp only [S, Finset.mem_erase, Finset.mem_Icc]
          omega
        · dsimp only [S] at hsumn ⊢
          omega
      · have hnpos : 1 ≤ n := by
          by_contra h
          have hn0 : n = 0 := by omega
          subst n
          simp only [Nat.zero_add] at hkold
          omega
        obtain ⟨S, hsub, h1, hsum⟩ := ih hnpos hkold hkbad
        exact ⟨S, hsub.trans (Finset.Icc_subset_Icc_right (Nat.le_succ n)), h1, hsum⟩
    · by_cases hktop : k = (n + 1) * (n + 2) / 2
      · subst k
        have htotal := two_mul_triangular (n + 1)
        have hSumTotal := two_mul_sum_Icc_one (n + 1)
        have hSumN : ∑ v ∈ Icc 1 (n + 1), v = (n + 1) * (n + 2) / 2 := by
          have htw : 2 * (∑ v ∈ Icc 1 (n + 1), v) = 2 * ((n + 1) * (n + 2) / 2) :=
            hSumTotal.trans htotal.symm
          omega
        exact ⟨Icc 1 (n + 1), Finset.Subset.refl _,
          Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩, hSumN⟩
      · let d := (n + 1) * (n + 2) / 2 - k
        have hd : d ∈ Icc 1 (n + 1) := by
          have hshift := triangular_succ n
          simp only [d, Finset.mem_Icc]
          omega
        have hd1 : d ≠ 1 := by
          simp only [d]
          omega
        have hsum := Finset.add_sum_erase (Icc 1 (n + 1)) (fun v : ℕ => v) hd
        have htotal := two_mul_triangular (n + 1)
        have hSumTotal := two_mul_sum_Icc_one (n + 1)
        have hSumN : ∑ v ∈ Icc 1 (n + 1), v = (n + 1) * (n + 2) / 2 := by
          have htw : 2 * (∑ v ∈ Icc 1 (n + 1), v) = 2 * ((n + 1) * (n + 2) / 2) :=
            hSumTotal.trans htotal.symm
          omega
        refine ⟨(Icc 1 (n + 1)).erase d, Finset.erase_subset _ _, ?_, ?_⟩
        · exact Finset.mem_erase.mpr ⟨Ne.symm hd1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
        · have hddef : d + k = (n + 1) * (n + 2) / 2 := by
            dsimp only [d]
            omega
          omega

/-- Proposition 4.5. -/
theorem main (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkN : k ≤ n * (n + 1) / 2)
    (hk2 : k ≠ 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    1 / ((n : ℝ) * m n k) ≤ (uniformPerm n).real {σ | srec σ = k} ∧
      (uniformPerm n).real {σ | srec σ = k} ≤ 2 ^ n / (m n k : ℝ) := by
  classical
  have hprob := Lemma4_2.main n k hn
  rw [hprob.1, hprob.2]
  let F := (Icc 1 n).powerset.filter fun S => 1 ∈ S ∧ ∑ v ∈ S, v = k
  let w : Finset ℕ → ℝ := fun S =>
    (∏ v ∈ S, (1 : ℝ) / v) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v)
  change 1 / ((n : ℝ) * m n k) ≤ ∑ S ∈ F, w S ∧ ∑ S ∈ F, w S ≤ 2 ^ n / (m n k : ℝ)
  have hmem : ∀ S ∈ F, S ⊆ Icc 1 n ∧ 1 ∈ S ∧ ∑ v ∈ S, v = k := by
    intro S hS
    simpa only [F, Finset.mem_filter, Finset.mem_powerset] using hS
  have hw0 : ∀ S ∈ F, 0 ≤ w S := by
    intro S hS
    obtain ⟨hsub, h1, _⟩ := hmem S hS
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Lemma3_3.prod_compl_nonneg hsub h1)
  have hex : ∃ S, SatisfiesC n k S := exists_satisfiesC n k hn hk hkN hk2 hkN1
  obtain ⟨T, hT, hTmin⟩ := Lemma4_8.exists_minimiser hex
  have hm0Nat : 0 < m n k := by
    rw [← hTmin]
    exact Finset.prod_pos fun v hv => by
      have := Finset.mem_Icc.mp (hT.1 hv)
      omega
  have hm0 : (0 : ℝ) < m n k := by exact_mod_cast hm0Nat
  have hle : ∀ S ∈ F, m n k ≤ ∏ v ∈ S, v := by
    intro S hS
    obtain ⟨hsub, h1, hsum⟩ := hmem S hS
    exact Nat.sInf_le ⟨S, ⟨hsub, h1, hsum⟩, rfl⟩
  have hprod0 : ∀ S ∈ F, (0 : ℝ) < ∏ v ∈ S, (v : ℝ) := by
    intro S hS
    rw [← Nat.cast_prod]
    exact_mod_cast (lt_of_lt_of_le hm0Nat (hle S hS))
  have hterm : ∀ S ∈ F, w S ≤ 1 / (m n k : ℝ) := by
    intro S hS
    obtain ⟨hsub, h1, _⟩ := hmem S hS
    have hpR : (m n k : ℝ) ≤ ∏ v ∈ S, (v : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hle S hS
    have hinv : (∏ v ∈ S, (1 : ℝ) / v) = 1 / ∏ v ∈ S, (v : ℝ) := by
      simp only [one_div, Finset.prod_inv_distrib]
    simp only [w]
    rw [hinv]
    calc
      (1 / ∏ v ∈ S, (v : ℝ)) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v)
          ≤ (1 / ∏ v ∈ S, (v : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (Lemma3_3.prod_compl_le_one hsub h1) (by positivity)
      _ = 1 / ∏ v ∈ S, (v : ℝ) := mul_one _
      _ ≤ 1 / (m n k : ℝ) := one_div_le_one_div_of_le hm0 hpR
  have hcardF : F.card ≤ 2 ^ n := by
    calc
      F.card ≤ (Icc 1 n).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ (Icc 1 n).card := Finset.card_powerset _
      _ = 2 ^ n := by simp
  constructor
  · have hTF : T ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      exact hT
    have hinv : (∏ v ∈ T, (1 : ℝ) / v) = 1 / (m n k : ℝ) := by
      rw [← hTmin]
      simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    have hl : 1 / ((n : ℝ) * m n k) ≤ w T := by
      simp only [w]
      rw [hinv]
      calc
        1 / ((n : ℝ) * m n k) = (1 / (m n k : ℝ)) * (1 / n) := by ring
        _ ≤ (1 / (m n k : ℝ)) * ∏ v ∈ Icc 1 n \ T, (1 - (1 : ℝ) / v) :=
          mul_le_mul_of_nonneg_left (Lemma3_3.one_div_le_prod_compl hn hT.1 hT.2.1) (by positivity)
    exact hl.trans (Finset.single_le_sum hw0 hTF)
  · calc
      ∑ S ∈ F, w S ≤ F.card * (1 / (m n k : ℝ)) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul F w (1 / (m n k : ℝ)) hterm
      _ ≤ (2 ^ n : ℕ) * (1 / (m n k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (by positivity)
      _ = 2 ^ n / (m n k : ℝ) := by push_cast; ring

end PermutationRecords.Proofs.Proposition4_5
