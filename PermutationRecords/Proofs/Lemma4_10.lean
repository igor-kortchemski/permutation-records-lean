module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Lemma4_8

/-!
# Proof of Lemma 4.10

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.

Let `N = n(n+1)/2`, `u = N - k ∈ {0} ∪ [2, n]`, and `r = n - i₀`, so that
`Γ(n+1)/Γ(n-i₀) = r ⋯ n = n!/(r-1)!`.
* Some tuple satisfies `(C_{k,n})`: `{1, …, n}` if `u = 0`, `{1, …, n} \ {u}` otherwise.
* Lower bound: the structure of a minimiser (the exchange argument of Lemma 4.7, which does not
  use `k < n(n-1)/2`) gives `r ⋯ n ≤ m(n, k)`, as in Lemma 4.8.
* Upper bound: `m(n, k) ≤ n!`, and `(r - 1)! ≤ e^{0 + 1 + ⋯ + (r - 2)} ≤ e^u ≤ eⁿ` since
  `j + 1 ≤ e^j` and, by maximality of `i₀`, `0 + 1 + ⋯ + (r - 2) ≤ u`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Lemma4_10

/-- `s! ≤ e^{0 + 1 + ⋯ + (s - 1)}`, from `j + 1 ≤ e^j`. -/
theorem factorial_le_exp_sum_range (s : ℕ) :
    (s.factorial : ℝ) ≤ Real.exp (∑ v ∈ range s, (v : ℝ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Finset.sum_range_succ, Real.exp_add]
    have h1 : ((s + 1 : ℕ) : ℝ) ≤ Real.exp s := by
      have := Real.add_one_le_exp (s : ℝ)
      push_cast
      linarith
    calc ((s + 1 : ℕ) : ℝ) * (s.factorial : ℝ)
        ≤ Real.exp s * Real.exp (∑ v ∈ range s, (v : ℝ)) :=
          mul_le_mul h1 ih (by positivity) (by positivity)
      _ = Real.exp (∑ v ∈ range s, (v : ℝ)) * Real.exp s := mul_comm _ _

/-- Lemma 4.10: for `n(n-1)/2 ≤ k ≤ n(n+1)/2`, `k ≠ n(n+1)/2 - 1`,
`Γ(n+1)/Γ(n-i₀) ≤ m(n,k) ≤ Γ(n+1)/Γ(n-i₀) · eⁿ`. -/
theorem main (n k : ℕ) (hn : 4 ≤ n) (hk : n * (n - 1) / 2 ≤ k)
    (hkN : k ≤ n * (n + 1) / 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1) :
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) ≤ m n k ∧
      (m n k : ℝ) ≤
        Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) * Real.exp n := by
  -- `N = 0 + 1 + ⋯ + n = n(n+1)/2`
  have hG := Lemma4_8.sum_range_succ_mul_two n
  have hnn := Lemma4_8.succ_mul_self_eq n
  have hcomm : n * (n + 1) = (n + 1) * n := Nat.mul_comm _ _
  have h3 : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  have hk1 : n + 1 ≤ k := by omega
  have hIcc1 : ∑ v ∈ Icc 1 n, v = ∑ v ∈ range (n + 1), v := by
    have h := Lemma4_8.sum_range_add_sum_Icc (s := 1) (n := n) (by omega)
    rw [Finset.sum_range_one, zero_add] at h
    exact h
  -- some tuple satisfies `(C_{k,n})`
  have hex : ∃ S, SatisfiesC n k S := by
    rcases Nat.eq_zero_or_pos (∑ v ∈ range (n + 1), v - k) with hu | hu
    · exact ⟨Icc 1 n, Finset.Subset.refl _, Finset.mem_Icc.2 ⟨le_refl 1, by omega⟩,
        by omega⟩
    · have hmem : ∑ v ∈ range (n + 1), v - k ∈ Icc 1 n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have h : (∑ v ∈ range (n + 1), v - k) +
          ∑ x ∈ (Icc 1 n).erase (∑ v ∈ range (n + 1), v - k), x = ∑ x ∈ Icc 1 n, x :=
        Finset.add_sum_erase (Icc 1 n) (fun x => x) hmem
      exact ⟨(Icc 1 n).erase (∑ v ∈ range (n + 1), v - k), Finset.erase_subset _ _,
        Finset.mem_erase.2 ⟨by omega, Finset.mem_Icc.2 ⟨le_refl 1, by omega⟩⟩, by omega⟩
  obtain ⟨S₀, hS₀, hmin⟩ := Lemma4_8.exists_minimiser hex
  obtain ⟨hI, hP⟩ := Lemma4_7.i₀_spec hk1
  rw [Lemma4_7.sum_range_sub_eq n (i₀ n k) (by omega)] at hP
  have hI1 : i₀ n k < n := by omega
  rw [Lemma4_8.Gamma_ratio_eq_prod hI1]
  constructor
  · -- lower bound
    rw [← hmin]
    exact Nat.cast_le.mpr (Lemma4_8.prod_Icc_le_of_minimiser (by omega) hk1 hS₀ hmin)
  · -- upper bound: `m(n, k) ≤ n! = (r - 1)! · (r ⋯ n)` and `(r - 1)! ≤ eⁿ`
    have hfact : (n - i₀ n k - 1).factorial * ∏ v ∈ Icc (n - i₀ n k) n, v = n.factorial := by
      have h := Lemma4_8.factorial_mul_prod_Icc (s := n - i₀ n k - 1) (n := n) (by omega)
      rwa [show n - i₀ n k - 1 + 1 = n - i₀ n k by omega] at h
    have hupper : ∏ v ∈ S₀, v ≤ n.factorial := by
      have h0 := Lemma4_8.factorial_mul_prod_Icc (s := 0) (n := n) (by omega)
      rw [Nat.factorial_zero, one_mul, zero_add] at h0
      rw [← h0]
      obtain ⟨hsub, -, -⟩ := hS₀
      exact Nat.le_of_dvd
        (Finset.prod_pos (fun v hv => by rw [Finset.mem_Icc] at hv; omega))
        (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have hsum : ∑ v ∈ range (n - i₀ n k - 1), v ≤ n := by
      have hI2 : i₀ n k + 1 ≤ n - 1 := by
        by_contra hcon
        have h1 : n - i₀ n k = 1 := by omega
        rw [h1] at hP
        omega
      have hnot : ¬ ∑ t ∈ range (i₀ n k + 1 + 1), (n - t) ≤ k - 1 :=
        Nat.findGreatest_is_greatest (P := fun i => ∑ t ∈ range (i + 1), (n - t) ≤ k - 1)
          (n := n - 1) (k := i₀ n k + 1) (Nat.lt_succ_self _) hI2
      rw [Lemma4_7.sum_range_sub_eq n (i₀ n k + 1) (by omega)] at hnot
      have hspl := Lemma4_8.sum_range_add_sum_Icc (s := n - (i₀ n k + 1)) (n := n) (by omega)
      rw [show n - (i₀ n k + 1) = n - i₀ n k - 1 by omega] at hnot hspl
      omega
    have hfe : ((n - i₀ n k - 1).factorial : ℝ) ≤ Real.exp n := by
      refine (factorial_le_exp_sum_range _).trans (Real.exp_le_exp.2 ?_)
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hsum
    rw [← hmin]
    have h1 : ((∏ v ∈ S₀, v : ℕ) : ℝ) ≤
        ((n - i₀ n k - 1).factorial : ℝ) * ((∏ v ∈ Icc (n - i₀ n k) n, v : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, hfact]
      exact Nat.cast_le.mpr hupper
    calc ((∏ v ∈ S₀, v : ℕ) : ℝ)
        ≤ ((n - i₀ n k - 1).factorial : ℝ) * ((∏ v ∈ Icc (n - i₀ n k) n, v : ℕ) : ℝ) := h1
      _ ≤ Real.exp n * ((∏ v ∈ Icc (n - i₀ n k) n, v : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hfe (Nat.cast_nonneg _)
      _ = ((∏ v ∈ Icc (n - i₀ n k) n, v : ℕ) : ℝ) * Real.exp n := mul_comm _ _

end PermutationRecords.Proofs.Lemma4_10
