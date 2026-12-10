module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Lemma4_7

/-!
# Proof of Lemma 4.8

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.

Write `r = n - i₀` and `ρ = k - 1 - (r + ⋯ + n)`, so that `Γ(n+1)/Γ(n-i₀) = r ⋯ n`.
* Lower bound: by the structure of a minimiser (Lemma 4.7), either `r, …, n ∈ S`, or
  `2, r - 1, r + 1, …, n ∈ S` with `2(r - 1) ≥ r`; in both cases `r ⋯ n ≤ ∏ S = m(n, k)`.
* Upper bound: for `n + 1 ≤ k < n(n-1)/2` one has `r ≥ 4` and `ρ < r - 1`, and the tuple
  `{1} ∪ {r, …, n}` (`ρ = 0`), `{1, ρ} ∪ {r, …, n}` (`ρ ≥ 2`) or `{1, 2, r - 1} ∪ {r + 1, …, n}`
  (`ρ = 1`) satisfies `(C_{k,n})` with product at most `n · (r ⋯ n) ≤ eⁿ · (r ⋯ n)`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Lemma4_8

/-- `s! · ((s + 1) ⋯ n) = n!` for `s ≤ n`. -/
theorem factorial_mul_prod_Icc {s n : ℕ} (h : s ≤ n) :
    s.factorial * ∏ v ∈ Icc (s + 1) n, v = n.factorial := by
  induction n, h using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty_of_lt (by omega : s < s + 1), Finset.prod_empty, mul_one]
  | succ n hsn ih =>
    rw [Finset.prod_Icc_succ_top (a := s + 1) (b := n) (by omega), ← mul_assoc, ih,
      Nat.factorial_succ]
    ring

/-- `Γ(n + 1)/Γ(n - i) = n!/(n - i - 1)!` for `i < n`. -/
theorem Gamma_ratio {n i : ℕ} (hi : i < n) :
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i) =
      (n.factorial : ℝ) / ((n - i - 1).factorial : ℝ) := by
  have h : (n : ℝ) - i = ((n - i - 1 : ℕ) : ℝ) + 1 := by
    have h' : ((n - i - 1 : ℕ) : ℝ) + 1 + i = n := by
      exact_mod_cast (show n - i - 1 + 1 + i = n by omega)
    linarith
  rw [h, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-- `Γ(n + 1)/Γ(n - i) = (n - i) ⋯ n` for `i < n`. -/
theorem Gamma_ratio_eq_prod {n i : ℕ} (hi : i < n) :
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i) =
      ((∏ v ∈ Icc (n - i) n, v : ℕ) : ℝ) := by
  rw [Gamma_ratio hi]
  have h := factorial_mul_prod_Icc (s := n - i - 1) (n := n) (by omega)
  rw [show n - i - 1 + 1 = n - i by omega] at h
  have hpos : ((n - i - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hpos, ← h]
  push_cast
  ring

/-- `(n + 1) n = n (n - 1) + 2n`. -/
theorem succ_mul_self_eq (n : ℕ) : (n + 1) * n = n * (n - 1) + 2 * n := by
  cases n with
  | zero => rfl
  | succ p =>
    rw [Nat.add_sub_cancel]
    ring

/-- `2 (0 + 1 + ⋯ + n) = (n + 1) n`. -/
theorem sum_range_succ_mul_two (n : ℕ) : (∑ v ∈ range (n + 1), v) * 2 = (n + 1) * n := by
  rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel]

/-- `(0 + 1 + ⋯ + (s - 1)) + (s + ⋯ + n) = 0 + 1 + ⋯ + n` for `s ≤ n + 1`. -/
theorem sum_range_add_sum_Icc {s n : ℕ} (h : s ≤ n + 1) :
    ∑ v ∈ range s, v + ∑ v ∈ Icc s n, v = ∑ v ∈ range (n + 1), v := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_range_add_sum_Ico _ h]

/-- If some set satisfies `(C_{k,n})`, the minimum `m(n, k)` (Definition 4.4) is attained. -/
theorem exists_minimiser {n k : ℕ} (h : ∃ S, SatisfiesC n k S) :
    ∃ S, SatisfiesC n k S ∧ ∏ v ∈ S, v = m n k := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S₀, hS₀, h₀⟩ :=
    Nat.sInf_mem (s := (fun S : Finset ℕ => ∏ v ∈ S, v) '' {S | SatisfiesC n k S})
      ⟨_, S, hS, rfl⟩
  exact ⟨S₀, hS₀, h₀⟩

/-- Lower bound from the structure of a minimiser (Lemma 4.7): if `r + 1, …, n ∈ S`, and either
`r ∈ S` or `2, r - 1 ∈ S` with `r ≥ 4`, then `r ⋯ n ≤ ∏ S`. -/
theorem prod_Icc_le_of_structure {n r ρ : ℕ} {S : Finset ℕ} (hSsub : S ⊆ Icc 1 n)
    (hrn : r ≤ n) (hup : ∀ v, r < v → v ≤ n → v ∈ S)
    (hcase : r ∈ S ∨ (ρ = 1 ∧ 2 ∈ S ∧ r - 1 ∈ S ∧ 4 ≤ r)) :
    ∏ v ∈ Icc r n, v ≤ ∏ v ∈ S, v := by
  have hSpos : 0 < ∏ v ∈ S, v :=
    Finset.prod_pos (fun v hv => by have := Finset.mem_Icc.1 (hSsub hv); omega)
  rcases hcase with hrS | ⟨-, h2, hr1, hr4⟩
  · apply Nat.le_of_dvd hSpos
    apply Finset.prod_dvd_prod_of_subset
    intro v hv
    rw [Finset.mem_Icc] at hv
    rcases Nat.lt_or_ge r v with h | h
    · exact hup v h hv.2
    · have hvr : v = r := by omega
      rw [hvr]
      exact hrS
  · have hIcc : Icc r n = insert r (Icc (r + 1) n) := by
      ext v
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor <;> intro h <;> omega
    have hrnot : r ∉ Icc (r + 1) n := by
      rw [Finset.mem_Icc]
      omega
    have h2not : (2 : ℕ) ∉ insert (r - 1) (Icc (r + 1) n) := by
      rw [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hr1not : r - 1 ∉ Icc (r + 1) n := by
      rw [Finset.mem_Icc]
      omega
    have hsub : insert 2 (insert (r - 1) (Icc (r + 1) n)) ⊆ S := by
      intro v hv
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_Icc] at hv
      rcases hv with hv | hv | hv
      · rw [hv]; exact h2
      · rw [hv]; exact hr1
      · exact hup v (by omega) hv.2
    have hdvd : ∏ v ∈ insert 2 (insert (r - 1) (Icc (r + 1) n)), v ≤ ∏ v ∈ S, v :=
      Nat.le_of_dvd hSpos (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    rw [Finset.prod_insert h2not, Finset.prod_insert hr1not] at hdvd
    rw [hIcc, Finset.prod_insert hrnot]
    have h2r : r ≤ 2 * (r - 1) := by omega
    calc r * ∏ v ∈ Icc (r + 1) n, v ≤ (2 * (r - 1)) * ∏ v ∈ Icc (r + 1) n, v :=
          Nat.mul_le_mul_right _ h2r
      _ = 2 * ((r - 1) * ∏ v ∈ Icc (r + 1) n, v) := by ring
      _ ≤ ∏ v ∈ S, v := hdvd

/-- Lower bound of Lemmas 4.8 and 4.10: if `S` realises `m(n, k)` with `1 ≤ n` and `n + 1 ≤ k`,
then `(n - i₀) ⋯ n ≤ ∏ S`. -/
theorem prod_Icc_le_of_minimiser {n k : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k)
    (hS : SatisfiesC n k S) (hmin : ∏ v ∈ S, v = m n k) :
    ∏ v ∈ Icc (n - i₀ n k) n, v ≤ ∏ v ∈ S, v := by
  obtain ⟨hI, hP⟩ := Lemma4_7.i₀_spec hk
  rw [Lemma4_7.sum_range_sub_eq n (i₀ n k) (by omega)] at hP
  obtain ⟨hup, hcase⟩ := Lemma4_7.structure_of_minimiser (r := n - i₀ n k)
    (ρ := k - 1 - ∑ v ∈ Icc (n - i₀ n k) n, v) hS hmin (by omega) (by omega) (by omega)
  obtain ⟨hSsub, -, -⟩ := hS
  exact prod_Icc_le_of_structure hSsub (by omega) hup hcase

/-- For `n + 1 ≤ k < n(n-1)/2`: `i₀ ≤ n - 4`, and the remainder `ρ = k - 1 - (n - i₀ + ⋯ + n)`
satisfies `ρ < n - i₀ - 1`. -/
theorem i₀_bounds {n k : ℕ} (hn : 4 ≤ n) (hk : n + 1 ≤ k) (hk' : k < n * (n - 1) / 2) :
    i₀ n k ≤ n - 4 ∧ k - 1 - ∑ v ∈ Icc (n - i₀ n k) n, v < n - i₀ n k - 1 := by
  obtain ⟨hI, hP⟩ := Lemma4_7.i₀_spec hk
  rw [Lemma4_7.sum_range_sub_eq n (i₀ n k) (by omega)] at hP
  have hG := sum_range_succ_mul_two n
  have hnn := succ_mul_self_eq n
  have h3 := sum_range_add_sum_Icc (s := 3) (n := n) (by omega)
  have hr3 : ∑ v ∈ range 3, v = 3 := by simp [Finset.sum_range_succ]
  have hI4 : i₀ n k ≤ n - 4 := by
    by_contra hcon
    have hsub : Icc 3 n ⊆ Icc (n - i₀ n k) n := by
      intro v hv
      rw [Finset.mem_Icc] at hv ⊢
      omega
    have hle : ∑ v ∈ Icc 3 n, v ≤ ∑ v ∈ Icc (n - i₀ n k) n, v :=
      Finset.sum_le_sum_of_subset hsub
    omega
  refine ⟨hI4, ?_⟩
  have hnot : ¬ ∑ t ∈ range (i₀ n k + 1 + 1), (n - t) ≤ k - 1 :=
    Nat.findGreatest_is_greatest (P := fun i => ∑ t ∈ range (i + 1), (n - t) ≤ k - 1)
      (n := n - 1) (k := i₀ n k + 1) (Nat.lt_succ_self _) (by omega)
  rw [Finset.sum_range_succ, Lemma4_7.sum_range_sub_eq n (i₀ n k) (by omega)] at hnot
  omega

/-- A tuple satisfying `(C_{k,n})` for `k = 1 + ρ + (r + ⋯ + n)`, `4 ≤ r ≤ n`, `ρ < r - 1`, with
product at most `n · (r ⋯ n)`: `{1} ∪ [r, n]`, `{1, ρ} ∪ [r, n]` or `{1, 2, r - 1} ∪ [r + 1, n]`. -/
theorem exists_satisfiesC_of_remainder {n k r ρ : ℕ} (hr : 4 ≤ r) (hrn : r ≤ n)
    (hk : ∑ v ∈ Icc r n, v + ρ + 1 = k) (hρ : ρ < r - 1) :
    ∃ S, SatisfiesC n k S ∧ ∏ v ∈ S, v ≤ n * ∏ v ∈ Icc r n, v := by
  have hIcc : Icc r n = insert r (Icc (r + 1) n) := by
    ext v
    simp only [Finset.mem_Icc, Finset.mem_insert]
    constructor <;> intro h <;> omega
  have hrnot : r ∉ Icc (r + 1) n := by
    rw [Finset.mem_Icc]
    omega
  rcases Nat.lt_or_ge ρ 2 with hρ2 | hρ2
  · rcases Nat.lt_or_ge ρ 1 with hρ1 | hρ1
    · -- `ρ = 0`: the tuple `{1} ∪ [r, n]`
      have h1 : (1 : ℕ) ∉ Icc r n := by
        rw [Finset.mem_Icc]
        omega
      refine ⟨insert 1 (Icc r n), ⟨?_, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
      · intro v hv
        rw [Finset.mem_insert, Finset.mem_Icc] at hv
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.sum_insert h1]
        omega
      · rw [Finset.prod_insert h1, one_mul]
        exact Nat.le_mul_of_pos_left _ (by omega)
    · -- `ρ = 1`: the tuple `{1, 2, r - 1} ∪ [r + 1, n]`
      have h1 : (1 : ℕ) ∉ insert 2 (insert (r - 1) (Icc (r + 1) n)) := by
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_Icc]
        omega
      have h2 : (2 : ℕ) ∉ insert (r - 1) (Icc (r + 1) n) := by
        rw [Finset.mem_insert, Finset.mem_Icc]
        omega
      have h3 : r - 1 ∉ Icc (r + 1) n := by
        rw [Finset.mem_Icc]
        omega
      refine ⟨insert 1 (insert 2 (insert (r - 1) (Icc (r + 1) n))),
        ⟨?_, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
      · intro v hv
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_Icc] at hv
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3]
        rw [hIcc, Finset.sum_insert hrnot] at hk
        omega
      · rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3, hIcc,
          Finset.prod_insert hrnot]
        have h2r : 2 * (r - 1) ≤ n * r := by
          have := Nat.mul_le_mul_right r (show 2 ≤ n by omega)
          omega
        calc 1 * (2 * ((r - 1) * ∏ v ∈ Icc (r + 1) n, v))
            = (2 * (r - 1)) * ∏ v ∈ Icc (r + 1) n, v := by ring
          _ ≤ (n * r) * ∏ v ∈ Icc (r + 1) n, v := Nat.mul_le_mul_right _ h2r
          _ = n * (r * ∏ v ∈ Icc (r + 1) n, v) := by ring
  · -- `ρ ≥ 2`: the tuple `{1, ρ} ∪ [r, n]`
    have h1 : (1 : ℕ) ∉ insert ρ (Icc r n) := by
      rw [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hρn : ρ ∉ Icc r n := by
      rw [Finset.mem_Icc]
      omega
    refine ⟨insert 1 (insert ρ (Icc r n)), ⟨?_, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
    · intro v hv
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_Icc] at hv
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.sum_insert h1, Finset.sum_insert hρn]
      omega
    · rw [Finset.prod_insert h1, Finset.prod_insert hρn, one_mul]
      exact Nat.mul_le_mul_right _ (by omega)

/-- Lemma 4.8: for `n + 1 ≤ k < n(n-1)/2`,
`Γ(n+1)/Γ(n-i₀) ≤ m(n,k) ≤ Γ(n+1)/Γ(n-i₀) · eⁿ`. -/
theorem main (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k) (hk' : k < n * (n - 1) / 2) :
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) ≤ m n k ∧
      (m n k : ℝ) ≤
        Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) * Real.exp n := by
  obtain ⟨hI, hP⟩ := Lemma4_7.i₀_spec hk
  rw [Lemma4_7.sum_range_sub_eq n (i₀ n k) (by omega)] at hP
  obtain ⟨hI4, hρ⟩ := i₀_bounds hn hk hk'
  rw [Gamma_ratio_eq_prod (show i₀ n k < n by omega)]
  obtain ⟨S, hS, hSle⟩ := exists_satisfiesC_of_remainder (n := n) (k := k) (r := n - i₀ n k)
    (ρ := k - 1 - ∑ v ∈ Icc (n - i₀ n k) n, v) (by omega) (by omega) (by omega) hρ
  obtain ⟨S₀, hS₀, hmin⟩ := exists_minimiser ⟨S, hS⟩
  have hlow := prod_Icc_le_of_minimiser (by omega) hk hS₀ hmin
  have hup : m n k ≤ n * ∏ v ∈ Icc (n - i₀ n k) n, v := by
    rw [← hmin]
    exact (Lemma4_7.prod_le_of_minimiser hmin hS).trans hSle
  constructor
  · rw [← hmin]
    exact Nat.cast_le.mpr hlow
  · have hcast : (m n k : ℝ) ≤ (n : ℝ) * ((∏ v ∈ Icc (n - i₀ n k) n, v : ℕ) : ℝ) := by
      exact_mod_cast hup
    have hexp : (n : ℝ) ≤ Real.exp n := by
      have := Real.add_one_le_exp (n : ℝ)
      linarith
    calc (m n k : ℝ) ≤ (n : ℝ) * ((∏ v ∈ Icc (n - i₀ n k) n, v : ℕ) : ℝ) := hcast
      _ ≤ Real.exp n * ((∏ v ∈ Icc (n - i₀ n k) n, v : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)
      _ = ((∏ v ∈ Icc (n - i₀ n k) n, v : ℕ) : ℝ) * Real.exp n := mul_comm _ _

end PermutationRecords.Proofs.Lemma4_8
