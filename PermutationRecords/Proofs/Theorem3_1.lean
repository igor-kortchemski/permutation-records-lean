module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Lemma3_2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Proof of Theorem 3.1

Theorem 3.1, conditional on Lemma 3.3. For `x ∈ [1/n, 1]` and `k = ⌊n x⌋`, Lemma 3.3 (with
`P(rec = k) = c(n, k)/n!`, Lemma 3.2) gives
`ln (n - k)! - ln n ≤ ln c(n, k) ≤ n ln 2 + ln n! - ln k!`. The elementary Stirling-type bounds
`j ln j - j ≤ ln j! ≤ j ln j` and `a ln n - n ≤ a ln a` (for `0 ≤ a`) then give
`|ln c(n, k) - (1 - x) n ln n| ≤ 3 n + ln n`. For `x < 1/n`, `f_n(x) = c(n, 1)` is the value of
`f_n` at `1/n`, which moves `(1 - x) n ln n` by at most `ln n`. Hence `C = 5` works.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Theorem3_1

open PermutationRecords

/-- Stirling-type lower bound: `j ln j - j ≤ ln j!` (from `j^j / j! ≤ e^j`). -/
theorem mul_log_sub_le_log_factorial (j : ℕ) :
    (j : ℝ) * Real.log j - j ≤ Real.log (j.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hpos : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have h := Real.pow_div_factorial_le_exp (x := (j : ℝ)) hjpos.le j
  have h2 : Real.log ((j : ℝ) ^ j / j.factorial) ≤ j := by
    calc Real.log ((j : ℝ) ^ j / j.factorial) ≤ Real.log (Real.exp j) :=
          Real.log_le_log (div_pos (pow_pos hjpos j) hpos) h
      _ = j := Real.log_exp _
  rw [Real.log_div (pow_pos hjpos j).ne' hpos.ne', Real.log_pow] at h2
  linarith

/-- Stirling-type upper bound: `ln j! ≤ j ln j` (from `j! ≤ j^j`). -/
theorem log_factorial_le (j : ℕ) : Real.log (j.factorial : ℝ) ≤ j * Real.log j := by
  have hpos : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [← Real.log_pow]
  exact Real.log_le_log hpos (by exact_mod_cast j.factorial_le_pow)

/-- For `0 ≤ a` and `0 < N`: `a ln N - N ≤ a ln a` (from `ln (N/a) ≤ N/a - 1`). -/
theorem mul_log_le (a N : ℝ) (ha : 0 ≤ a) (hN : 0 < N) :
    a * Real.log N - N ≤ a * Real.log a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, zero_sub]
    linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hN ha')
  rw [Real.log_div hN.ne' ha'.ne'] at h
  have h2 : a * (Real.log N - Real.log a) ≤ a * (N / a - 1) := mul_le_mul_of_nonneg_left h ha
  have h3 : a * (N / a) = N := by field_simp
  linarith

/-- Theorem 3.1, the bound at a point: if `k ≤ n`, `k ≤ n x < k + 1` and `c(n, k)` satisfies the
bounds of Lemma 3.3, then `|ln c(n, k) - (1 - x) n ln n| ≤ 3 n + ln n`. -/
theorem log_c_bound_aux (n k : ℕ) (x : ℝ) (hn : 2 ≤ n) (hkn : k ≤ n)
    (hk_le : (k : ℝ) ≤ n * x) (hk_gt : (n : ℝ) * x < k + 1)
    (hlo : ((n - k).factorial : ℝ) / (n * n.factorial) ≤ (c n k : ℝ) / n.factorial)
    (hup : (c n k : ℝ) / n.factorial ≤ 2 ^ n / (k.factorial : ℝ)) :
    |Real.log (c n k : ℝ) - (1 - x) * n * Real.log n| ≤ 3 * n + Real.log n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hL : 0 < Real.log n := Real.log_pos hn1R
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hF : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hFk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hFnk : (0 : ℝ) < (n - k).factorial := by exact_mod_cast (n - k).factorial_pos
  have h2pos : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  -- the lower bound of Lemma 3.3: `(n - k)! ≤ n c(n, k)`
  have hc_lo : ((n - k).factorial : ℝ) ≤ c n k * n := by
    rw [div_le_div_iff₀ (mul_pos hnR hF) hF] at hlo
    have h2 : ((n - k).factorial : ℝ) * n.factorial ≤ (c n k * n) * n.factorial := by
      calc ((n - k).factorial : ℝ) * n.factorial ≤ c n k * (n * n.factorial) := hlo
        _ = (c n k * n) * n.factorial := by ring
    exact le_of_mul_le_mul_right h2 hF
  have hc_pos : (0 : ℝ) < c n k := by
    have h1 : (0 : ℝ) < c n k * n := lt_of_lt_of_le hFnk hc_lo
    nlinarith
  -- the upper bound of Lemma 3.3: `c(n, k) k! ≤ 2ⁿ n!`
  have hc_up : (c n k : ℝ) * k.factorial ≤ 2 ^ n * n.factorial := by
    rwa [div_le_div_iff₀ hF hFk] at hup
  have hlog_lo : Real.log ((n - k).factorial : ℝ) ≤ Real.log (c n k : ℝ) + Real.log n := by
    rw [← Real.log_mul hc_pos.ne' hnR.ne']
    exact Real.log_le_log hFnk hc_lo
  have hlog_up : Real.log (c n k : ℝ) + Real.log (k.factorial : ℝ) ≤
      n * Real.log 2 + Real.log (n.factorial : ℝ) := by
    have h := Real.log_le_log (mul_pos hc_pos hFk) hc_up
    rwa [Real.log_mul hc_pos.ne' hFk.ne', Real.log_mul h2pos.ne' hF.ne', Real.log_pow] at h
  -- Stirling-type bounds
  have hA := mul_log_sub_le_log_factorial (n - k)
  rw [Nat.cast_sub hkn] at hA
  have hA' := mul_log_le ((n : ℝ) - k) n (by linarith) hnR
  have hB := mul_log_sub_le_log_factorial k
  have hB' := mul_log_le (k : ℝ) n hk0 hnR
  have hN := log_factorial_le n
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h2n : (n : ℝ) * Real.log 2 ≤ n := by
    calc (n : ℝ) * Real.log 2 ≤ n * 1 := mul_le_mul_of_nonneg_left hlog2 hnR.le
      _ = n := mul_one _
  have h1 : (1 - x) * n * Real.log n ≤ (n - k) * Real.log n :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  have h2 : (n - k) * Real.log n ≤ ((1 - x) * n + 1) * Real.log n :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  rw [abs_le]
  constructor <;> linarith

/-- Theorem 3.1, conditional on Lemma 3.3 (the hypothesis `h33`): one constant `C` such that
`|ln f_n(x) / (n ln n) - (1 - x)| ≤ C / ln n` for every `n ≥ 2` and `x ∈ [0, 1]`. -/
theorem main_of (h33 : ∀ (n : ℕ), 1 ≤ n → ∀ x ∈ Set.Icc (1 / (n : ℝ)) 1,
      ((n - ⌊(n : ℝ) * x⌋₊).factorial : ℝ) / (n * n.factorial) ≤
          (uniformPerm n).real {σ | rec σ = ⌊(n : ℝ) * x⌋₊} ∧
        (uniformPerm n).real {σ | rec σ = ⌊(n : ℝ) * x⌋₊} ≤
          2 ^ n / (⌊(n : ℝ) * x⌋₊.factorial : ℝ)) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (f n x) / (n * Real.log n) - (1 - x)| ≤ C / Real.log n := by
  refine ⟨5, fun n hn x hx => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hL : 0 < Real.log n := Real.log_pos hn1R
  have hLn : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hnR
  have hinv : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hnR]; exact hn1R.le
  have hinv0 : (0 : ℝ) < 1 / n := div_pos one_pos hnR
  -- replace `x` by `y = max x (1/n) ∈ [1/n, 1]`, which does not change `f_n`
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = max x (1 / (n : ℝ)) := ⟨_, rfl⟩
  have hy_mem : y ∈ Set.Icc (1 / (n : ℝ)) 1 := by
    rw [hy]; exact ⟨le_max_right _ _, max_le hx.2 hinv⟩
  have hxy : x ≤ y := by rw [hy]; exact le_max_left _ _
  have hyx : y ≤ x + 1 / n := by
    rw [hy]; exact max_le (by linarith) (by linarith [hx.1])
  have hy0 : 0 ≤ y := le_trans hinv0.le hy_mem.1
  have hf : f n x = c n ⌊(n : ℝ) * y⌋₊ := by
    unfold PermutationRecords.f
    split_ifs with h
    · rw [hy, max_eq_left h]
    · rw [hy, max_eq_right (not_le.mp h).le, mul_one_div_cancel hnR.ne', Nat.floor_one]
  -- the bound at `y`, from Lemma 3.3 and Lemma 3.2
  obtain ⟨hlo, hup⟩ := h33 n hn1 y hy_mem
  have hP := (PermutationRecords.Proofs.Lemma3_2.main n ⌊(n : ℝ) * y⌋₊ hn1).1
  rw [hP] at hlo hup
  have hkn : ⌊(n : ℝ) * y⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    calc (n : ℝ) * y ≤ n * 1 := mul_le_mul_of_nonneg_left hy_mem.2 hnR.le
      _ = n := mul_one _
  have hb := log_c_bound_aux n _ y hn hkn (Nat.floor_le (mul_nonneg hnR.le hy0))
    (Nat.lt_floor_add_one _) hlo hup
  rw [← hf] at hb
  -- moving from `y` back to `x` costs at most `ln n`
  have hd : (y - x) * n * Real.log n ≤ Real.log n := by
    have h1 : (y - x) * n ≤ 1 := by
      calc (y - x) * n ≤ (1 / n) * n := mul_le_mul_of_nonneg_right (by linarith) hnR.le
        _ = 1 := one_div_mul_cancel hnR.ne'
    calc (y - x) * n * Real.log n ≤ 1 * Real.log n := mul_le_mul_of_nonneg_right h1 hL.le
      _ = Real.log n := one_mul _
  have hd0 : 0 ≤ (y - x) * n * Real.log n :=
    mul_nonneg (mul_nonneg (by linarith) hnR.le) hL.le
  have hfin : |Real.log (f n x : ℝ) - (1 - x) * n * Real.log n| ≤ 5 * n := by
    rw [abs_le] at hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  -- divide by `n ln n`
  have hnL : 0 < (n : ℝ) * Real.log n := mul_pos hnR hL
  have heq : Real.log (f n x : ℝ) / (n * Real.log n) - (1 - x) =
      (Real.log (f n x : ℝ) - (1 - x) * n * Real.log n) / (n * Real.log n) := by
    rw [eq_div_iff hnL.ne', sub_mul, div_mul_cancel₀ _ hnL.ne']
    ring
  rw [heq, abs_div, abs_of_pos hnL, div_le_div_iff₀ hnL hL]
  calc |Real.log (f n x : ℝ) - (1 - x) * n * Real.log n| * Real.log n
      ≤ (5 * n) * Real.log n := mul_le_mul_of_nonneg_right hfin hL.le
    _ = 5 * (n * Real.log n) := by ring

end PermutationRecords.Proofs.Theorem3_1
