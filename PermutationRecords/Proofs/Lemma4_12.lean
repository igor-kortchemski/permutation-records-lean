module

public import PermutationRecords.Defs

/-!
# Proof of Lemma 4.12

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
The proof compares the maximality bounds on `i₀` with the floor defining `k`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Lemma4_12

private lemma sum_mul_two (n i : ℕ) (hi : i ≤ n) :
    (∑ t ∈ range (i + 1), (n - t)) * 2 = (i + 1) * (2 * n - i) := by
  induction i with
  | zero => simp [mul_comm]
  | succ i ih =>
    rw [sum_range_succ, add_mul, ih (Nat.le_of_lt hi)]
    have hn : i < n := by omega
    zify
    rw [Nat.cast_sub (by omega : i ≤ 2 * n), Nat.cast_sub (by omega : i + 1 ≤ 2 * n),
      Nat.cast_sub (by omega : i + 1 ≤ n)]
    push_cast
    ring

private lemma sum_cast_formula (n i : ℕ) (hi : i < n) :
    ((∑ t ∈ range (i + 1), (n - t) : ℕ) : ℤ) * 2 =
      (n : ℤ) * (n + 1) - ((n - i : ℕ) : ℤ) * ((n - i - 1 : ℕ) : ℤ) := by
  have h := sum_mul_two n i (Nat.le_of_lt hi)
  zify [Nat.cast_sub (by omega : i ≤ 2 * n), Nat.cast_sub (Nat.le_of_lt hi),
    Nat.cast_sub (by omega : 1 ≤ n - i)] at h ⊢
  rw [h]
  ring

private lemma iZero_bounds (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k)
    (hkN : k < n * (n + 1) / 2) :
    3 ≤ n - i₀ n k ∧
      (n - i₀ n k - 2) * (n - i₀ n k - 1) ≤
        2 * (n * (n + 1) / 2 - k) ∧
      2 * (n * (n + 1) / 2 - k) < (n - i₀ n k) * (n - i₀ n k - 1) := by
  let r := n - i₀ n k
  let u := n * (n + 1) / 2 - k
  have hN : (n * (n + 1) / 2 : ℕ) * 2 = n * (n + 1) := by
    rw [mul_comm]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hP0 : (∑ t ∈ range (0 + 1), (n - t)) ≤ k - 1 := by
    simp only [zero_add, range_one, sum_singleton, tsub_zero]
    omega
  have hspec : (∑ t ∈ range (i₀ n k + 1), (n - t)) ≤ k - 1 :=
    Nat.findGreatest_spec (P := fun i => ∑ t ∈ range (i + 1), (n - t) ≤ k - 1)
      (Nat.zero_le (n - 1)) hP0
  have hi : i₀ n k < n := lt_of_le_of_lt (Nat.findGreatest_le (n - 1)) (by omega)
  have hr1 : 1 ≤ r := Nat.sub_pos_of_lt hi
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  have hspecZ : ((∑ t ∈ range (i₀ n k + 1), (n - t) : ℕ) : ℤ) * 2 < 2 * (k : ℤ) := by
    exact_mod_cast (show (∑ t ∈ range (i₀ n k + 1), (n - t)) * 2 < 2 * k by omega)
  rw [sum_cast_formula n (i₀ n k) hi] at hspecZ
  have hupper : 2 * u < r * (r - 1) := by
    have hupperZ : 2 * (u : ℤ) < (r : ℤ) * ((r : ℤ) - 1) := by
      have hNZ : ((n * (n + 1) / 2 : ℕ) : ℤ) * 2 = (n : ℤ) * (n + 1) := by
        exact_mod_cast hN
      have huZ : (u : ℤ) = ((n * (n + 1) / 2 : ℕ) : ℤ) - (k : ℤ) := by
        dsimp [u]
        exact Nat.cast_sub (Nat.le_of_lt hkN)
      have hrZ : ((r : ℤ) - 1) = ((n - i₀ n k - 1 : ℕ) : ℤ) := by
        simpa only [Nat.cast_one] using (Nat.cast_sub hr1).symm
      rw [hrZ]
      rw [huZ]
      nlinarith
    exact_mod_cast hupperZ
  have hr2 : 2 ≤ r := by
    by_contra h
    have hr : r = 1 := by omega
    rw [hr] at hupper
    norm_num at hupper
  have hnext : k ≤ ∑ t ∈ range (i₀ n k + 1 + 1), (n - t) := by
    have hm := Nat.findGreatest_is_greatest
      (P := fun i => ∑ t ∈ range (i + 1), (n - t) ≤ k - 1)
      (show i₀ n k < i₀ n k + 1 by omega) (show i₀ n k + 1 ≤ n - 1 by dsimp [r] at hr2; omega)
    change ¬(∑ t ∈ range (i₀ n k + 1 + 1), (n - t)) ≤ k - 1 at hm
    omega
  have hnextZ : 2 * (k : ℤ) ≤
      ((∑ t ∈ range (i₀ n k + 1 + 1), (n - t) : ℕ) : ℤ) * 2 := by
    exact_mod_cast (show 2 * k ≤ (∑ t ∈ range (i₀ n k + 1 + 1), (n - t)) * 2 by omega)
  have hi1 : i₀ n k + 1 < n := by dsimp [r] at hr2; omega
  rw [sum_cast_formula n (i₀ n k + 1) hi1] at hnextZ
  have hrnext : n - (i₀ n k + 1) = r - 1 := by dsimp [r]; omega
  have hrnext1 : n - (i₀ n k + 1) - 1 = r - 2 := by dsimp [r]; omega
  have hrnext1' : r - 1 - 1 = r - 2 := by omega
  rw [hrnext, hrnext1'] at hnextZ
  have hlowerZ : (((r - 2 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ)) ≤ 2 * (u : ℤ) := by
    have hNZ : ((n * (n + 1) / 2 : ℕ) : ℤ) * 2 = (n : ℤ) * (n + 1) := by
      exact_mod_cast hN
    have huZ : (u : ℤ) = ((n * (n + 1) / 2 : ℕ) : ℤ) - (k : ℤ) := by
      dsimp [u]
      exact Nat.cast_sub (Nat.le_of_lt hkN)
    rw [huZ]
    nlinarith
  have hlower : (r - 2) * (r - 1) ≤ 2 * u := by exact_mod_cast hlowerZ
  have hr3 : 3 ≤ r := by
    by_contra h
    have hr : r = 2 := by omega
    rw [hr] at hupper
    norm_num at hupper
    omega
  exact ⟨hr3, hlower, hupper⟩

/-- Lemma 4.12. -/
theorem main (n : ℕ) (hn : 4 ≤ n) (x : ℝ)
    (hx : x ∈ Set.Icc (2 / (n : ℝ)) (1 - 2 / ((n : ℝ) * (n + 1)))) :
    |(n : ℝ) - i₀ n ⌊(n : ℝ) * (n + 1) / 2 * x⌋₊ - n * Real.sqrt (1 - x)| ≤ 3 := by
  rcases hx with ⟨hxlow, hxhigh⟩
  let N : ℕ := n * (n + 1) / 2
  let k : ℕ := ⌊(n : ℝ) * (n + 1) / 2 * x⌋₊
  let r : ℕ := n - i₀ n k
  let u : ℕ := N - k
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hApos : (0 : ℝ) < (n : ℝ) * (n + 1) / 2 := by positivity
  have hNx : (N : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    have h : n * (n + 1) / 2 * 2 = n * (n + 1) := by
      rw [mul_comm]
      exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
    have hZ : ((N : ℝ) * 2) = (n : ℝ) * (n + 1) := by
      dsimp [N]
      exact_mod_cast h
    linarith
  have hAxlower : (n : ℝ) + 1 ≤ (n : ℝ) * (n + 1) / 2 * x := by
    calc
      (n : ℝ) + 1 = (n : ℝ) * (n + 1) / 2 * (2 / n) := by field_simp
      _ ≤ (n : ℝ) * (n + 1) / 2 * x := mul_le_mul_of_nonneg_left hxlow hApos.le
  have hAxupper : (n : ℝ) * (n + 1) / 2 * x ≤ (n : ℝ) * (n + 1) / 2 - 1 := by
    calc
      (n : ℝ) * (n + 1) / 2 * x ≤
          (n : ℝ) * (n + 1) / 2 * (1 - 2 / ((n : ℝ) * (n + 1))) :=
        mul_le_mul_of_nonneg_left hxhigh hApos.le
      _ = (n : ℝ) * (n + 1) / 2 - 1 := by field_simp
  have hkx : ((k : ℝ)) ≤ (N : ℝ) * x := by
    rw [hNx]
    exact Nat.floor_le (le_trans (by positivity) hAxlower)
  have hk1x : (N : ℝ) * x < (k : ℝ) + 1 := by
    rw [hNx]
    exact Nat.lt_floor_add_one _
  have hk : n + 1 ≤ k := by
    dsimp [k]
    exact Nat.le_floor (by exact_mod_cast hAxlower)
  have hkN : k < N := by
    have hkreal : (k : ℝ) ≤ (N : ℝ) - 1 := by
      rw [hNx] at hkx ⊢
      exact hkx.trans hAxupper
    by_contra h
    have hle : N ≤ k := by omega
    have hleR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    linarith
  rcases iZero_bounds n k hn hk hkN with ⟨hr3, hlower, hupper⟩
  change |(n : ℝ) - (i₀ n k : ℕ) - n * Real.sqrt (1 - x)| ≤ 3
  have hi : i₀ n k ≤ n := (Nat.findGreatest_le (n - 1)).trans (by omega)
  have hr_cast : (r : ℝ) = (n : ℝ) - (i₀ n k : ℕ) := by
    dsimp [r]
    exact Nat.cast_sub hi
  rw [← hr_cast]
  let d : ℝ := (N : ℝ) * (1 - x)
  have hx1 : x ≤ 1 := by
    have : (0 : ℝ) ≤ 2 / ((n : ℝ) * (n + 1)) := by positivity
    linarith
  have hu_cast : (u : ℝ) = (N : ℝ) - (k : ℝ) := by
    dsimp [u]
    exact Nat.cast_sub (Nat.le_of_lt hkN)
  have hdu : d ≤ (u : ℝ) := by
    dsimp [d]
    rw [hu_cast]
    nlinarith [hkx]
  have hud : (u : ℝ) < d + 1 := by
    dsimp [d]
    rw [hu_cast]
    nlinarith [hk1x]
  have hr3R : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hrn : r ≤ n := by dsimp [r]; omega
  have hrnR : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hlowerR : ((r : ℝ) - 2) * ((r : ℝ) - 1) ≤ 2 * (u : ℝ) := by
    have h : (((r - 2 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) ≤ 2 * (u : ℝ) := by
      exact_mod_cast hlower
    rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 1 ≤ r)] at h
    norm_num at h ⊢
    exact h
  have hupperR : 2 * (u : ℝ) < (r : ℝ) * ((r : ℝ) - 1) := by
    have h : 2 * (u : ℝ) < (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hupper
    rw [Nat.cast_sub (by omega : 1 ≤ r)] at h
    norm_num at h ⊢
    exact h
  have hs_sq : ((n : ℝ) * Real.sqrt (1 - x)) ^ 2 = 2 * d * n / (n + 1) := by
    dsimp [d]
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hx1), hNx]
    field_simp
  have hsr : (n : ℝ) * Real.sqrt (1 - x) < r := by
    apply (sq_lt_sq₀ (mul_nonneg hnpos.le (Real.sqrt_nonneg _))
      (by positivity : (0 : ℝ) ≤ r)).mp
    rw [hs_sq]
    calc
      2 * d * n / (n + 1) ≤ 2 * (u : ℝ) * n / (n + 1) := by gcongr
      _ < (r : ℝ) * ((r : ℝ) - 1) * n / (n + 1) := by gcongr
      _ < (r : ℝ) ^ 2 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
        nlinarith [sq_nonneg (r : ℝ), mul_pos (show (0 : ℝ) < r by linarith) hnpos]
  have hrs : (r : ℝ) - 3 ≤ n * Real.sqrt (1 - x) := by
    apply (sq_le_sq₀ (by linarith : (0 : ℝ) ≤ (r : ℝ) - 3)
      (mul_nonneg hnpos.le (Real.sqrt_nonneg _))).mp
    rw [hs_sq, le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have hdkey : (r : ℝ) * ((r : ℝ) - 3) < 2 * d := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hdkey hnpos
    have hnon : (0 : ℝ) ≤ ((r : ℝ) - 3) * (3 * n + 3 - r) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end PermutationRecords.Proofs.Lemma4_12
