module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Lemma4_12
public import PermutationRecords.Proofs.Proposition2_3

/-!
# Proof of Theorem 4.1

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

namespace PermutationRecords.Proofs.Theorem4_1

open Finset Filter Topology

private lemma natCast_choose_two_add (n : ℕ) :
    ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  have h : n * (n + 1) / 2 * 2 = n * (n + 1) := by
    rw [mul_comm]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have hR : ((n * (n + 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) * (n + 1) := by
    exact_mod_cast h
  linarith

private lemma sum_univ_val_add_one (n : ℕ) :
    (∑ j : Fin n, (j.val + 1)) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : m * (m + 1) / 2 * 2 = m * (m + 1) := by
      rw [mul_comm]
      exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
    have h2 : (m + 1) * (m + 1 + 1) / 2 * 2 = (m + 1) * (m + 1 + 1) := by
      rw [mul_comm]
      exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (m + 1))
    have h3 : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 1 + 1) := by ring
    omega

private lemma bigC_one (n : ℕ) (hn : 1 ≤ n) : bigC n 1 = (n - 1).factorial := by
  have hiff : ∀ σ : Equiv.Perm (Fin n), srec σ = 1 ↔ recordPositions σ = {⟨0, hn⟩} := by
    intro σ
    constructor
    · intro hs
      have h0 : (⟨0, hn⟩ : Fin n) ∈ recordPositions σ :=
        mem_filter.mpr ⟨mem_univ _, Proposition2_3.isRecord_zero σ hn⟩
      have hsum : (0 + 1) + ∑ j ∈ (recordPositions σ).erase ⟨0, hn⟩, (j.val + 1) = 1 := by
        simpa [srec] using (Finset.add_sum_erase (recordPositions σ) (fun j => j.val + 1) h0).trans hs
      have hzero : ∑ j ∈ (recordPositions σ).erase ⟨0, hn⟩, (j.val + 1) = 0 := by omega
      have hempty : (recordPositions σ).erase ⟨0, hn⟩ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hj0 := (Finset.sum_eq_zero_iff.mp hzero) j hj
        omega
      rw [← Finset.insert_erase h0, hempty, insert_empty_eq]
    · intro hrec
      simp [srec, hrec]
  have hfilter :
      (univ.filter fun σ : Equiv.Perm (Fin n) => srec σ = 1) =
        univ.filter fun σ : Equiv.Perm (Fin n) => recordPositions σ = {⟨0, hn⟩} := by
    ext σ
    simp [hiff σ]
  unfold bigC
  rw [hfilter, Proposition2_3.card_recordPositions_eq hn {⟨0, hn⟩}]
  simp only [mem_singleton, ↓reduceIte]
  rcases n with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    calc
      ∏ j ∈ (univ : Finset (Fin (m + 1))) \ {(0 : Fin (m + 1))}, (j : ℕ)
          = ∏ i : Fin m, (i.val + 1) := by
        symm
        apply Finset.prod_bij (fun (i : Fin m) _ => i.succ)
        · intro i _
          exact mem_sdiff.mpr ⟨mem_univ _, Finset.notMem_singleton.mpr (Fin.succ_ne_zero i)⟩
        · intro i _ i' _ h
          exact Fin.succ_injective m h
        · intro j hj
          have hj0 : j ≠ 0 := Finset.notMem_singleton.mp (mem_sdiff.mp hj).2
          exact ⟨j.pred hj0, mem_univ _, Fin.succ_pred j hj0⟩
        · intro i _
          simp
      _ = ∏ i ∈ range m, (i + 1) := by
        rw [Finset.prod_fin_eq_prod_range]
        apply Finset.prod_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi]
      _ = m.factorial := (Nat.factorial_eq_prod_range_add_one m).symm

private lemma bigC_max (n : ℕ) (hn : 1 ≤ n) : bigC n (n * (n + 1) / 2) = 1 := by
  have hiff : ∀ σ : Equiv.Perm (Fin n),
      srec σ = n * (n + 1) / 2 ↔ recordPositions σ = univ := by
    intro σ
    constructor
    · intro hs
      have hsplit := Finset.sum_sdiff (s₁ := recordPositions σ) (s₂ := univ)
        (f := fun j : Fin n => j.val + 1) (subset_univ _)
      rw [sum_univ_val_add_one] at hsplit
      change (∑ j ∈ univ \ recordPositions σ, (j.val + 1)) + srec σ = n * (n + 1) / 2 at hsplit
      have hzero : ∑ j ∈ univ \ recordPositions σ, (j.val + 1) = 0 := by omega
      have hempty : univ \ recordPositions σ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hj0 := (Finset.sum_eq_zero_iff.mp hzero) j hj
        omega
      exact subset_antisymm (subset_univ _) (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    · intro hrec
      simp [srec, hrec, sum_univ_val_add_one]
  have hfilter :
      (univ.filter fun σ : Equiv.Perm (Fin n) => srec σ = n * (n + 1) / 2) =
        univ.filter fun σ : Equiv.Perm (Fin n) => recordPositions σ = univ := by
    ext σ
    simp [hiff σ]
  unfold bigC
  rw [hfilter, Proposition2_3.card_recordPositions_eq hn univ]
  simp

private lemma bigC_three_bounds (k : ℕ) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) :
    1 ≤ bigC 3 k ∧ bigC 3 k ≤ 6 := by
  constructor
  · let j0 : Fin 3 := ⟨0, by omega⟩
    let j1 : Fin 3 := ⟨k - 2, by omega⟩
    have hne : j0 ≠ j1 := by
      intro h
      have hv : j0.val = j1.val := congrArg Fin.val h
      dsimp [j0, j1] at hv
      omega
    let T : Finset (Fin 3) := {j0, j1}
    have hsub :
        (univ.filter fun σ : Equiv.Perm (Fin 3) => recordPositions σ = T) ⊆
          univ.filter fun σ : Equiv.Perm (Fin 3) => srec σ = k := by
      intro σ hσ
      have hrec : recordPositions σ = T := (mem_filter.mp hσ).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      dsimp [srec, T]
      rw [hrec, Finset.sum_pair hne]
      dsimp [j0, j1]
      omega
    calc
      1 ≤ ∏ i ∈ (univ : Finset (Fin 3)) \ T, (i : ℕ) := by
        apply Finset.one_le_prod
        intro i hi
        have hiT : i ∉ T := (mem_sdiff.mp hi).2
        have hi0 : i ≠ j0 := fun h => hiT (by simp [T, h])
        have hival : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        omega
      _ = (univ.filter fun σ : Equiv.Perm (Fin 3) => recordPositions σ = T).card := by
        rw [Proposition2_3.card_recordPositions_eq (by omega : 1 ≤ 3) T]
        have hj0T : (⟨0, by omega⟩ : Fin 3) ∈ T := by simp [T, j0]
        simp only [hj0T, ↓reduceIte]
      _ ≤ bigC 3 k := Finset.card_le_card hsub
  · unfold bigC
    calc
      (univ.filter fun σ : Equiv.Perm (Fin 3) => srec σ = k).card
          ≤ (univ : Finset (Equiv.Perm (Fin 3))).card := Finset.card_filter_le _ _
      _ = 6 := by simp [Fintype.card_perm]; decide

private lemma log_factorial_bounds (m : ℕ) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) ∧
      Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hfac_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm_pos m
    constructor
    · have hexp := Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m
      have hlog := Real.log_le_log (div_pos hpow_pos hfac_pos) hexp
      rw [Real.log_div hpow_pos.ne' hfac_pos.ne', Real.log_pow, Real.log_exp] at hlog
      linarith
    · have hle : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
      have hlog := Real.log_le_log hfac_pos hle
      rwa [Real.log_pow] at hlog

private lemma abs_log_factorial_sub_mul_log_le (n j : ℕ) (hn : 1 ≤ n) (hjn : j ≤ n) :
    |Real.log (j.factorial : ℝ) - (j : ℝ) * Real.log n| ≤ n := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hj_pos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hjnR : (j : ℝ) ≤ n := by exact_mod_cast hjn
    obtain ⟨hlo, hhi⟩ := log_factorial_bounds j
    have hlog_le : Real.log (j : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hj_pos hjnR
    have hup : (j : ℝ) * Real.log j ≤ (j : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_left hlog_le hj_pos.le
    have hdiv : Real.log ((n : ℝ) / j) ≤ (n : ℝ) / j - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hn_pos hj_pos)
    rw [Real.log_div hn_pos.ne' hj_pos.ne'] at hdiv
    have hmul : (j : ℝ) * (Real.log n - Real.log j) ≤ (j : ℝ) * ((n : ℝ) / j - 1) :=
      mul_le_mul_of_nonneg_left hdiv hj_pos.le
    have hsimp : (j : ℝ) * ((n : ℝ) / j - 1) = (n : ℝ) - j := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hj_pos.ne']
    rw [hsimp] at hmul
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma one_sub_sqrt_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 - Real.sqrt (1 - x) ∧ 1 - Real.sqrt (1 - x) ≤ x := by
  have h1x0 : 0 ≤ 1 - x := by linarith
  have h1x1 : 1 - x ≤ 1 := by linarith
  have hhi : Real.sqrt (1 - x) ≤ 1 := by
    calc
      Real.sqrt (1 - x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1x1
      _ = 1 := Real.sqrt_one
  have hlo : 1 - x ≤ Real.sqrt (1 - x) := by
    calc
      1 - x = Real.sqrt ((1 - x) ^ 2) := (Real.sqrt_sq h1x0).symm
      _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt (by nlinarith)
  exact ⟨by linarith, by linarith⟩

private lemma abs_log_phi_sub_le
    (h46 : ∀ (n k : ℕ), 4 ≤ n → 3 ≤ k → k ≤ n →
      (n.factorial : ℝ) / (((k : ℝ) - 1) * n) ≤ bigC n k ∧
        (bigC n k : ℝ) ≤ 2 ^ n * n.factorial / ((k : ℝ) - 1))
    (h411 : ∀ (n k : ℕ), 4 ≤ n → n + 1 ≤ k →
      k ≤ n * (n + 1) / 2 → k ≠ n * (n + 1) / 2 - 1 →
      Real.Gamma ((n : ℝ) - i₀ n k) / (n * Real.exp n) ≤ bigC n k ∧
        (bigC n k : ℝ) ≤ 2 ^ n * Real.Gamma ((n : ℝ) - i₀ n k))
    (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Real.log (φ n x) - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n)| ≤ 7 * (n : ℝ) := by
  rcases hx with ⟨hx0, hx1⟩
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - x) := Real.sqrt_nonneg _
  have hsqrt_le_one : Real.sqrt (1 - x) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (by linarith : 1 - x ≤ 1)
  have hlog2_le_one : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  by_cases hn4 : 4 ≤ n
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn_ge4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlogn_le : Real.log (n : ℝ) ≤ n := Real.log_le_self hn_pos.le
    have hA_pos : (0 : ℝ) < (n : ℝ) * (n + 1) / 2 := by positivity
    have hnn1_pos : (0 : ℝ) < (n : ℝ) * (n + 1) := by positivity
    by_cases hc1 : x < 6 / ((n : ℝ) * (n + 1))
    · -- Case 1: `x < 6 / (n(n+1))`, `φ n x = (n - 1)!`
      have hφ : φ n x = (n - 1).factorial := by
        simp only [φ, hc1, ↓reduceIte]
        exact bigC_one n (by omega)
      rw [hφ]
      have hn_sub : n - 1 ≤ n := Nat.sub_le n 1
      have hfac_log := abs_log_factorial_sub_mul_log_le n (n - 1) (by omega) hn_sub
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hn1_cast] at hfac_log
      obtain ⟨h1s_lo, h1s_hi⟩ := one_sub_sqrt_one_sub_bounds hx0 hx1
      have hx_term :
          |(1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n)| ≤ 2 * (n : ℝ) := by
        rw [abs_of_nonneg (mul_nonneg h1s_lo (by positivity))]
        calc
          (1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n)
              ≤ x * ((n : ℝ) * Real.log n) :=
            mul_le_mul_of_nonneg_right h1s_hi (by positivity)
          _ ≤ (6 / ((n : ℝ) * (n + 1))) * ((n : ℝ) * (n : ℝ)) := by
            apply mul_le_mul hc1.le
            · exact mul_le_mul_of_nonneg_left hlogn_le hn_pos.le
            · positivity
            · positivity
          _ = 6 * (n : ℝ) / ((n : ℝ) + 1) := by field_simp [hn_pos.ne']
          _ ≤ 6 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            linarith
          _ ≤ 2 * (n : ℝ) := by linarith
      have hsplit :
          Real.log (((n - 1).factorial : ℝ)) - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n) =
            (Real.log (((n - 1).factorial : ℝ)) - ((n : ℝ) - 1) * Real.log n) -
              Real.log n + (1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n) := by ring
      rw [hsplit]
      have h1 :
          |(Real.log (((n - 1).factorial : ℝ)) - ((n : ℝ) - 1) * Real.log n) - Real.log n| ≤
            2 * (n : ℝ) := by
        calc
          |(Real.log (((n - 1).factorial : ℝ)) - ((n : ℝ) - 1) * Real.log n) - Real.log n|
              ≤ |Real.log (((n - 1).factorial : ℝ)) - ((n : ℝ) - 1) * Real.log n| +
                  |Real.log (n : ℝ)| := abs_sub _ _
          _ ≤ (n : ℝ) + (n : ℝ) := add_le_add hfac_log (by rwa [abs_of_pos hlogn_pos])
          _ = 2 * (n : ℝ) := by ring
      calc
        |(Real.log (((n - 1).factorial : ℝ)) - ((n : ℝ) - 1) * Real.log n) - Real.log n +
            (1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n)|
            ≤ |(Real.log (((n - 1).factorial : ℝ)) - ((n : ℝ) - 1) * Real.log n) - Real.log n| +
                |(1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n)| := abs_add_le _ _
        _ ≤ 2 * (n : ℝ) + 2 * (n : ℝ) := add_le_add h1 hx_term
        _ ≤ 7 * (n : ℝ) := by linarith
    · by_cases hc2 : 1 - 2 / ((n : ℝ) * (n + 1)) ≤ x
      · -- Case 4: `1 - 2 / (n(n+1)) ≤ x ≤ 1`, `φ n x = 1`
        have hφ : φ n x = 1 := by
          simp only [φ, hc1, hc2, ↓reduceIte]
          exact bigC_max n (by omega)
        rw [hφ, Nat.cast_one, Real.log_one, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg hsqrt_nonneg (by positivity))]
        have h1x_le : 1 - x ≤ (2 / (n : ℝ)) ^ 2 := by
          calc
            1 - x ≤ 2 / ((n : ℝ) * (n + 1)) := by linarith
            _ ≤ (2 / (n : ℝ)) ^ 2 := by
              rw [div_pow, div_le_div_iff₀ hnn1_pos (sq_pos_of_pos hn_pos)]
              nlinarith
        have hsqrt_le : Real.sqrt (1 - x) ≤ 2 / (n : ℝ) := by
          calc
            Real.sqrt (1 - x) ≤ Real.sqrt ((2 / (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1x_le
            _ = 2 / (n : ℝ) := Real.sqrt_sq (by positivity)
        calc
          Real.sqrt (1 - x) * ((n : ℝ) * Real.log n)
              ≤ (2 / (n : ℝ)) * ((n : ℝ) * Real.log n) :=
            mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
          _ = 2 * Real.log n := by field_simp [hn_pos.ne']
          _ ≤ 2 * (n : ℝ) := by linarith
          _ ≤ 7 * (n : ℝ) := by linarith
      · -- Middle region: `6 / (n(n+1)) ≤ x < 1 - 2 / (n(n+1))`
        let k : ℕ := ⌊(n : ℝ) * (n + 1) / 2 * x⌋₊
        have hφ : φ n x = bigC n k := by
          simp only [φ, hc1, hc2, ↓reduceIte]
          rfl
        push Not at hc1 hc2
        rw [hφ]
        by_cases hc3 : x < 2 / (n : ℝ)
        · -- Case 2: `6 / (n(n+1)) ≤ x < 2 / n`, `3 ≤ k ≤ n`, Proposition 4.6
          have hAx_lo : (3 : ℝ) ≤ (n : ℝ) * (n + 1) / 2 * x := by
            calc
              (3 : ℝ) = (n : ℝ) * (n + 1) / 2 * (6 / ((n : ℝ) * (n + 1))) := by
                field_simp [hn_pos.ne']
                ring
              _ ≤ (n : ℝ) * (n + 1) / 2 * x := mul_le_mul_of_nonneg_left hc1 hA_pos.le
          have hAx_hi : (n : ℝ) * (n + 1) / 2 * x < (n : ℝ) + 1 := by
            calc
              (n : ℝ) * (n + 1) / 2 * x < (n : ℝ) * (n + 1) / 2 * (2 / (n : ℝ)) :=
                mul_lt_mul_of_pos_left hc3 hA_pos
              _ = (n : ℝ) + 1 := by field_simp [hn_pos.ne']
          have hk3 : 3 ≤ k := Nat.le_floor (by exact_mod_cast hAx_lo)
          have hkn : k ≤ n := by
            have hklt : k < n + 1 :=
              (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hAx_hi)
            omega
          obtain ⟨hC_lo, hC_hi⟩ := h46 n k hn4 hk3 hkn
          have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
            linarith
          have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
            linarith
          have hk1_le_n : (k : ℝ) - 1 ≤ n := by
            have : (k : ℝ) ≤ n := by exact_mod_cast hkn
            linarith
          have hfac_pos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
          have hlhs_pos : (0 : ℝ) < (n.factorial : ℝ) / (((k : ℝ) - 1) * n) :=
            div_pos hfac_pos (mul_pos hk1_pos hn_pos)
          have hbigC_pos : (0 : ℝ) < bigC n k := lt_of_lt_of_le hlhs_pos hC_lo
          obtain ⟨hfac_lo, hfac_hi⟩ := log_factorial_bounds n
          have hlogC_lo : (n : ℝ) * Real.log n - 3 * (n : ℝ) ≤ Real.log (bigC n k) := by
            have hlog1 := Real.log_le_log hlhs_pos hC_lo
            rw [Real.log_div hfac_pos.ne' (mul_pos hk1_pos hn_pos).ne',
              Real.log_mul hk1_pos.ne' hn_pos.ne'] at hlog1
            have hlogk1 : Real.log ((k : ℝ) - 1) ≤ Real.log n :=
              Real.log_le_log hk1_pos hk1_le_n
            linarith
          have hlogC_hi : Real.log (bigC n k) ≤ (n : ℝ) * Real.log n + (n : ℝ) := by
            have hC_hi' : (bigC n k : ℝ) ≤ (2 : ℝ) ^ n * n.factorial :=
              hC_hi.trans (div_le_self (by positivity) hk1_ge1)
            have hlog2 := Real.log_le_log hbigC_pos hC_hi'
            rw [Real.log_mul (by positivity) hfac_pos.ne', Real.log_pow] at hlog2
            nlinarith
          have hlogC_abs : |Real.log (bigC n k) - (n : ℝ) * Real.log n| ≤ 3 * (n : ℝ) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          obtain ⟨h1s_lo, h1s_hi⟩ := one_sub_sqrt_one_sub_bounds hx0 hx1
          have hx_term :
              |(1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n)| ≤ 2 * (n : ℝ) := by
            rw [abs_of_nonneg (mul_nonneg h1s_lo (by positivity))]
            calc
              (1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n)
                  ≤ x * ((n : ℝ) * Real.log n) :=
                mul_le_mul_of_nonneg_right h1s_hi (by positivity)
              _ ≤ (2 / (n : ℝ)) * ((n : ℝ) * Real.log n) :=
                mul_le_mul_of_nonneg_right hc3.le (by positivity)
              _ = 2 * Real.log n := by field_simp [hn_pos.ne']
              _ ≤ 2 * (n : ℝ) := by linarith
          have hsplit :
              Real.log (bigC n k) - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n) =
                (Real.log (bigC n k) - (n : ℝ) * Real.log n) +
                  (1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n) := by ring
          rw [hsplit]
          calc
            |(Real.log (bigC n k) - (n : ℝ) * Real.log n) +
                (1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n)|
                ≤ |Real.log (bigC n k) - (n : ℝ) * Real.log n| +
                    |(1 - Real.sqrt (1 - x)) * ((n : ℝ) * Real.log n)| := abs_add_le _ _
            _ ≤ 3 * (n : ℝ) + 2 * (n : ℝ) := add_le_add hlogC_abs hx_term
            _ ≤ 7 * (n : ℝ) := by linarith
        · -- Case 3: `2 / n ≤ x < 1 - 2 / (n(n+1))`, Proposition 4.11 and Lemma 4.12
          push Not at hc3
          let N : ℕ := n * (n + 1) / 2
          have hNR : (N : ℝ) = (n : ℝ) * (n + 1) / 2 := natCast_choose_two_add n
          have hN_ge1 : 1 ≤ N := by
            have : (1 : ℝ) < (N : ℝ) := by rw [hNR]; nlinarith
            exact_mod_cast this.le
          have hAx_lo : (n : ℝ) + 1 ≤ (n : ℝ) * (n + 1) / 2 * x := by
            calc
              (n : ℝ) + 1 = (n : ℝ) * (n + 1) / 2 * (2 / (n : ℝ)) := by
                field_simp [hn_pos.ne']
              _ ≤ (n : ℝ) * (n + 1) / 2 * x := mul_le_mul_of_nonneg_left hc3 hA_pos.le
          have hAx_hi : (n : ℝ) * (n + 1) / 2 * x < ((N - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hN_ge1, Nat.cast_one, hNR]
            calc
              (n : ℝ) * (n + 1) / 2 * x
                  < (n : ℝ) * (n + 1) / 2 * (1 - 2 / ((n : ℝ) * (n + 1))) :=
                mul_lt_mul_of_pos_left hc2 hA_pos
              _ = (n : ℝ) * (n + 1) / 2 - 1 := by field_simp [hn_pos.ne']
          have hk_lo : n + 1 ≤ k := Nat.le_floor (by exact_mod_cast hAx_lo)
          have hk_lt_N1 : k < N - 1 := (Nat.floor_lt (by positivity)).mpr hAx_hi
          have hkN : k ≤ n * (n + 1) / 2 := by dsimp [N] at hk_lt_N1; omega
          have hkN1 : k ≠ n * (n + 1) / 2 - 1 := by dsimp [N] at hk_lt_N1; omega
          obtain ⟨hC_lo, hC_hi⟩ := h411 n k hn4 hk_lo hkN hkN1
          have h412 := Lemma4_12.main n hn4 x ⟨hc3, hc2.le⟩
          change |(n : ℝ) - (i₀ n k : ℝ) - (n : ℝ) * Real.sqrt (1 - x)| ≤ 3 at h412
          have hi0_lt : i₀ n k < n :=
            lt_of_le_of_lt (Nat.findGreatest_le (n - 1)) (by omega)
          let j : ℕ := n - i₀ n k - 1
          have hj_le : j ≤ n := by dsimp [j]; omega
          have hj_cast : ((j : ℝ) + 1) = (n : ℝ) - (i₀ n k : ℝ) := by
            dsimp [j]
            rw [Nat.cast_sub (by omega : 1 ≤ n - i₀ n k),
              Nat.cast_sub (Nat.le_of_lt hi0_lt), Nat.cast_one]
            ring
          have hGamma : Real.Gamma ((n : ℝ) - i₀ n k) = (j.factorial : ℝ) := by
            rw [← hj_cast, Real.Gamma_nat_eq_factorial]
          rw [hGamma] at hC_lo hC_hi
          have hjfac_pos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
          have hlhs_pos : (0 : ℝ) < (j.factorial : ℝ) / ((n : ℝ) * Real.exp n) :=
            div_pos hjfac_pos (mul_pos hn_pos (Real.exp_pos _))
          have hbigC_pos : (0 : ℝ) < bigC n k := lt_of_lt_of_le hlhs_pos hC_lo
          have hlogC_lo : Real.log (j.factorial : ℝ) - 2 * (n : ℝ) ≤ Real.log (bigC n k) := by
            have hlog1 := Real.log_le_log hlhs_pos hC_lo
            rw [Real.log_div hjfac_pos.ne' (mul_pos hn_pos (Real.exp_pos _)).ne',
              Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog1
            linarith
          have hlogC_hi : Real.log (bigC n k) ≤ Real.log (j.factorial : ℝ) + (n : ℝ) := by
            have hlog2 := Real.log_le_log hbigC_pos hC_hi
            rw [Real.log_mul (by positivity) hjfac_pos.ne', Real.log_pow] at hlog2
            nlinarith
          have hpart1 : |Real.log (bigC n k) - Real.log (j.factorial : ℝ)| ≤ 2 * (n : ℝ) :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have hpart2 : |Real.log (j.factorial : ℝ) - (j : ℝ) * Real.log n| ≤ (n : ℝ) :=
            abs_log_factorial_sub_mul_log_le n j (by omega) hj_le
          have hj_approx : |(j : ℝ) - (n : ℝ) * Real.sqrt (1 - x)| ≤ 4 := by
            rw [← hj_cast] at h412
            exact abs_le.mpr ⟨by linarith [(abs_le.mp h412).1], by linarith [(abs_le.mp h412).2]⟩
          have hpart3 :
              |(j : ℝ) * Real.log n - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n)| ≤
                4 * (n : ℝ) := by
            have hrew :
                (j : ℝ) * Real.log n - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n) =
                  ((j : ℝ) - (n : ℝ) * Real.sqrt (1 - x)) * Real.log n := by ring
            rw [hrew, abs_mul, abs_of_pos hlogn_pos]
            calc
              |(j : ℝ) - (n : ℝ) * Real.sqrt (1 - x)| * Real.log n
                  ≤ 4 * Real.log n := mul_le_mul_of_nonneg_right hj_approx hlogn_pos.le
              _ ≤ 4 * (n : ℝ) := by linarith
          have hsplit :
              Real.log (bigC n k) - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n) =
                (Real.log (bigC n k) - Real.log (j.factorial : ℝ)) +
                  (Real.log (j.factorial : ℝ) - (j : ℝ) * Real.log n) +
                  ((j : ℝ) * Real.log n - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n)) := by
            ring
          rw [hsplit]
          calc
            |(Real.log (bigC n k) - Real.log (j.factorial : ℝ)) +
                (Real.log (j.factorial : ℝ) - (j : ℝ) * Real.log n) +
                ((j : ℝ) * Real.log n - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n))|
                ≤ |(Real.log (bigC n k) - Real.log (j.factorial : ℝ)) +
                    (Real.log (j.factorial : ℝ) - (j : ℝ) * Real.log n)| +
                    |(j : ℝ) * Real.log n - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n)| :=
              abs_add_le _ _
            _ ≤ |Real.log (bigC n k) - Real.log (j.factorial : ℝ)| +
                  |Real.log (j.factorial : ℝ) - (j : ℝ) * Real.log n| +
                  |(j : ℝ) * Real.log n - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n)| := by
              linarith [abs_add_le
                (Real.log (bigC n k) - Real.log (j.factorial : ℝ))
                (Real.log (j.factorial : ℝ) - (j : ℝ) * Real.log n)]
            _ ≤ 2 * (n : ℝ) + (n : ℝ) + 4 * (n : ℝ) := by linarith
            _ = 7 * (n : ℝ) := by ring
  · -- Small `n`: `n = 2` or `n = 3`
    have hn_cases : n = 2 ∨ n = 3 := by omega
    rcases hn_cases with rfl | rfl
    · -- `n = 2`
      have hφ2 : φ 2 x = 1 := by
        unfold φ
        split_ifs with hc1 hc2
        · exact bigC_one 2 (by omega)
        · exact bigC_max 2 (by omega)
        · exfalso
          norm_num at hc1 hc2
          linarith
      rw [hφ2]
      push_cast
      rw [Real.log_one, zero_sub, abs_neg]
      have hlog2_nonneg : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      rw [abs_of_nonneg (mul_nonneg hsqrt_nonneg (by positivity))]
      nlinarith
    · -- `n = 3`
      have hφ3 : 1 ≤ φ 3 x ∧ φ 3 x ≤ 6 := by
        unfold φ
        split_ifs with hc1 hc2
        · rw [bigC_one 3 (by omega)]
          decide
        · rw [bigC_max 3 (by omega)]
          omega
        · norm_num at hc1 hc2 ⊢
          have hk3 : 3 ≤ ⌊6 * x⌋₊ := Nat.le_floor (by norm_num; linarith)
          have hk4 : ⌊6 * x⌋₊ ≤ 4 := by
            have hklt : ⌊6 * x⌋₊ < 5 :=
              (Nat.floor_lt (by positivity)).mpr (by norm_num; linarith)
            omega
          exact bigC_three_bounds ⌊6 * x⌋₊ hk3 hk4
      have hφ3_lo : (1 : ℝ) ≤ φ 3 x := by exact_mod_cast hφ3.1
      have hφ3_hi : (φ 3 x : ℝ) ≤ 6 := by exact_mod_cast hφ3.2
      have hlog_lo : 0 ≤ Real.log (φ 3 x) := Real.log_nonneg hφ3_lo
      have hlog_hi : Real.log (φ 3 x) ≤ 6 :=
        (Real.log_le_log (by positivity) hφ3_hi).trans (Real.log_le_self (by norm_num))
      have hlog3_nonneg : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
      have hlog3_hi : Real.log (3 : ℝ) ≤ 3 := Real.log_le_self (by norm_num)
      push_cast
      have hterm_lo : 0 ≤ Real.sqrt (1 - x) * (3 * Real.log 3) := by positivity
      have hterm_hi : Real.sqrt (1 - x) * (3 * Real.log 3) ≤ 9 := by nlinarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Theorem 4.1, conditional on Propositions 4.6 and 4.11. -/
theorem main_of
    (h46 : ∀ (n k : ℕ), 4 ≤ n → 3 ≤ k → k ≤ n →
      (n.factorial : ℝ) / (((k : ℝ) - 1) * n) ≤ bigC n k ∧
        (bigC n k : ℝ) ≤ 2 ^ n * n.factorial / ((k : ℝ) - 1))
    (h411 : ∀ (n k : ℕ), 4 ≤ n → n + 1 ≤ k →
      k ≤ n * (n + 1) / 2 → k ≠ n * (n + 1) / 2 - 1 →
      Real.Gamma ((n : ℝ) - i₀ n k) / (n * Real.exp n) ≤ bigC n k ∧
        (bigC n k : ℝ) ≤ 2 ^ n * Real.Gamma ((n : ℝ) - i₀ n k)) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |Real.log (φ n x) / (n * Real.log n) - Real.sqrt (1 - x)| ≤ C / Real.log n := by
  refine ⟨7, fun n hn x hx => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hnlog_pos : 0 < (n : ℝ) * Real.log n := mul_pos hn_pos hlog_pos
  have hbound := abs_log_phi_sub_le h46 h411 n hn x hx
  have hrew :
      Real.log (φ n x) / ((n : ℝ) * Real.log n) - Real.sqrt (1 - x) =
        (Real.log (φ n x) - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n)) /
          ((n : ℝ) * Real.log n) := by
    rw [sub_div, mul_div_cancel_right₀ _ hnlog_pos.ne']
  rw [hrew, abs_div, abs_of_pos hnlog_pos]
  calc
    |Real.log (φ n x) - Real.sqrt (1 - x) * ((n : ℝ) * Real.log n)| / ((n : ℝ) * Real.log n)
        ≤ (7 * (n : ℝ)) / ((n : ℝ) * Real.log n) :=
      div_le_div_of_nonneg_right hbound hnlog_pos.le
    _ = 7 / Real.log (n : ℝ) := by field_simp [hn_pos.ne', hlog_pos.ne']

end PermutationRecords.Proofs.Theorem4_1
