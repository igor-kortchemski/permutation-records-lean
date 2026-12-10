module

public import Mathlib.Data.Nat.Choose.Bounds
public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Lemma5_3

/-!
# Proof of Proposition 5.2

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

namespace PermutationRecords.Proofs.Proposition5_2

open Finset Filter Topology

/-- When `1 ≤ m` and `temmeU₁ n m > 0`, `temmeU₁ n m` satisfies the saddle-point equation. -/
private lemma temmeU₁_saddle (n m : ℕ) (hm : 1 ≤ m) (hu₁ : 0 < temmeU₁ n m) :
    ∑ j ∈ Icc 1 n, 1 / (temmeU₁ n m + j) = m / temmeU₁ n m := by
  let S : Set ℝ := {u : ℝ | 0 < u ∧ ∑ j ∈ Icc 1 n, 1 / (u + j) = m / u}
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : temmeU₁ n m = 0 := by
      rw [temmeU₁, show {u : ℝ | 0 < u ∧ ∑ j ∈ Icc 1 n, 1 / (u + j) = m / u} = ∅ from h,
        Real.sSup_empty]
    linarith
  have hS_bdd : BddAbove S := by
    by_contra h
    have h0 : temmeU₁ n m = 0 := Real.sSup_of_not_bddAbove h
    linarith
  let F : ℝ → ℝ := fun u => ∑ j ∈ Icc 1 n, u / (u + j)
  have hF_cont : ContinuousOn F (Set.Ici 0) := by
    apply continuousOn_finsetSum
    intro j hj
    apply ContinuousOn.div continuousOn_id (continuousOn_id.add continuousOn_const)
    intro u hu
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
    have hu0 : (0 : ℝ) ≤ u := hu
    exact ne_of_gt (add_pos_of_nonneg_of_pos hu0 (by linarith))
  have hS_eq : S = Set.Ici 0 ∩ F ⁻¹' {(m : ℝ)} := by
    ext u
    simp only [S, F, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hs⟩
      refine ⟨hu.le, ?_⟩
      have hmul : ∑ j ∈ Icc 1 n, u / (u + j) = u * ∑ j ∈ Icc 1 n, 1 / (u + j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
      rw [hmul, hs, mul_div_cancel₀ _ hu.ne']
    · rintro ⟨hu, hFu⟩
      have hu_ne : u ≠ 0 := by
        rintro rfl
        simp only [zero_div, sum_const_zero] at hFu
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hu_pos : 0 < u := lt_of_le_of_ne hu hu_ne.symm
      refine ⟨hu_pos, ?_⟩
      rw [eq_div_iff hu_pos.ne']
      have hmul : (∑ j ∈ Icc 1 n, 1 / (u + j)) * u = ∑ j ∈ Icc 1 n, u / (u + j) := by
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        ring
      rw [hmul, hFu]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact hF_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  exact (hS_closed.csSup_mem hS_ne hS_bdd).2

/-- At a positive root of the saddle-point equation, `ϕ''(u) = ∑_{j=1}^n j / (u (u + j)²)`. -/
private lemma temmePhi''_eq_sum (n m : ℕ) {u : ℝ} (hu : 0 < u)
    (hsaddle : ∑ j ∈ Icc 1 n, 1 / (u + j) = m / u) :
    temmePhi'' n m u = ∑ j ∈ Icc 1 n, (j : ℝ) / (u * (u + j) ^ 2) := by
  unfold temmePhi''
  have hm_div : (m : ℝ) / u ^ 2 = ∑ j ∈ Icc 1 n, 1 / (u * (u + j)) := by
    have h1 : (m : ℝ) / u ^ 2 = (1 / u) * ((m : ℝ) / u) := by ring
    rw [h1, ← hsaddle, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    exact one_div_mul_one_div u (u + j)
  rw [hm_div, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  have huj : (0 : ℝ) < u + j := by linarith
  field_simp [hu.ne', huj.ne']
  ring

/-- Polynomial bounds on `temmePhi'' n m u` when `c₁ n ≤ u ≤ c₂ n` and `u` solves the
saddle-point equation. -/
private lemma temmePhi''_bounds (n m : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n)
    {c₁ c₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu_lo : c₁ * n ≤ u) (hu_hi : u ≤ c₂ * n)
    (hsaddle : ∑ j ∈ Icc 1 n, 1 / (u + j) = m / u) :
    1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 2) ≤ temmePhi'' n m u ∧
      temmePhi'' n m u ≤ 1 / (c₁ ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos hc₁ hn_pos) hu_lo
  constructor
  · rw [temmePhi''_eq_sum n m hu_pos hsaddle]
    have hterm : ∀ j ∈ Icc 1 n,
        1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 3) ≤ (j : ℝ) / (u * (u + j) ^ 2) := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hj).2
      have huj_pos : 0 < u + j := by linarith
      have huj_hi : u + j ≤ (c₂ + 1) * n := by nlinarith
      have hsq : (u + j) ^ 2 ≤ ((c₂ + 1) * (n : ℝ)) ^ 2 := by nlinarith
      have hden_le : u * (u + j) ^ 2 ≤ c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 3 := by
        calc
          u * (u + j) ^ 2 ≤ (c₂ * (n : ℝ)) * ((c₂ + 1) * (n : ℝ)) ^ 2 :=
            mul_le_mul hu_hi hsq (sq_nonneg _) (by positivity)
          _ = c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 3 := by ring
      calc
        1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 3) ≤ 1 / (u * (u + j) ^ 2) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hden_le
        _ ≤ (j : ℝ) / (u * (u + j) ^ 2) :=
          div_le_div_of_nonneg_right hj1 (by positivity)
    calc
      1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 2)
          = (n : ℝ) * (1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 3)) := by
            field_simp [hn_pos.ne']
      _ = (Icc 1 n).card • (1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 3)) := by simp
      _ ≤ ∑ j ∈ Icc 1 n, (j : ℝ) / (u * (u + j) ^ 2) := by
            apply card_nsmul_le_sum
            exact hterm
  · unfold temmePhi''
    have hsum_nonneg : (0 : ℝ) ≤ ∑ j ∈ Icc 1 n, 1 / (u + j) ^ 2 :=
      sum_nonneg fun j _ => by positivity
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hu_sq : (c₁ * (n : ℝ)) ^ 2 ≤ u ^ 2 := by nlinarith [mul_pos hc₁ hn_pos]
    calc
      (m : ℝ) / u ^ 2 - ∑ j ∈ Icc 1 n, 1 / (u + j) ^ 2 ≤ (m : ℝ) / u ^ 2 := by linarith
      _ ≤ (n : ℝ) / u ^ 2 := div_le_div_of_nonneg_right hmnR (by positivity)
      _ ≤ (n : ℝ) / (c₁ * (n : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left hn_pos.le (by positivity) hu_sq
      _ = 1 / (c₁ ^ 2 * (n : ℝ)) := by
        field_simp [hn_pos.ne', hc₁.ne']

/-- Positivity and `O(n)` bound for `Real.log (temmeG n m)`. -/
private lemma abs_log_temmeG_le (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hu_lo : c₁ * n ≤ temmeU₁ n m) (hu_hi : temmeU₁ n m ≤ c₂ * n)
    (hφ_lo : 1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 2) ≤ temmePhi'' n m (temmeU₁ n m))
    (hφ_hi : temmePhi'' n m (temmeU₁ n m) ≤ 1 / (c₁ ^ 2 * (n : ℝ))) :
    0 < temmeG n m ∧
      |Real.log (temmeG n m)| ≤
        (|Real.log (c₁ / c₂)| + |Real.log (Real.sqrt c₂ * (c₂ + 1) / c₁)| + 1) * n := by
  let u₁ : ℝ := temmeU₁ n m
  let φ₂ : ℝ := temmePhi'' n m u₁
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hnm1 : (1 : ℝ) ≤ (n : ℝ) - m := by linarith
  have hm_le : (m : ℝ) ≤ n := by linarith
  have hnm_le : (n : ℝ) - m ≤ n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le (mul_pos hc₁ hn_pos) hu_lo
  have hφ₂_pos : 0 < φ₂ := lt_of_lt_of_le (by positivity) hφ_lo
  let Q : ℝ := (m : ℝ) * ((n : ℝ) - m) / ((n : ℝ) * φ₂)
  have hnφ_hi : (n : ℝ) * φ₂ ≤ 1 / c₁ ^ 2 := by
    calc
      (n : ℝ) * φ₂ ≤ (n : ℝ) * (1 / (c₁ ^ 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hφ_hi hn_pos.le
      _ = 1 / c₁ ^ 2 := by field_simp [hn_pos.ne', hc₁.ne']
  have hQ_lo : c₁ ^ 2 ≤ Q := by
    calc
      c₁ ^ 2 = 1 / (1 / c₁ ^ 2) := by field_simp [hc₁.ne']
      _ ≤ 1 / ((n : ℝ) * φ₂) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hnφ_hi
      _ ≤ ((m : ℝ) * ((n : ℝ) - m)) / ((n : ℝ) * φ₂) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hsqrt_lo : c₁ ≤ Real.sqrt Q := by
    calc
      c₁ = Real.sqrt (c₁ ^ 2) := (Real.sqrt_sq hc₁.le).symm
      _ ≤ Real.sqrt Q := Real.sqrt_le_sqrt hQ_lo
  have hinv_lo : (c₂ * (n : ℝ))⁻¹ ≤ u₁⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one hu₁_pos hu_hi
  let L₁ : ℝ := c₁ / c₂
  have hL₁_pos : 0 < L₁ := div_pos hc₁ hc₂
  have hG_lo : L₁ / (n : ℝ) ≤ temmeG n m := by
    calc
      L₁ / (n : ℝ) = (c₂ * (n : ℝ))⁻¹ * c₁ := by
        dsimp [L₁]
        field_simp [hc₂.ne', hn_pos.ne']
      _ ≤ u₁⁻¹ * Real.sqrt Q :=
        mul_le_mul hinv_lo hsqrt_lo hc₁.le (inv_nonneg.2 hu₁_pos.le)
      _ = temmeG n m := rfl
  have hG_pos : 0 < temmeG n m := lt_of_lt_of_le (div_pos hL₁_pos hn_pos) hG_lo
  have hnφ_lo : 1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ)) ≤ (n : ℝ) * φ₂ := by
    calc
      1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ))
          = (n : ℝ) * (1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 2)) := by
            field_simp [hn_pos.ne', hc₂.ne']
      _ ≤ (n : ℝ) * φ₂ := mul_le_mul_of_nonneg_left hφ_lo hn_pos.le
  have hn34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    have h : 0 ≤ (n : ℝ) ^ 3 * ((n : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    linarith [show (n : ℝ) ^ 3 * ((n : ℝ) - 1) = (n : ℝ) ^ 4 - (n : ℝ) ^ 3 by ring]
  have hQ_hi : Q ≤ (Real.sqrt c₂ * (c₂ + 1) * (n : ℝ) ^ 2) ^ 2 := by
    calc
      Q ≤ (n : ℝ) ^ 2 / ((n : ℝ) * φ₂) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ (n : ℝ) ^ 2 / (1 / (c₂ * (c₂ + 1) ^ 2 * (n : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hnφ_lo
      _ = c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 3 := by field_simp [hn_pos.ne', hc₂.ne']
      _ ≤ c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hn34 (by positivity)
      _ = (Real.sqrt c₂ * (c₂ + 1) * (n : ℝ) ^ 2) ^ 2 := by
        have hsq : Real.sqrt c₂ ^ 2 = c₂ := Real.sq_sqrt hc₂.le
        calc
          c₂ * (c₂ + 1) ^ 2 * (n : ℝ) ^ 4
              = Real.sqrt c₂ ^ 2 * (c₂ + 1) ^ 2 * (n : ℝ) ^ 4 := by rw [hsq]
          _ = (Real.sqrt c₂ * (c₂ + 1) * (n : ℝ) ^ 2) ^ 2 := by ring
  have hsqrt_hi : Real.sqrt Q ≤ Real.sqrt c₂ * (c₂ + 1) * (n : ℝ) ^ 2 := by
    calc
      Real.sqrt Q ≤ Real.sqrt ((Real.sqrt c₂ * (c₂ + 1) * (n : ℝ) ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt hQ_hi
      _ = Real.sqrt c₂ * (c₂ + 1) * (n : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
  have hinv_hi : u₁⁻¹ ≤ (c₁ * (n : ℝ))⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hc₁ hn_pos) hu_lo
  let L₂ : ℝ := Real.sqrt c₂ * (c₂ + 1) / c₁
  have hL₂_pos : 0 < L₂ := by dsimp [L₂]; positivity
  have hG_hi : temmeG n m ≤ L₂ * (n : ℝ) := by
    calc
      temmeG n m = u₁⁻¹ * Real.sqrt Q := rfl
      _ ≤ (c₁ * (n : ℝ))⁻¹ * (Real.sqrt c₂ * (c₂ + 1) * (n : ℝ) ^ 2) :=
        mul_le_mul hinv_hi hsqrt_hi (Real.sqrt_nonneg _) (by positivity)
      _ = L₂ * (n : ℝ) := by
        dsimp [L₂]
        field_simp [hc₁.ne', hn_pos.ne']
  have hlog_lo : Real.log L₁ - Real.log n ≤ Real.log (temmeG n m) := by
    rw [← Real.log_div hL₁_pos.ne' hn_pos.ne']
    exact Real.log_le_log (div_pos hL₁_pos hn_pos) hG_lo
  have hlog_hi : Real.log (temmeG n m) ≤ Real.log L₂ + Real.log n := by
    rw [← Real.log_mul hL₂_pos.ne' hn_pos.ne']
    exact Real.log_le_log hG_pos hG_hi
  have hlogn_le : Real.log n ≤ n := Real.log_le_self hn_pos.le
  refine ⟨hG_pos, abs_le.2 ⟨?_, ?_⟩⟩
  · nlinarith [neg_abs_le (Real.log L₁), abs_nonneg (Real.log L₁), abs_nonneg (Real.log L₂)]
  · nlinarith [le_abs_self (Real.log L₂), abs_nonneg (Real.log L₁), abs_nonneg (Real.log L₂)]

/-- `O(n)` bound for `temmePhi n m u - (n - m) log n` when `c₁ n ≤ u ≤ c₂ n`. -/
private lemma abs_temmePhi_sub_le (n m : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n)
    {c₁ c₂ u : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hu_lo : c₁ * n ≤ u) (hu_hi : u ≤ c₂ * n) :
    |temmePhi n m u - ((n : ℝ) - m) * Real.log n| ≤
      (|Real.log c₁| + |Real.log (c₂ + 1)|) * n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos hc₁ hn_pos) hu_lo
  have hc₂1_pos : 0 < c₂ + 1 := by linarith
  have hprod : Real.log (∏ j ∈ Icc 1 n, (u + j)) = ∑ j ∈ Icc 1 n, Real.log (u + j) := by
    apply Real.log_prod
    intro j hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hsum_lo : (n : ℝ) * (Real.log c₁ + Real.log n) ≤ ∑ j ∈ Icc 1 n, Real.log (u + j) := by
    calc
      (n : ℝ) * (Real.log c₁ + Real.log n)
          = (Icc 1 n).card • (Real.log c₁ + Real.log n) := by simp; ring
      _ ≤ ∑ j ∈ Icc 1 n, Real.log (u + j) := by
        apply card_nsmul_le_sum
        intro j _
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        rw [← Real.log_mul hc₁.ne' hn_pos.ne']
        exact Real.log_le_log (mul_pos hc₁ hn_pos) (by linarith)
  have hsum_hi : ∑ j ∈ Icc 1 n, Real.log (u + j) ≤ (n : ℝ) * (Real.log (c₂ + 1) + Real.log n) := by
    calc
      ∑ j ∈ Icc 1 n, Real.log (u + j)
          ≤ (Icc 1 n).card • (Real.log (c₂ + 1) + Real.log n) := by
        apply sum_le_card_nsmul
        intro j hj
        have hjn : (j : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hj).2
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        rw [← Real.log_mul hc₂1_pos.ne' hn_pos.ne']
        exact Real.log_le_log (by linarith) (by nlinarith)
      _ = (n : ℝ) * (Real.log (c₂ + 1) + Real.log n) := by simp; ring
  have hlogu_lo : Real.log c₁ + Real.log n ≤ Real.log u := by
    rw [← Real.log_mul hc₁.ne' hn_pos.ne']
    exact Real.log_le_log (mul_pos hc₁ hn_pos) hu_lo
  have hlogu_hi : Real.log u ≤ Real.log (c₂ + 1) + Real.log n := by
    rw [← Real.log_mul hc₂1_pos.ne' hn_pos.ne']
    exact Real.log_le_log hu_pos (by nlinarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hmlogu_lo : (m : ℝ) * (Real.log c₁ + Real.log n) ≤ (m : ℝ) * Real.log u :=
    mul_le_mul_of_nonneg_left hlogu_lo hm0
  have hmlogu_hi : (m : ℝ) * Real.log u ≤ (m : ℝ) * (Real.log (c₂ + 1) + Real.log n) :=
    mul_le_mul_of_nonneg_left hlogu_hi hm0
  unfold temmePhi
  rw [hprod]
  apply abs_le.2
  constructor
  · nlinarith [neg_abs_le (Real.log c₁), le_abs_self (Real.log (c₂ + 1)),
      abs_nonneg (Real.log c₁), abs_nonneg (Real.log (c₂ + 1))]
  · nlinarith [le_abs_self (Real.log (c₂ + 1)), neg_abs_le (Real.log c₁),
      abs_nonneg (Real.log c₁), abs_nonneg (Real.log (c₂ + 1))]

/-- `O(n)` bound for `-n log(1 + t₁) + m log t₁` when `(x/2) n ≤ m ≤ x n`. -/
private lemma abs_t1_terms_le (n m : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hm_lo : (x / 2) * n ≤ m) (hm_hi : (m : ℝ) ≤ x * n) :
    |-(n : ℝ) * Real.log (1 + temmeT₁ n m) + (m : ℝ) * Real.log (temmeT₁ n m)| ≤
      (|Real.log (1 + x / (1 - x))| + |Real.log (x / 2)| + |Real.log (x / (1 - x))|) * n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmnR : (m : ℝ) ≤ n := hm_hi.trans (by nlinarith)
  have h1x : 0 < 1 - x := by linarith
  have hnm_lo : (1 - x) * n ≤ (n : ℝ) - m := by linarith
  have hnm_hi : (n : ℝ) - m ≤ n := by linarith
  have hnm_pos : 0 < (n : ℝ) - m := lt_of_lt_of_le (mul_pos h1x hn_pos) hnm_lo
  have ht_lo : x / 2 ≤ temmeT₁ n m := by
    unfold temmeT₁
    rw [le_div_iff₀ hnm_pos]
    nlinarith
  have ht_hi : temmeT₁ n m ≤ x / (1 - x) := by
    unfold temmeT₁
    rw [div_le_iff₀ hnm_pos]
    have h1 : (x / (1 - x)) * ((1 - x) * (n : ℝ)) = x * n := by
      field_simp [h1x.ne']
    have h2 : (x / (1 - x)) * ((1 - x) * (n : ℝ)) ≤ (x / (1 - x)) * ((n : ℝ) - m) :=
      mul_le_mul_of_nonneg_left hnm_lo (by positivity)
    linarith
  have ht_pos : 0 < temmeT₁ n m := lt_of_lt_of_le (by positivity) ht_lo
  have hlog1_lo : 0 ≤ Real.log (1 + temmeT₁ n m) :=
    Real.log_nonneg (by linarith)
  have hlog1_hi : Real.log (1 + temmeT₁ n m) ≤ Real.log (1 + x / (1 - x)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogt_lo : Real.log (x / 2) ≤ Real.log (temmeT₁ n m) :=
    Real.log_le_log (by positivity) ht_lo
  have hlogt_hi : Real.log (temmeT₁ n m) ≤ Real.log (x / (1 - x)) :=
    Real.log_le_log ht_pos ht_hi
  have hlogt_abs : |Real.log (temmeT₁ n m)| ≤
      |Real.log (x / 2)| + |Real.log (x / (1 - x))| := by
    apply abs_le.2
    constructor
    · linarith [neg_abs_le (Real.log (x / 2)), abs_nonneg (Real.log (x / (1 - x)))]
    · linarith [le_abs_self (Real.log (x / (1 - x))), abs_nonneg (Real.log (x / 2))]
  have h1_abs : |(n : ℝ) * Real.log (1 + temmeT₁ n m)| ≤
      |Real.log (1 + x / (1 - x))| * n := by
    rw [abs_mul, abs_of_pos hn_pos, abs_of_nonneg hlog1_lo]
    nlinarith [le_abs_self (Real.log (1 + x / (1 - x)))]
  have h2_abs : |(m : ℝ) * Real.log (temmeT₁ n m)| ≤
      (|Real.log (x / 2)| + |Real.log (x / (1 - x))|) * n := by
    rw [abs_mul, abs_of_nonneg hm0]
    calc
      (m : ℝ) * |Real.log (temmeT₁ n m)|
          ≤ (m : ℝ) * (|Real.log (x / 2)| + |Real.log (x / (1 - x))|) :=
            mul_le_mul_of_nonneg_left hlogt_abs hm0
      _ ≤ (n : ℝ) * (|Real.log (x / 2)| + |Real.log (x / (1 - x))|) :=
            mul_le_mul_of_nonneg_right hmnR (by positivity)
      _ = (|Real.log (x / 2)| + |Real.log (x / (1 - x))|) * n := by ring
  calc
    |-(n : ℝ) * Real.log (1 + temmeT₁ n m) + (m : ℝ) * Real.log (temmeT₁ n m)|
        ≤ |-(n : ℝ) * Real.log (1 + temmeT₁ n m)| + |(m : ℝ) * Real.log (temmeT₁ n m)| :=
          abs_add_le _ _
    _ = |(n : ℝ) * Real.log (1 + temmeT₁ n m)| + |(m : ℝ) * Real.log (temmeT₁ n m)| := by
          rw [neg_mul, abs_neg]
    _ ≤ (|Real.log (1 + x / (1 - x))| + |Real.log (x / 2)| + |Real.log (x / (1 - x))|) * n := by
          linarith

/-- `O(n)` bound for `Real.log (n.choose m)`. -/
private lemma abs_log_choose_le (n m : ℕ) (hmn : m ≤ n) :
    |Real.log (n.choose m : ℝ)| ≤ Real.log 2 * n := by
  have hpos_nat : 1 ≤ n.choose m := Nat.choose_pos hmn
  have h1 : (1 : ℝ) ≤ (n.choose m : ℝ) := by exact_mod_cast hpos_nat
  have h0 : 0 ≤ Real.log (n.choose m : ℝ) := Real.log_nonneg h1
  have hpow_nat : n.choose m ≤ 2 ^ n := Nat.choose_le_two_pow n m
  have hpow : (n.choose m : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hpow_nat
  have hhi : Real.log (n.choose m : ℝ) ≤ Real.log 2 * n := by
    calc
      Real.log (n.choose m : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
        Real.log_le_log (by linarith) hpow
      _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
      _ = Real.log 2 * n := mul_comm _ _
  rw [abs_of_nonneg h0]
  exact hhi

/-- Proposition 5.2: for `0 < x < 1` and `m = ⌊n x⌋`,
`ln(e^B g(t₁) binom(n, m)) / (n ln n) → 1 - x` as `n → ∞`. -/
theorem main (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => Real.log (temmeApprox n ⌊(n : ℝ) * x⌋₊) / (n * Real.log n))
      atTop (𝓝 (1 - x)) := by
  rcases hx with ⟨hx0, hx1⟩
  have h1x : 0 < 1 - x := by linarith
  let c₁ : ℝ := x ^ 2 / (6 * (4 / 3 - x))
  let c₂ : ℝ := x / (1 - x) + 1
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    have : (0 : ℝ) < 4 / 3 - x := by linarith
    positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  let K₁ : ℝ := |Real.log c₁| + |Real.log (c₂ + 1)|
  let K₂ : ℝ := |Real.log (1 + x / (1 - x))| + |Real.log (x / 2)| + |Real.log (x / (1 - x))|
  let K₃ : ℝ := |Real.log (c₁ / c₂)| + |Real.log (Real.sqrt c₂ * (c₂ + 1) / c₁)| + 1
  let K₄ : ℝ := Real.log 2
  let K : ℝ := K₁ + K₂ + K₃ + K₄
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_nat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h_log : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp h_nat
  have h_upper : Tendsto (fun n : ℕ => K * (Real.log (n : ℝ))⁻¹ + ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h_log)).add
      (tendsto_inv_atTop_zero.comp h_nat)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
  · exact Eventually.of_forall fun _ => norm_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (max (2 / x) (2 / (1 - x))))
  filter_upwards [Lemma5_3.main x ⟨hx0, hx1⟩, eventually_ge_atTop N] with n h53 hnN
  have hnNR : (N : ℝ) ≤ n := by exact_mod_cast hnN
  have hlarge : max 2 (max (2 / x) (2 / (1 - x))) < (n : ℝ) := hN.trans_le hnNR
  have hn2 : (2 : ℝ) < n := (le_max_left _ _).trans_lt hlarge
  have hlarge2 : max (2 / x) (2 / (1 - x)) < (n : ℝ) := (le_max_right _ _).trans_lt hlarge
  have hnx_div : 2 / x < (n : ℝ) := (le_max_left _ _).trans_lt hlarge2
  have hn1x_div : 2 / (1 - x) < (n : ℝ) := (le_max_right _ _).trans_lt hlarge2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_nat : 1 ≤ n := by
    have : (1 : ℝ) < n := by linarith
    exact_mod_cast this.le
  have hnx_gt2 : 2 < (n : ℝ) * x := (div_lt_iff₀ hx0).1 hnx_div
  have hn1x_gt2 : 2 < (n : ℝ) * (1 - x) := (div_lt_iff₀ h1x).1 hn1x_div
  let m : ℕ := ⌊(n : ℝ) * x⌋₊
  have hm_hi : (m : ℝ) ≤ (n : ℝ) * x := Nat.floor_le (by positivity)
  have hm_gt : (n : ℝ) * x - 1 < m := Nat.sub_one_lt_floor _
  have hm1 : 1 ≤ m := (Nat.one_le_floor_iff _).2 (by linarith)
  have hm_lo : (x / 2) * n ≤ m := by linarith
  have hmn : m < n := by
    have : (m : ℝ) < n := by linarith
    exact_mod_cast this
  have hu_lo : c₁ * n ≤ temmeU₁ n m := (le_div_iff₀ hn_pos).1 h53.1
  have hu_hi : temmeU₁ n m ≤ c₂ * n := by
    have h1n : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith
    have hdiv : temmeU₁ n m / n ≤ c₂ := h53.2.trans (by dsimp [c₂]; linarith)
    exact (div_le_iff₀ hn_pos).1 hdiv
  have hu₁_pos : 0 < temmeU₁ n m := lt_of_lt_of_le (mul_pos hc₁ hn_pos) hu_lo
  have hsaddle := temmeU₁_saddle n m hm1 hu₁_pos
  obtain ⟨hφ_lo, hφ_hi⟩ :=
    temmePhi''_bounds n m hn1_nat hmn.le hc₁ hc₂ hu_lo hu_hi hsaddle
  obtain ⟨hG_pos, hG_abs⟩ :=
    abs_log_temmeG_le n m hm1 hmn hc₁ hc₂ hu_lo hu_hi hφ_lo hφ_hi
  have hPhi_abs :=
    abs_temmePhi_sub_le n m hn1_nat hmn.le hc₁ hc₂ hu_lo hu_hi
  have ht1_abs :=
    abs_t1_terms_le n m hn1_nat hx0 hx1 hm_lo (by linarith)
  have hchoose_abs := abs_log_choose_le n m hmn.le
  have hchoose_pos : (0 : ℝ) < (n.choose m : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos hmn.le)
  have hlog_approx :
      Real.log (temmeApprox n m) =
        temmeB n m + Real.log (temmeG n m) + Real.log (n.choose m : ℝ) := by
    unfold temmeApprox
    rw [Real.log_mul (mul_pos (Real.exp_pos _) hG_pos).ne' hchoose_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hG_pos.ne', Real.log_exp]
  have hdiff_eq :
      Real.log (temmeApprox n m) - ((n : ℝ) - m) * Real.log n =
        (temmePhi n m (temmeU₁ n m) - ((n : ℝ) - m) * Real.log n) +
          (-(n : ℝ) * Real.log (1 + temmeT₁ n m) + (m : ℝ) * Real.log (temmeT₁ n m)) +
          Real.log (temmeG n m) +
          Real.log (n.choose m : ℝ) := by
    rw [hlog_approx]
    unfold temmeB
    ring
  have htot_abs : |Real.log (temmeApprox n m) - ((n : ℝ) - m) * Real.log n| ≤ K * n := by
    rw [hdiff_eq]
    calc
      |(temmePhi n m (temmeU₁ n m) - ((n : ℝ) - m) * Real.log n) +
          (-(n : ℝ) * Real.log (1 + temmeT₁ n m) + (m : ℝ) * Real.log (temmeT₁ n m)) +
          Real.log (temmeG n m) + Real.log (n.choose m : ℝ)|
          ≤ |(temmePhi n m (temmeU₁ n m) - ((n : ℝ) - m) * Real.log n) +
              (-(n : ℝ) * Real.log (1 + temmeT₁ n m) + (m : ℝ) * Real.log (temmeT₁ n m)) +
              Real.log (temmeG n m)| + |Real.log (n.choose m : ℝ)| := abs_add_le _ _
      _ ≤ |(temmePhi n m (temmeU₁ n m) - ((n : ℝ) - m) * Real.log n) +
            (-(n : ℝ) * Real.log (1 + temmeT₁ n m) + (m : ℝ) * Real.log (temmeT₁ n m))| +
            |Real.log (temmeG n m)| + |Real.log (n.choose m : ℝ)| := by
          linarith [abs_add_le
            ((temmePhi n m (temmeU₁ n m) - ((n : ℝ) - m) * Real.log n) +
              (-(n : ℝ) * Real.log (1 + temmeT₁ n m) + (m : ℝ) * Real.log (temmeT₁ n m)))
            (Real.log (temmeG n m))]
      _ ≤ |temmePhi n m (temmeU₁ n m) - ((n : ℝ) - m) * Real.log n| +
            |-(n : ℝ) * Real.log (1 + temmeT₁ n m) + (m : ℝ) * Real.log (temmeT₁ n m)| +
            |Real.log (temmeG n m)| + |Real.log (n.choose m : ℝ)| := by
          linarith [abs_add_le
            (temmePhi n m (temmeU₁ n m) - ((n : ℝ) - m) * Real.log n)
            (-(n : ℝ) * Real.log (1 + temmeT₁ n m) + (m : ℝ) * Real.log (temmeT₁ n m))]
      _ ≤ K₁ * n + K₂ * n + K₃ * n + K₄ * n := by
          dsimp [K₁, K₂, K₃, K₄]
          linarith
      _ = K * n := by dsimp [K]; ring
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hnlogn_pos : 0 < (n : ℝ) * Real.log n := mul_pos hn_pos hlogn_pos
  have hsplit :
      Real.log (temmeApprox n m) / ((n : ℝ) * Real.log n) - (1 - x) =
        (Real.log (temmeApprox n m) - ((n : ℝ) - m) * Real.log n) / ((n : ℝ) * Real.log n) +
          (x - (m : ℝ) / n) := by
    field_simp [hn_pos.ne', hlogn_pos.ne']
    ring
  have hfloor_err : |x - (m : ℝ) / n| ≤ ((n : ℝ))⁻¹ := by
    rw [inv_eq_one_div, abs_le]
    constructor
    · have : (m : ℝ) / n ≤ x := (div_le_iff₀ hn_pos).2 (by linarith)
      linarith [div_nonneg zero_le_one hn_pos.le]
    · have : x - 1 / (n : ℝ) ≤ (m : ℝ) / n := by
        rw [le_div_iff₀ hn_pos]
        have : (x - 1 / (n : ℝ)) * n = (n : ℝ) * x - 1 := by
          field_simp [hn_pos.ne']
        linarith
      linarith
  have hmain_err :
      |(Real.log (temmeApprox n m) - ((n : ℝ) - m) * Real.log n) / ((n : ℝ) * Real.log n)| ≤
        K * (Real.log (n : ℝ))⁻¹ := by
    rw [abs_div, abs_of_pos hnlogn_pos]
    calc
      |Real.log (temmeApprox n m) - ((n : ℝ) - m) * Real.log n| / ((n : ℝ) * Real.log n)
          ≤ (K * n) / ((n : ℝ) * Real.log n) :=
            div_le_div_of_nonneg_right htot_abs hnlogn_pos.le
      _ = K * (Real.log (n : ℝ))⁻¹ := by
            rw [inv_eq_one_div]
            field_simp [hn_pos.ne', hlogn_pos.ne']
  change ‖Real.log (temmeApprox n m) / ((n : ℝ) * Real.log n) - (1 - x)‖ ≤
    K * (Real.log (n : ℝ))⁻¹ + ((n : ℝ))⁻¹
  rw [Real.norm_eq_abs, hsplit]
  exact (abs_add_le _ _).trans (add_le_add hmain_err hfloor_err)

end PermutationRecords.Proofs.Proposition5_2

