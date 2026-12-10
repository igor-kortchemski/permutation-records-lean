module

public import PermutationRecords.Defs

/-!
# Proof of Lemma 5.3

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Lemma5_3

/-- The saddle-point equation multiplied by its positive argument. -/
private noncomputable def temmeH (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 n, u / (u + j)

private lemma continuousOn_temmeH (n : ℕ) :
    ContinuousOn (temmeH n) (Set.Ioi 0) := by
  apply continuousOn_finsetSum
  intro j hj
  apply ContinuousOn.div continuousOn_id (continuousOn_id.add continuousOn_const)
  intro u hu
  have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu' : 0 < u := hu
  exact ne_of_gt (add_pos_of_pos_of_nonneg hu' hj')

private lemma strictMonoOn_temmeH (n : ℕ) (hn : 1 ≤ n) :
    StrictMonoOn (temmeH n) (Set.Ioi 0) := by
  intro u hu v hv huv
  apply sum_lt_sum_of_nonempty
  · exact ⟨1, mem_Icc.2 ⟨le_rfl, hn⟩⟩
  · intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
    have hu' : 0 < u := hu
    have hv' : 0 < v := hv
    apply (div_lt_div_iff₀ (by linarith : (0 : ℝ) < u + j)
      (by linarith : (0 : ℝ) < v + j)).2
    have huv' : u < v := huv
    nlinarith

private lemma temmeH_eq_mul_sum (n : ℕ) (u : ℝ) :
    temmeH n u = u * ∑ j ∈ Icc 1 n, 1 / (u + j) := by
  simp only [temmeH, mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

private lemma saddle_iff (n m : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ j ∈ Icc 1 n, 1 / (u + j)) = m / u ↔ temmeH n u = m := by
  rw [eq_div_iff hu.ne']
  rw [temmeH_eq_mul_sum]
  constructor <;> intro h <;> nlinarith

/-- For `1 ≤ m < n`, `temmeU₁ n m` is the unique positive root of the saddle-point equation. -/
private lemma temmeU₁_spec (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    ∃ u : ℝ, 0 < u ∧ temmeU₁ n m = u ∧ temmeH n u = m := by
  have hn : 1 ≤ n := hm.trans hmn.le
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hnm : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmn)
  let a : ℝ := m / (2 * n)
  let b : ℝ := 2 * m * n / ((n : ℝ) - m)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hHa : temmeH n a < m := by
    calc
      temmeH n a ≤ (Icc 1 n).card • a := by
        apply sum_le_card_nsmul
        intro j hj
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
        exact (div_le_iff₀ (by linarith : (0 : ℝ) < a + j)).2 (by nlinarith)
      _ = n * a := by simp
      _ < m := by dsimp [a]; field_simp; nlinarith
  have hHb : m < temmeH n b := by
    have hterm : ∀ j ∈ Icc 1 n, b / (b + n) ≤ b / (b + j) := by
      intro j hj
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hj).2
      exact div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)
    have hsum : n * (b / (b + n)) ≤ temmeH n b := by
      calc
        n * (b / (b + n)) = (Icc 1 n).card • (b / (b + n)) := by simp
        _ ≤ temmeH n b := by apply card_nsmul_le_sum; exact hterm
    have hval : m < n * (b / (b + n)) := by
      dsimp [b]
      field_simp [hnm.ne']
      nlinarith
    exact hval.trans_le hsum
  have hab : a ≤ b := by
    by_contra h
    have hba : b ≤ a := le_of_not_ge h
    have := (strictMonoOn_temmeH n hn).monotoneOn hb ha hba
    linarith
  have hm_between : (m : ℝ) ∈ Set.Ioo (temmeH n a) (temmeH n b) := ⟨hHa, hHb⟩
  obtain ⟨u, huab, hu⟩ := intermediate_value_Ioo hab
    ((continuousOn_temmeH n).mono (by intro z hz; exact lt_of_lt_of_le ha hz.1)) hm_between
  have hupos : 0 < u := ha.trans huab.1
  refine ⟨u, hupos, ?_, hu⟩
  have hset : {v : ℝ | 0 < v ∧ ∑ j ∈ Icc 1 n, 1 / (v + j) = m / v} = {u} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hv, hsaddle⟩
      have hHv : temmeH n v = m := (saddle_iff n m hv).1 hsaddle
      apply (strictMonoOn_temmeH n hn).injOn hv hupos
      rw [hHv, hu]
    · rintro rfl
      exact ⟨hupos, (saddle_iff n m hupos).2 hu⟩
  rw [temmeU₁, hset, csSup_singleton]

private lemma le_temmeU₁_of_temmeH_le (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    {a : ℝ} (ha : 0 < a) (h : temmeH n a ≤ m) : a ≤ temmeU₁ n m := by
  have hn : 1 ≤ n := hm.trans hmn.le
  obtain ⟨u, hu, hU, hHu⟩ := temmeU₁_spec n m hm hmn
  rw [hU]
  by_contra hlt
  have hua : u < a := lt_of_not_ge hlt
  have := (strictMonoOn_temmeH n hn) hu ha hua
  linarith

private lemma temmeU₁_le_of_temmeH_le (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    {b : ℝ} (hb : 0 < b) (h : m ≤ temmeH n b) : temmeU₁ n m ≤ b := by
  have hn : 1 ≤ n := hm.trans hmn.le
  obtain ⟨u, hu, hU, hHu⟩ := temmeU₁_spec n m hm hmn
  rw [hU]
  by_contra hlt
  have hbu : b < u := lt_of_not_ge hlt
  have := (strictMonoOn_temmeH n hn) hb hu hbu
  linarith

private lemma scaled_split_le {x A ε : ℝ} (hx : 0 < x) (hA : 0 < A)
    (hε : 0 ≤ ε) (hkey : x / 2 + (1 - x / 2) * A / (A + x / 2) = 3 * x / 4)
    (hsmall : ε ≤ x * (A + x / 2) / (8 * (A + x))) :
    x / 2 + (1 - x / 2 + ε) * A / (A + x / 2 - ε) ≤ x - ε := by
  have hAx : 0 < A + x := by linarith
  have hd : 0 < A + x / 2 := by linarith
  have hεd : ε ≤ (A + x / 2) / 8 := by
    apply hsmall.trans
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)).2
    nlinarith [mul_nonneg hA.le hd.le]
  have he : 0 < A + x / 2 - ε := by linarith
  have hsmall' : ε * (8 * (A + x)) ≤ x * (A + x / 2) := by
    exact (le_div_iff₀ (by positivity)).1 hsmall
  have hkey' : (x / 2) * (A + x / 2) + (1 - x / 2) * A =
      (3 * x / 4) * (A + x / 2) := by
    calc
      (x / 2) * (A + x / 2) + (1 - x / 2) * A =
          (x / 2 + (1 - x / 2) * A / (A + x / 2)) * (A + x / 2) := by
            field_simp
    _ = (3 * x / 4) * (A + x / 2) := by rw [hkey]
  have hterm : (1 - x / 2 + ε) * A / (A + x / 2 - ε) ≤
      x - ε - x / 2 := by
    apply (div_le_iff₀ he).2
    nlinarith [sq_nonneg ε]
  linarith

private lemma temmeH_le_split (n p : ℕ) (hp : p ≤ n) {u : ℝ} (hu : 0 < u) :
    temmeH n u ≤ p + (n - p : ℕ) * (u / (u + p)) := by
  have hdisj : Disjoint (Icc 1 p) (Ioc p n) := by
    apply Finset.disjoint_left.2
    intro j hj1 hj2
    simp only [mem_Icc, mem_Ioc] at hj1 hj2
    omega
  have hunion : Icc 1 p ∪ Ioc p n = Icc 1 n := by
    ext j
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hsplit : temmeH n u =
      (∑ j ∈ Icc 1 p, u / (u + j)) + ∑ j ∈ Ioc p n, u / (u + j) := by
    rw [← sum_union hdisj, hunion]
    rfl
  rw [hsplit]
  apply add_le_add
  · calc
      (∑ j ∈ Icc 1 p, u / (u + j)) ≤ (Icc 1 p).card • (1 : ℝ) := by
        apply sum_le_card_nsmul
        intro j hj
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        exact (div_le_one (by positivity)).2 (by linarith)
      _ = p := by simp
  · calc
      (∑ j ∈ Ioc p n, u / (u + j)) ≤ (Ioc p n).card • (u / (u + p)) := by
        apply sum_le_card_nsmul
        intro j hj
        have hpj : p ≤ j := (mem_Ioc.1 hj).1.le
        have hpj' : (p : ℝ) ≤ j := by exact_mod_cast hpj
        exact div_le_div_of_nonneg_left hu.le (by positivity) (by linarith)
      _ = (n - p : ℕ) * (u / (u + p)) := by simp

private lemma card_mul_div_le_temmeH (n : ℕ) {u : ℝ} (hu : 0 < u) :
    n * (u / (u + n)) ≤ temmeH n u := by
  calc
    n * (u / (u + n)) = (Icc 1 n).card • (u / (u + n)) := by simp
    _ ≤ temmeH n u := by
      apply card_nsmul_le_sum
      intro j hj
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hj).2
      exact div_le_div_of_nonneg_left hu.le (by positivity) (by linarith)

private lemma temmeU₁_upper_bound (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hmx : (m : ℝ) ≤ n * x) (hn : 0 < n) :
    temmeU₁ n m / n ≤ x / (1 - x) + 1 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let b : ℝ := n * x / (1 - x)
  have hb : 0 < b := by dsimp [b]; positivity
  have hmx' : (m : ℝ) ≤ temmeH n b := by
    apply hmx.trans
    have h := card_mul_div_le_temmeH n hb
    have heq : n * (b / (b + n)) = n * x := by
      dsimp [b]
      field_simp
      ring
    rwa [heq] at h
  have hU := temmeU₁_le_of_temmeH_le n m hm hmn hb hmx'
  apply (div_le_iff₀ hnR).2
  calc
    temmeU₁ n m ≤ b := hU
    _ = n * (x / (1 - x)) := by dsimp [b]; ring
    _ ≤ n * (x / (1 - x) + 1 / n) := by
      have hinv : (n : ℝ) * (1 / n) = 1 := by field_simp
      nlinarith
    _ = (x / (1 - x) + 1 / n) * n := by ring

private lemma alpha_key {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let A := x ^ 2 / (6 * (4 / 3 - x))
    x / 2 + (1 - x / 2) * A / (A + x / 2) = 3 * x / 4 := by
  let A : ℝ := x ^ 2 / (6 * (4 / 3 - x))
  change x / 2 + (1 - x / 2) * A / (A + x / 2) = 3 * x / 4
  have hbase : (0 : ℝ) < 4 / 3 - x := by linarith
  have hden : (0 : ℝ) < 6 * (4 / 3 - x) := by positivity
  have hbase' : (4 : ℝ) - x * 3 ≠ 0 := by nlinarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hsum : 0 < A + x / 2 := by positivity
  have hrel : 8 * A - 6 * x * A = x ^ 2 := by
    dsimp [A]
    field_simp [hden.ne', hbase']
    ring
  field_simp [hsum.ne']
  nlinarith [hrel]

private lemma temmeU₁_lower_bound (n m p : ℕ) (hm : 1 ≤ m) (hmn : m < n)
    (hp : p ≤ n) (hn : 0 < n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hm_gt : (n : ℝ) * x - 1 < m)
    (hp_le : (p : ℝ) ≤ n * x / 2) (hp_gt : (n : ℝ) * x / 2 - 1 < p)
    (hsmall : 1 / (n : ℝ) ≤
      x * (x ^ 2 / (6 * (4 / 3 - x)) + x / 2) /
        (8 * (x ^ 2 / (6 * (4 / 3 - x)) + x))) :
    x ^ 2 / (6 * (4 / 3 - x)) ≤ temmeU₁ n m / n := by
  let A : ℝ := x ^ 2 / (6 * (4 / 3 - x))
  let ε : ℝ := 1 / n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < A := by
    dsimp [A]
    have : (0 : ℝ) < 4 / 3 - x := by linarith
    positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hsmall' : ε ≤ x * (A + x / 2) / (8 * (A + x)) := hsmall
  have hkey : x / 2 + (1 - x / 2) * A / (A + x / 2) = 3 * x / 4 :=
    alpha_key hx0 hx1
  have hp_le' : (p : ℝ) / n ≤ x / 2 := by
    apply (div_le_iff₀ hnR).2
    nlinarith
  have hp_gt' : x / 2 - ε < (p : ℝ) / n := by
    apply (lt_div_iff₀ hnR).2
    dsimp [ε]
    have hp_gt'' := hp_gt
    field_simp
    nlinarith
  have he : 0 < A + x / 2 - ε := by
    have hεd : ε ≤ (A + x / 2) / 8 := by
      apply hsmall'.trans
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)).2
      have hAx : (0 : ℝ) < A + x := by linarith
      have hd : (0 : ℝ) < A + x / 2 := by linarith
      nlinarith [mul_nonneg hA.le hd.le]
    have hd : (0 : ℝ) < A + x / 2 := by linarith
    linarith
  have hcoef : 0 ≤ 1 - (p : ℝ) / n := by
    have : (p : ℝ) / n ≤ 1 / 2 := hp_le'.trans (by linarith)
    linarith
  have hfrac : A / (A + (p : ℝ) / n) ≤ A / (A + x / 2 - ε) := by
    apply div_le_div_of_nonneg_left hA.le he
    linarith
  have hprod : (1 - (p : ℝ) / n) * (A / (A + (p : ℝ) / n)) ≤
      (1 - x / 2 + ε) * (A / (A + x / 2 - ε)) := by
    apply mul_le_mul (by linarith) hfrac (by positivity)
    linarith
  have hscalar : (p : ℝ) / n + (1 - (p : ℝ) / n) * (A / (A + (p : ℝ) / n)) ≤
      x - ε := by
    apply le_trans (add_le_add hp_le' hprod)
    simpa only [mul_div_assoc] using scaled_split_le hx0 hA hε hkey hsmall'
  have hAn : 0 < A * n := mul_pos hA hnR
  have hden : 0 < A * n + p := by positivity
  have hden' : 0 < A + (p : ℝ) / n := by positivity
  have hH : temmeH n (A * n) ≤ m := by
    refine (temmeH_le_split n p hp hAn).trans ?_
    refine le_trans ?_ hm_gt.le
    calc
      (p : ℝ) + (n - p : ℕ) * (A * n / (A * n + p)) =
          n * ((p : ℝ) / n + (1 - (p : ℝ) / n) * (A / (A + (p : ℝ) / n))) := by
        rw [Nat.cast_sub hp]
        field_simp [hnR.ne', hden.ne', hden'.ne']
      _ ≤ n * (x - ε) := mul_le_mul_of_nonneg_left hscalar hnR.le
      _ = n * x - 1 := by dsimp [ε]; field_simp
  have hroot := le_temmeU₁_of_temmeH_le n m hm hmn hAn hH
  change A ≤ temmeU₁ n m / n
  exact (le_div_iff₀ hnR).2 hroot

/-- Lemma 5.3. -/
theorem main (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop,
      x ^ 2 / (6 * (4 / 3 - x)) ≤ temmeU₁ n ⌊(n : ℝ) * x⌋₊ / n ∧
        temmeU₁ n ⌊(n : ℝ) * x⌋₊ / n ≤ x / (1 - x) + 1 / n := by
  rcases hx with ⟨hx0, hx1⟩
  let A : ℝ := x ^ 2 / (6 * (4 / 3 - x))
  let R : ℝ := x * (A + x / 2) / (8 * (A + x))
  have hA : 0 < A := by
    dsimp [A]
    have : (0 : ℝ) < 4 / 3 - x := by linarith
    positivity
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / x) (1 / R))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlarge : max (1 / x) (1 / R) < (n : ℝ) := hN.trans_le hnN
  have hnxinv : 1 / x < (n : ℝ) := (le_max_left _ _).trans_lt hlarge
  have hRinv : 1 / R < (n : ℝ) := (le_max_right _ _).trans_lt hlarge
  have hnR : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 1 / x).trans hnxinv
  have hn : 0 < n := by exact_mod_cast hnR
  let m : ℕ := ⌊(n : ℝ) * x⌋₊
  let p : ℕ := ⌊(n : ℝ) * x / 2⌋₊
  have hnx : (1 : ℝ) ≤ n * x := by
    have := (div_lt_iff₀ hx0).1 hnxinv
    linarith
  have hmx : (m : ℝ) ≤ n * x := Nat.floor_le (by positivity)
  have hm : 1 ≤ m := (Nat.one_le_floor_iff _).2 hnx
  have hmn : m < n := by
    apply (Nat.floor_lt (by positivity : (0 : ℝ) ≤ n * x)).2
    nlinarith
  have hpR : (p : ℝ) ≤ n := by
    apply (Nat.floor_le (by positivity : (0 : ℝ) ≤ n * x / 2)).trans
    nlinarith
  have hp : p ≤ n := by exact_mod_cast hpR
  have hsmall : 1 / (n : ℝ) ≤ R := (one_div_le hnR hR).2 hRinv.le
  change A ≤ temmeU₁ n m / n ∧ temmeU₁ n m / n ≤ x / (1 - x) + 1 / n
  constructor
  · apply temmeU₁_lower_bound n m p hm hmn hp hn hx0 hx1
    · exact Nat.sub_one_lt_floor _
    · exact Nat.floor_le (by positivity)
    · exact Nat.sub_one_lt_floor _
    · simpa [R, A] using hsmall
  · exact temmeU₁_upper_bound n m hm hmn hx0 hx1 hmx hn

end PermutationRecords.Proofs.Lemma5_3
