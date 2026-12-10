module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Lemma3_2
public import PermutationRecords.Proofs.Lemma4_8

/-!
# Proof of Lemma 3.3

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Lemma3_3

open PermutationRecords

/-- The telescoping product of the non-record weights from `2` through `n`. -/
theorem prod_nonrecord_Icc (n : ℕ) (hn : 1 ≤ n) :
    (∏ v ∈ Icc 2 n, (1 - (1 : ℝ) / v)) = 1 / n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Every factor in a non-record product over a subset of `{2, …, n}` lies in `[0, 1]`. -/
theorem nonrecord_mem_unit {n v : ℕ} (hv : v ∈ Icc 2 n) :
    0 ≤ 1 - (1 : ℝ) / v ∧ 1 - (1 : ℝ) / v ≤ 1 := by
  have hv2 : 2 ≤ v := (Finset.mem_Icc.mp hv).1
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  constructor
  · have : (1 : ℝ) / v ≤ 1 := by
      rw [div_le_one hvpos]
      exact_mod_cast (show 1 ≤ v by omega)
    linarith
  · have : 0 ≤ (1 : ℝ) / v := by positivity
    linarith

/-- A complementary product is at most one when `1` belongs to the selected set. -/
theorem prod_compl_le_one {n : ℕ} {S : Finset ℕ} (_hSsub : S ⊆ Icc 1 n) (h1 : 1 ∈ S) :
    (∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v)) ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro v hv
    have hv' : v ∈ Icc 2 n := by
      have h := Finset.mem_sdiff.mp hv
      have hI := Finset.mem_Icc.mp h.1
      have hv1 : v ≠ 1 := by
        intro hvv
        subst v
        exact h.2 h1
      exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
    exact (nonrecord_mem_unit hv').1
  · intro v hv
    have hv' : v ∈ Icc 2 n := by
      have h := Finset.mem_sdiff.mp hv
      have hI := Finset.mem_Icc.mp h.1
      have hv1 : v ≠ 1 := by
        intro hvv
        subst v
        exact h.2 h1
      exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
    exact (nonrecord_mem_unit hv').2

/-- A complementary product is nonnegative. -/
theorem prod_compl_nonneg {n : ℕ} {S : Finset ℕ} (_hSsub : S ⊆ Icc 1 n) (h1 : 1 ∈ S) :
    0 ≤ ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v) := by
  apply Finset.prod_nonneg
  intro v hv
  have hv' : v ∈ Icc 2 n := by
    have h := Finset.mem_sdiff.mp hv
    have hI := Finset.mem_Icc.mp h.1
    have hv1 : v ≠ 1 := by
      intro hvv
      subst v
      exact h.2 h1
    exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
  exact (nonrecord_mem_unit hv').1

/-- A complementary product is at least `1 / n`. -/
theorem one_div_le_prod_compl {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hSsub : S ⊆ Icc 1 n) (h1 : 1 ∈ S) :
    1 / (n : ℝ) ≤ ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v) := by
  let A := Icc 1 n \ S
  let B := Icc 2 n \ A
  have hA : A ⊆ Icc 2 n := by
    intro v hv
    have h := Finset.mem_sdiff.mp hv
    have hI := Finset.mem_Icc.mp h.1
    have hv1 : v ≠ 1 := by
      intro hvv
      subst v
      exact h.2 h1
    exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
  have hsplit : (∏ v ∈ Icc 2 n, (1 - (1 : ℝ) / v)) =
      (∏ v ∈ A, (1 - (1 : ℝ) / v)) * ∏ v ∈ B, (1 - (1 : ℝ) / v) := by
    rw [← Finset.prod_sdiff hA, mul_comm]
  have hB : (∏ v ∈ B, (1 - (1 : ℝ) / v)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro v hv
      exact (nonrecord_mem_unit (Finset.mem_sdiff.mp hv).1).1
    · intro v hv
      exact (nonrecord_mem_unit (Finset.mem_sdiff.mp hv).1).2
  have hA0 : 0 ≤ ∏ v ∈ A, (1 - (1 : ℝ) / v) := prod_compl_nonneg hSsub h1
  rw [← prod_nonrecord_Icc n hn, hsplit]
  nlinarith

/-- The product of `k` positive integers is at least `k!`. -/
theorem factorial_le_prod_of_card {S : Finset ℕ} {k : ℕ} (hcard : S.card = k)
    (hpos : ∀ v ∈ S, 1 ≤ v) : k.factorial ≤ ∏ v ∈ S, v := by
  let e := S.orderEmbOfFin hcard
  have aux : ∀ (j : ℕ) (e : Fin j ↪o ℕ), (∀ i, 1 ≤ e i) → ∀ i : Fin j, i.val + 1 ≤ e i := by
    intro j
    induction j with
    | zero => intro e he i; exact Fin.elim0 i
    | succ j ih =>
      intro e he i
      induction i using Fin.induction with
      | zero => simpa using he 0
      | succ i hi =>
        have h := e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
        simp only [Fin.val_succ, Fin.val_castSucc] at h hi ⊢
        omega
  have he : ∀ i : Fin k, i.val + 1 ≤ e i :=
    aux k e (fun i => hpos (e i) (S.orderEmbOfFin_mem hcard i))
  have h := Finset.prod_le_prod_of_injOn (f := fun i : Fin k => i.val + 1)
    (g := fun v : ℕ => v) (s := (univ : Finset (Fin k))) (t := S) e
    (fun _ _ _ _ h => e.injective h) (by simp [e]) (fun i _ => he i)
    (fun v hv _ => hpos v hv)
  rw [Nat.factorial_eq_prod_range_add_one, Finset.prod_range]
  simpa using h

/-- Lemma 3.3. -/
theorem main (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (1 / (n : ℝ)) 1) :
    ((n - ⌊(n : ℝ) * x⌋₊).factorial : ℝ) / (n * n.factorial) ≤
        (uniformPerm n).real {σ | rec σ = ⌊(n : ℝ) * x⌋₊} ∧
      (uniformPerm n).real {σ | rec σ = ⌊(n : ℝ) * x⌋₊} ≤
        2 ^ n / (⌊(n : ℝ) * x⌋₊.factorial : ℝ) := by
  classical
  let k := ⌊(n : ℝ) * x⌋₊
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
  have hnk : (n : ℝ) * x ≤ n := by nlinarith [hx.2]
  have hk1 : 1 ≤ k := by
    apply (Nat.one_le_floor_iff _).mpr
    nlinarith [(div_le_iff₀ hn0).mp hx.1]
  have hkn : k ≤ n := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (Nat.floor_le (by positivity)).trans hnk
  have hprob := Lemma3_2.main n k hn
  rw [hprob.1, hprob.2]
  let F := (Icc 1 n).powerset.filter fun S => 1 ∈ S ∧ S.card = k
  let w : Finset ℕ → ℝ := fun S =>
    (∏ v ∈ S, (1 : ℝ) / v) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v)
  change ((n - k).factorial : ℝ) / (n * n.factorial) ≤ ∑ S ∈ F, w S ∧
    ∑ S ∈ F, w S ≤ 2 ^ n / (k.factorial : ℝ)
  have hmem : ∀ S ∈ F, S ⊆ Icc 1 n ∧ 1 ∈ S ∧ S.card = k := by
    intro S hS
    simpa only [F, Finset.mem_filter, Finset.mem_powerset] using hS
  have hw0 : ∀ S ∈ F, 0 ≤ w S := by
    intro S hS
    obtain ⟨hsub, h1, _⟩ := hmem S hS
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (prod_compl_nonneg hsub h1)
  have hprod : ∀ S ∈ F, (k.factorial : ℝ) ≤ ∏ v ∈ S, (v : ℝ) := by
    intro S hS
    obtain ⟨hsub, _, hcard⟩ := hmem S hS
    rw [← Nat.cast_prod]
    exact_mod_cast factorial_le_prod_of_card hcard
      (fun v hv => (Finset.mem_Icc.mp (hsub hv)).1)
  have hterm : ∀ S ∈ F, w S ≤ 1 / (k.factorial : ℝ) := by
    intro S hS
    obtain ⟨hsub, h1, _⟩ := hmem S hS
    have hp := hprod S hS
    have hp0 : (0 : ℝ) < ∏ v ∈ S, (v : ℝ) :=
      lt_of_lt_of_le (by positivity) hp
    have hinv : (∏ v ∈ S, (1 : ℝ) / v) = 1 / ∏ v ∈ S, (v : ℝ) := by
      simp only [one_div, Finset.prod_inv_distrib]
    simp only [w]
    rw [hinv]
    have hc := prod_compl_le_one hsub h1
    have hinv0 : 0 ≤ 1 / ∏ v ∈ S, (v : ℝ) := by positivity
    calc
      (1 / ∏ v ∈ S, (v : ℝ)) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v)
          ≤ (1 / ∏ v ∈ S, (v : ℝ)) * 1 := mul_le_mul_of_nonneg_left hc hinv0
      _ = 1 / ∏ v ∈ S, (v : ℝ) := mul_one _
      _ ≤ 1 / (k.factorial : ℝ) := by
        exact one_div_le_one_div_of_le (by positivity) hp
  have hcardF : F.card ≤ 2 ^ n := by
    calc
      F.card ≤ (Icc 1 n).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ (Icc 1 n).card := Finset.card_powerset _
      _ = 2 ^ n := by simp
  constructor
  · let T := insert 1 (Icc (n - k + 2) n)
    have hstart : 1 ≤ n - k + 2 := by omega
    have hdisj : 1 ∉ Icc (n - k + 2) n := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    have hTsub : T ⊆ Icc 1 n := by
      intro v hv
      simp only [T, Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩
      · have h := Finset.mem_Icc.mp hv
        exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    have hTcard : T.card = k := by
      simp only [T]
      rw [Finset.card_insert_of_notMem hdisj, Nat.card_Icc]
      omega
    have hTF : T ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hTsub, by simp [T], hTcard⟩
    have hfac : (n - k + 1).factorial * ∏ v ∈ Icc (n - k + 2) n, v = n.factorial := by
      simpa using Lemma4_8.factorial_mul_prod_Icc (s := n - k + 1) (n := n) (by omega)
    have hnat : (∏ v ∈ T, v) * (n - k).factorial ≤ n.factorial := by
      simp only [T]
      rw [Finset.prod_insert hdisj, one_mul]
      calc
        (∏ v ∈ Icc (n - k + 2) n, v) * (n - k).factorial
            ≤ (∏ v ∈ Icc (n - k + 2) n, v) * (n - k + 1).factorial :=
          Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
        _ = n.factorial := by rw [mul_comm, hfac]
    have hnatR : ((∏ v ∈ T, v : ℕ) : ℝ) * (n - k).factorial ≤ n.factorial := by
      exact_mod_cast hnat
    have hp0 : (0 : ℝ) < ∏ v ∈ T, (v : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Finset.prod_pos (fun v hv => by
        have := Finset.mem_Icc.mp (hTsub hv)
        omega)
    have hinv : (∏ v ∈ T, (1 : ℝ) / v) = 1 / ∏ v ∈ T, (v : ℝ) := by
      simp only [one_div, Finset.prod_inv_distrib]
    have hl : 1 / ((n : ℝ) * ∏ v ∈ T, (v : ℝ)) ≤ w T := by
      simp only [w]
      rw [hinv]
      have hc := one_div_le_prod_compl hn hTsub (by simp [T])
      have hnon : 0 ≤ 1 / ∏ v ∈ T, (v : ℝ) := by positivity
      calc
        1 / ((n : ℝ) * ∏ v ∈ T, (v : ℝ)) = (1 / ∏ v ∈ T, (v : ℝ)) * (1 / n) := by ring
        _ ≤ (1 / ∏ v ∈ T, (v : ℝ)) * ∏ v ∈ Icc 1 n \ T, (1 - (1 : ℝ) / v) :=
          mul_le_mul_of_nonneg_left hc hnon
    have hsingle : w T ≤ ∑ S ∈ F, w S := Finset.single_le_sum hw0 hTF
    have hfinal : ((n - k).factorial : ℝ) / (n * n.factorial) ≤
        1 / ((n : ℝ) * ∏ v ∈ T, (v : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast at hnatR ⊢
      nlinarith
    exact hfinal.trans (hl.trans hsingle)
  · calc
      ∑ S ∈ F, w S ≤ F.card * (1 / (k.factorial : ℝ)) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul F w (1 / (k.factorial : ℝ)) hterm
      _ ≤ (2 ^ n : ℕ) * (1 / (k.factorial : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (by positivity)
      _ = 2 ^ n / (k.factorial : ℝ) := by push_cast; ring

end PermutationRecords.Proofs.Lemma3_3
