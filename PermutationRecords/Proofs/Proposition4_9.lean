module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Proposition4_5
public import PermutationRecords.Proofs.Lemma4_8

/-!
# Proof of Proposition 4.9

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Proposition4_9

open PermutationRecords

/-- The bounds of Proposition 4.9 follow from Proposition 4.5 and bounds of the same
Gamma-ratio form on the minimum `m(n,k)`. -/
theorem main_of_gamma_bounds (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkN : k ≤ n * (n + 1) / 2) (hk2 : k ≠ 2) (hkN1 : k ≠ n * (n + 1) / 2 - 1)
    (hb : Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) ≤ m n k ∧
      (m n k : ℝ) ≤
        Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) - i₀ n k) * Real.exp n) :
    Real.Gamma ((n : ℝ) - i₀ n k) / (n * Real.exp n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * Real.Gamma ((n : ℝ) - i₀ n k) := by
  let g := Real.Gamma ((n : ℝ) - i₀ n k)
  let G := Real.Gamma ((n : ℝ) + 1) / g
  have hi : i₀ n k < n := by
    have h := Nat.findGreatest_le (P := fun i => ∑ t ∈ range (i + 1), (n - t) ≤ k - 1) (n - 1)
    change i₀ n k ≤ n - 1 at h
    omega
  have hiR : (i₀ n k : ℝ) < n := by exact_mod_cast hi
  have hg : 0 < g := Real.Gamma_pos_of_pos (by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hGn : Real.Gamma ((n : ℝ) + 1) = n.factorial := Real.Gamma_nat_eq_factorial n
  have hG : 0 < G := div_pos (by change 0 < Real.Gamma ((n : ℝ) + 1); rw [hGn]; exact hfac) hg
  have hb' : G ≤ (m n k : ℝ) ∧ (m n k : ℝ) ≤ G * Real.exp n := hb
  have h45 := Proposition4_5.main n k hn hk hkN hk2 hkN1
  have hreal := (Lemma4_2.main n k hn).1
  rw [hreal] at h45
  have hlow : 1 / ((n : ℝ) * (G * Real.exp n)) ≤ 1 / ((n : ℝ) * m n k) := by
    apply one_div_le_one_div_of_le (mul_pos hnR (hG.trans_le hb'.1))
    exact mul_le_mul_of_nonneg_left hb'.2 (by positivity)
  have hupp : (2 : ℝ) ^ n / (m n k : ℝ) ≤ 2 ^ n / G :=
    div_le_div_of_nonneg_left (by positivity) hG hb'.1
  have hleft : (n.factorial : ℝ) * (1 / ((n : ℝ) * (G * Real.exp n))) =
      g / (n * Real.exp n) := by
    dsimp [G]
    rw [show Real.Gamma ((n : ℝ) + 1) = n.factorial from hGn]
    field_simp
  have hright : (n.factorial : ℝ) * (2 ^ n / G) = 2 ^ n * g := by
    dsimp [G]
    rw [show Real.Gamma ((n : ℝ) + 1) = n.factorial from hGn]
    field_simp
  constructor
  · calc
      g / ((n : ℝ) * Real.exp n) =
          n.factorial * (1 / ((n : ℝ) * (G * Real.exp n))) := hleft.symm
      _ ≤ n.factorial * (1 / ((n : ℝ) * m n k)) :=
        mul_le_mul_of_nonneg_left hlow hfac.le
      _ ≤ n.factorial * ((bigC n k : ℝ) / n.factorial) :=
        mul_le_mul_of_nonneg_left h45.1 hfac.le
      _ = bigC n k := by field_simp
  · calc
      (bigC n k : ℝ) = n.factorial * ((bigC n k : ℝ) / n.factorial) := by field_simp
      _ ≤ n.factorial * (2 ^ n / (m n k : ℝ)) :=
        mul_le_mul_of_nonneg_left h45.2 hfac.le
      _ ≤ n.factorial * (2 ^ n / G) := mul_le_mul_of_nonneg_left hupp hfac.le
      _ = 2 ^ n * g := hright

/-- Proposition 4.9. -/
theorem main (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k) (hk' : k < n * (n - 1) / 2) :
    Real.Gamma ((n : ℝ) - i₀ n k) / (n * Real.exp n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * Real.Gamma ((n : ℝ) - i₀ n k) := by
  have hnN : n * (n - 1) / 2 ≤ n * (n + 1) / 2 := by
    have hmul : n * (n - 1) ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    exact Nat.div_le_div_right hmul
  have hkN : k ≤ n * (n + 1) / 2 := (Nat.le_of_lt hk').trans hnN
  have hkN1 : k ≠ n * (n + 1) / 2 - 1 := by
    have hdiff : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
      have h := Proposition4_5.triangular_succ (n - 1)
      have hn1 : 1 ≤ n := by omega
      have hs1 : n - 1 + 1 = n := by omega
      have hs2 : n - 1 + 2 = n + 1 := by omega
      simpa only [hs1, hs2, Nat.mul_comm] using h.symm
    omega
  exact main_of_gamma_bounds n k (by omega) (by omega) hkN (by omega) hkN1
    (Lemma4_8.main n k hn hk hk')

end PermutationRecords.Proofs.Proposition4_9
