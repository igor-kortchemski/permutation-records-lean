module

public import PermutationRecords.Defs
public import PermutationRecords.Proofs.Proposition4_5

/-!
# Proof of Proposition 4.6

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Proposition4_6

open PermutationRecords

/-- A finite set of integers at least `2` has sum at most its product. -/
theorem sum_le_prod_of_two_le {S : Finset ℕ} (hS : ∀ v ∈ S, 2 ≤ v) :
    ∑ v ∈ S, v ≤ ∏ v ∈ S, v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self _ _)
    have hrest : ∑ v ∈ S, v ≤ ∏ v ∈ S, v :=
      ih (fun v hv => hS v (Finset.mem_insert_of_mem hv))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    by_cases hSe : S = ∅
    · subst S
      simp
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
      have hb2 : 2 ≤ b := hS b (Finset.mem_insert_of_mem hb)
      have hbp : b ≤ ∏ v ∈ S, v := Finset.single_le_prod (f := fun v : ℕ => v) (fun v hv => by have := hS v (Finset.mem_insert_of_mem hv); omega) hb
      have hp2 : 2 ≤ ∏ v ∈ S, v := hb2.trans hbp
      exact (Nat.add_le_add_left hrest a).trans (Nat.add_le_mul ha2 hp2)

/-- For `3 ≤ k ≤ n`, the minimum in Definition 4.4 is `k-1`. -/
theorem m_eq (n k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) : m n k = k - 1 := by
  classical
  have hk1 : 1 ∉ ({k - 1} : Finset ℕ) := by simp; omega
  have hc : SatisfiesC n k (insert 1 {k - 1}) := by
    refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.sum_insert hk1, Finset.sum_singleton]
      omega
  obtain ⟨S, hS, hmin⟩ := Lemma4_8.exists_minimiser ⟨insert 1 {k - 1}, hc⟩
  have hsum := Finset.add_sum_erase S (fun v : ℕ => v) hS.2.1
  have hprod := Finset.mul_prod_erase S (fun v : ℕ => v) hS.2.1
  have hrest : ∑ v ∈ S.erase 1, v ≤ ∏ v ∈ S.erase 1, v := by
    apply sum_le_prod_of_two_le
    intro v hv
    have h := Finset.mem_erase.mp hv
    have hI := Finset.mem_Icc.mp (hS.1 h.2)
    omega
  have hsumEq : 1 + ∑ v ∈ S.erase 1, v = k := hsum.trans hS.2.2
  have hlow : k - 1 ≤ m n k := by
    rw [← hmin, ← hprod]
    simp only [one_mul]
    omega
  have hup : m n k ≤ k - 1 := by
    have h := Nat.sInf_le (s := (fun S : Finset ℕ => ∏ v ∈ S, v) '' {S | SatisfiesC n k S})
      (show ∏ v ∈ insert 1 {k - 1}, v ∈
        (fun S : Finset ℕ => ∏ v ∈ S, v) '' {S | SatisfiesC n k S} from
          ⟨insert 1 {k - 1}, hc, rfl⟩)
    change m n k ≤ ∏ v ∈ insert 1 {k - 1}, v at h
    simpa [Finset.prod_insert hk1] using h
  exact Nat.le_antisymm hup hlow

/-- Proposition 4.6. -/
theorem main (n k : ℕ) (hn : 4 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) :
    (n.factorial : ℝ) / (((k : ℝ) - 1) * n) ≤ bigC n k ∧
      (bigC n k : ℝ) ≤ 2 ^ n * n.factorial / ((k : ℝ) - 1) := by
  have hn1 : 1 ≤ n := by omega
  have htri := Proposition4_5.two_mul_triangular n
  have hnN : n ≤ n * (n + 1) / 2 := by
    have hmul : 2 * n ≤ n * (n + 1) := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left n (show 2 ≤ n + 1 by omega)
    omega
  have hnN1 : n + 2 ≤ n * (n + 1) / 2 := by
    have hmul : 2 * (n + 2) ≤ n * (n + 1) := by nlinarith
    omega
  have h45 := Proposition4_5.main n k hn1 (by omega) (hkn.trans hnN) (by omega) (by omega)
  have hreal := (Lemma4_2.main n k hn1).1
  rw [hreal, m_eq n k hk hkn] at h45
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hkR : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hkR] at h45
  constructor
  · calc
      (n.factorial : ℝ) / (((k : ℝ) - 1) * n) =
          n.factorial * (1 / ((n : ℝ) * ((k : ℝ) - 1))) := by ring
      _ ≤ n.factorial * ((bigC n k : ℝ) / n.factorial) :=
        mul_le_mul_of_nonneg_left h45.1 hfac.le
      _ = bigC n k := by field_simp
  · calc
      (bigC n k : ℝ) = n.factorial * ((bigC n k : ℝ) / n.factorial) := by field_simp
      _ ≤ n.factorial * (2 ^ n / ((k : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left h45.2 hfac.le
      _ = 2 ^ n * n.factorial / ((k : ℝ) - 1) := by ring

end PermutationRecords.Proofs.Proposition4_6
