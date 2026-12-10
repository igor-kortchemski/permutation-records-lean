module

public import PermutationRecords.Defs

/-!
# Proof of Lemma 4.7

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.

Exchange argument. Let `S` realise the minimum `m(n, k)` (Definition 4.4), write
`k = 1 + ρ + (r + ⋯ + n)` with `r = n - i₀`, and let `a ∈ [r, n]` be the largest entry of the
required tail missing from `S`. The entries `D` of `S` strictly between `1` and `a` have sum
`ρ + (r + ⋯ + a) ≥ a`. With `d = min D` and `b = max D`:
* if `d + b ≤ a`, merging `d, b` into `d + b` lowers the product;
* otherwise, if `d ≥ 3`, replacing `d, b` by `d - 1, b + 1` lowers it;
* otherwise `d = 2`, `b = a - 1`, and if `D` has a third entry, with `c` the largest entry below
  `b`, replacing `2, c, b` by `c + 1, b + 1 = a` lowers it.
So `D = {2, a - 1}`, which forces `a = r` and `ρ = 1`. The new values never collide with the
remaining entries of `S`: those strictly between `1` and `a` lie in `D`, `a ∉ S`, and the choice
of `d`, `b`, `c` as extreme entries rules out the other collisions.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Lemma4_7

/-- A set realising the minimum `m(n, k)` (Definition 4.4) has product at most that of any set
satisfying `(C_{k,n})` (Definition 4.3). -/
theorem prod_le_of_minimiser {n k : ℕ} {S S' : Finset ℕ} (hmin : ∏ v ∈ S, v = m n k)
    (hS' : SatisfiesC n k S') : ∏ v ∈ S, v ≤ ∏ v ∈ S', v := by
  rw [hmin]
  exact Nat.sInf_le ⟨S', hS', rfl⟩

/-- Exchange step: replacing a part `B ∌ 1` of a set `S` realising `m(n, k)` by a set `B'` of the
same sum, inside `{1, …, n}` and meeting `S` only inside `B`, gives a set satisfying
`(C_{k,n})`; hence `∏ B ≤ ∏ B'`. -/
theorem prod_le_of_exchange {n k : ℕ} {S B B' : Finset ℕ} (hS : SatisfiesC n k S)
    (hmin : ∏ v ∈ S, v = m n k) (hB : B ⊆ S) (h1B : 1 ∉ B) (hB' : B' ⊆ Icc 1 n)
    (hdisj : ∀ x ∈ B', x ∈ S → x ∈ B) (hsum : ∑ v ∈ B', v = ∑ v ∈ B, v) :
    ∏ v ∈ B, v ≤ ∏ v ∈ B', v := by
  obtain ⟨hSsub, h1S, hSk⟩ := hS
  have hdisj' : Disjoint (S \ B) B' := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_sdiff] at hx
    exact hx.2 (hdisj x hx' hx.1)
  have hC : SatisfiesC n k ((S \ B) ∪ B') := by
    refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hSsub) hB',
      Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h1S, h1B⟩), ?_⟩
    rw [Finset.sum_union hdisj', hsum, Finset.sum_sdiff hB, hSk]
  have hle := prod_le_of_minimiser hmin hC
  rw [Finset.prod_union hdisj', ← Finset.prod_sdiff hB] at hle
  have hpos : 0 < ∏ v ∈ S \ B, v := by
    apply Finset.prod_pos
    intro v hv
    have := Finset.mem_Icc.1 (hSsub (Finset.sdiff_subset hv))
    omega
  exact le_of_mul_le_mul_left hle hpos

/-- `n + (n - 1) + ⋯ + (n - i) = (n - i) + ⋯ + n`, the sum of equation (16). -/
theorem sum_range_sub_eq (n i : ℕ) (hi : i ≤ n) :
    ∑ t ∈ range (i + 1), (n - t) = ∑ v ∈ Icc (n - i) n, v := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hins : Icc (n - (i + 1)) n = insert (n - (i + 1)) (Icc (n - i) n) := by
      ext v
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor <;> intro h <;> omega
    have hnot : n - (i + 1) ∉ Icc (n - i) n := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_range_succ, ih (by omega), hins, Finset.sum_insert hnot, add_comm]

/-- `i₀(n, k)` (equation (16)) satisfies its defining inequality when `k ≥ n + 1`, and
`i₀(n, k) ≤ n - 1`. -/
theorem i₀_spec {n k : ℕ} (hk : n + 1 ≤ k) :
    i₀ n k ≤ n - 1 ∧ ∑ t ∈ range (i₀ n k + 1), (n - t) ≤ k - 1 := by
  refine ⟨Nat.findGreatest_le _, ?_⟩
  exact Nat.findGreatest_spec (P := fun i => ∑ t ∈ range (i + 1), (n - t) ≤ k - 1) (m := 0)
    (Nat.zero_le _) (by simp only [zero_add, Finset.sum_range_one, Nat.sub_zero]; omega)

/-- The exchange argument behind Lemma 4.7. Let `S` realise `m(n, k)`, with
`k = 1 + ρ + (r + ⋯ + n)`, and let `a ∈ [r, n]` be missing from `S` while `a + 1, …, n` belong
to `S`. Then `a = r`, `ρ = 1`, `2 ∈ S`, `a - 1 ∈ S` and `a ≥ 4`. -/
theorem key {n k r ρ a : ℕ} {S : Finset ℕ} (hS : SatisfiesC n k S)
    (hmin : ∏ v ∈ S, v = m n k) (hk : ∑ v ∈ Icc r n, v + ρ + 1 = k) (hr : 1 ≤ r)
    (hra : r ≤ a) (han : a ≤ n) (haS : a ∉ S) (hab : ∀ v, a < v → v ≤ n → v ∈ S) :
    a = r ∧ ρ = 1 ∧ 2 ∈ S ∧ a - 1 ∈ S ∧ 4 ≤ a := by
  obtain ⟨hSsub, h1S, hSk⟩ := id hS
  have hSmem : ∀ v ∈ S, 1 ≤ v ∧ v ≤ n := fun v hv => Finset.mem_Icc.1 (hSsub hv)
  -- `D`: the entries of `S` strictly between `1` and `a`
  obtain ⟨D, hDdef⟩ : ∃ D : Finset ℕ, D = (S.erase 1).filter (fun v => v < a) := ⟨_, rfl⟩
  have hDmem : ∀ v, v ∈ D ↔ v ∈ S ∧ 1 < v ∧ v < a := by
    intro v
    simp only [hDdef, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, hv⟩, hva⟩
      exact ⟨hv, by have := hSmem v hv; omega, hva⟩
    · rintro ⟨hv, h1, hva⟩
      exact ⟨⟨by omega, hv⟩, hva⟩
  have hSD : ∀ v, v ∈ S → 1 < v → v < a → v ∈ D := fun v hv h1 hva =>
    (hDmem v).2 ⟨hv, h1, hva⟩
  -- the sum of `D`
  have hup : (S.erase 1).filter (fun v => ¬ v < a) = Ioc a n := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, hv⟩, hva⟩
      refine ⟨?_, (hSmem v hv).2⟩
      rcases Nat.lt_or_ge a v with h | h
      · exact h
      · exfalso
        have hveq : v = a := by omega
        exact haS (hveq ▸ hv)
    · rintro ⟨hav, hvn⟩
      exact ⟨⟨by omega, hab v hav hvn⟩, by omega⟩
  have hsplit : ∑ v ∈ S, v = 1 + ∑ v ∈ D, v + ∑ v ∈ Ioc a n, v := by
    rw [← Finset.add_sum_erase S _ h1S,
      ← Finset.sum_filter_add_sum_filter_not (S.erase 1) (fun v => v < a), hup, hDdef]
    ring
  have hsplit2 : ∑ v ∈ Icc r n, v = ∑ v ∈ Icc r a, v + ∑ v ∈ Ioc a n, v := by
    have h1 : (Icc r n).filter (fun v => v ≤ a) = Icc r a := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor <;> intro h <;> omega
    have h2 : (Icc r n).filter (fun v => ¬ v ≤ a) = Ioc a n := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor <;> intro h <;> omega
    rw [← Finset.sum_filter_add_sum_filter_not (Icc r n) (fun v => v ≤ a), h1, h2]
  have hDsum : ∑ v ∈ D, v = ρ + ∑ v ∈ Icc r a, v := by omega
  have haIcc : a ≤ ∑ v ∈ Icc r a, v :=
    Finset.single_le_sum (f := fun v => v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.2 ⟨hra, le_rfl⟩)
  have hDa : a ≤ ∑ v ∈ D, v := by omega
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro hD
    rw [hD, Finset.sum_empty] at hDa
    omega
  -- `d = min D`, `b = max D`
  obtain ⟨d, hdD, hdmin'⟩ := Finset.exists_min_image D (fun v => v) hDne
  have hdmin : ∀ x ∈ D, d ≤ x := hdmin'
  obtain ⟨b, hbD, hbmax'⟩ := Finset.exists_max_image D (fun v => v) hDne
  have hbmax : ∀ x ∈ D, x ≤ b := hbmax'
  obtain ⟨hdS, hd1, hda⟩ := (hDmem d).1 hdD
  obtain ⟨hbS, hb1, hba⟩ := (hDmem b).1 hbD
  have hdb : d < b := by
    by_contra hcon
    have hsub : D ⊆ {b} := by
      intro x hx
      have := hdmin x hx
      have := hbmax x hx
      rw [Finset.mem_singleton]
      omega
    have h : ∑ v ∈ D, v ≤ ∑ v ∈ ({b} : Finset ℕ), v := Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_singleton] at h
    omega
  have hdb_ne : d ≠ b := by omega
  have hBsub : ({d, b} : Finset ℕ) ⊆ S := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]; exact hdS
    · rw [hx]; exact hbS
  have h1B : (1 : ℕ) ∉ ({d, b} : Finset ℕ) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  -- Case 1: `d + b ≤ a`: merge `d` and `b`
  by_cases hcase1 : d + b ≤ a
  · exfalso
    have hle := prod_le_of_exchange (B := {d, b}) (B' := {d + b}) hS hmin hBsub h1B
      (by
        intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hx, Finset.mem_Icc]
        omega)
      (by
        intro x hx hxS
        rw [Finset.mem_singleton] at hx
        rw [hx] at hxS
        exfalso
        rcases Nat.lt_or_ge (d + b) a with h | h
        · have := hbmax _ (hSD _ hxS (by omega) h)
          omega
        · have hda' : d + b = a := by omega
          rw [hda'] at hxS
          exact haS hxS)
      (by rw [Finset.sum_singleton, Finset.sum_pair hdb_ne])
    rw [Finset.prod_pair hdb_ne, Finset.prod_singleton] at hle
    have h2b : 2 * b ≤ d * b := Nat.mul_le_mul_right b (by omega)
    omega
  -- Case 2: `d + b > a` and `d ≥ 3`: replace `d, b` by `d - 1, b + 1`
  by_cases hcase2 : 3 ≤ d
  · exfalso
    have hne' : d - 1 ≠ b + 1 := by omega
    have hle := prod_le_of_exchange (B := {d, b}) (B' := {d - 1, b + 1}) hS hmin hBsub h1B
      (by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_Icc]
        omega)
      (by
        intro x hx hxS
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        exfalso
        rcases hx with hx | hx
        · rw [hx] at hxS
          have := hdmin _ (hSD _ hxS (by omega) (by omega))
          omega
        · rw [hx] at hxS
          rcases Nat.lt_or_ge (b + 1) a with h | h
          · have := hbmax _ (hSD _ hxS (by omega) h)
            omega
          · have hba' : b + 1 = a := by omega
            rw [hba'] at hxS
            exact haS hxS)
      (by rw [Finset.sum_pair hne', Finset.sum_pair hdb_ne]; omega)
    rw [Finset.prod_pair hdb_ne, Finset.prod_pair hne'] at hle
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hle
    nlinarith
  -- Case 3: `d = 2` and `b = a - 1`
  have hd2 : d = 2 := by omega
  have hba1 : b = a - 1 := by omega
  have ha4 : 4 ≤ a := by omega
  have hDsub : D ⊆ {2, b} := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hcon
    push Not at hcon
    have hxE : x ∈ D.erase b := Finset.mem_erase.2 ⟨hcon.2, hx⟩
    obtain ⟨c, hcE, hcmax'⟩ := Finset.exists_max_image (D.erase b) (fun v => v) ⟨x, hxE⟩
    have hcmax : ∀ y ∈ D.erase b, y ≤ c := hcmax'
    obtain ⟨hcb, hcD⟩ := Finset.mem_erase.1 hcE
    obtain ⟨hcS, hc1, hca⟩ := (hDmem c).1 hcD
    have hxc : x ≤ c := hcmax x hxE
    have hx2 : 2 < x := by have := hdmin x hx; omega
    have hcltb : c < b := by have := hbmax c hcD; omega
    have h2notin : (2 : ℕ) ∉ ({c, b} : Finset ℕ) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hne' : c + 1 ≠ b + 1 := by omega
    have hle := prod_le_of_exchange (B := {2, c, b}) (B' := {c + 1, b + 1}) hS hmin
      (by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy | hy
        · rw [hy, ← hd2]; exact hdS
        · rw [hy]; exact hcS
        · rw [hy]; exact hbS)
      (by
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        omega)
      (by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_Icc]
        omega)
      (by
        intro y hy hyS
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        rcases hy with hy | hy
        · rw [hy] at hyS ⊢
          rcases Nat.lt_or_ge (c + 1) b with h | h
          · exfalso
            have := hcmax _ (Finset.mem_erase.2 ⟨by omega, hSD _ hyS (by omega) (by omega)⟩)
            omega
          · right; right; omega
        · exfalso
          rw [hy] at hyS
          have hba' : b + 1 = a := by omega
          rw [hba'] at hyS
          exact haS hyS)
      (by
        rw [Finset.sum_insert h2notin, Finset.sum_pair hcb, Finset.sum_pair hne']
        omega)
    rw [Finset.prod_insert h2notin, Finset.prod_pair hcb, Finset.prod_pair hne'] at hle
    have h3b : 3 * b ≤ c * b := Nat.mul_le_mul_right b (by omega)
    nlinarith
  have hsumD : ∑ v ∈ D, v ≤ 2 + b := by
    have h : ∑ v ∈ D, v ≤ ∑ v ∈ ({2, b} : Finset ℕ), v := Finset.sum_le_sum_of_subset hDsub
    rwa [Finset.sum_pair (show (2 : ℕ) ≠ b by omega)] at h
  have hsumD' : 2 + b ≤ ∑ v ∈ D, v := by
    have hsub : ({2, b} : Finset ℕ) ⊆ D := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy
      · rw [hy, ← hd2]; exact hdD
      · rw [hy]; exact hbD
    have h : ∑ v ∈ ({2, b} : Finset ℕ), v ≤ ∑ v ∈ D, v := Finset.sum_le_sum_of_subset hsub
    rwa [Finset.sum_pair (show (2 : ℕ) ≠ b by omega)] at h
  have har : a = r := by
    by_contra hne
    have hsub : ({a - 1, a} : Finset ℕ) ⊆ Icc r a := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_Icc]
      omega
    have h : ∑ v ∈ ({a - 1, a} : Finset ℕ), v ≤ ∑ v ∈ Icc r a, v :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (show a - 1 ≠ a by omega)] at h
    omega
  have hρ : ρ = 1 := by
    rw [← har, Finset.Icc_self, Finset.sum_singleton] at hDsum
    omega
  refine ⟨har, hρ, ?_, ?_, ha4⟩
  · rw [← hd2]; exact hdS
  · rw [← hba1]; exact hbS

/-- Structure of a minimiser: if `S` realises `m(n, k)` and `k = 1 + ρ + (r + ⋯ + n)` with
`1 ≤ r ≤ n`, then `r + 1, …, n ∈ S`, and either `r ∈ S`, or `ρ = 1`, `2 ∈ S`, `r - 1 ∈ S` and
`r ≥ 4`. -/
theorem structure_of_minimiser {n k r ρ : ℕ} {S : Finset ℕ} (hS : SatisfiesC n k S)
    (hmin : ∏ v ∈ S, v = m n k) (hk : ∑ v ∈ Icc r n, v + ρ + 1 = k) (hr : 1 ≤ r)
    (hrn : r ≤ n) :
    (∀ v, r < v → v ≤ n → v ∈ S) ∧ (r ∈ S ∨ (ρ = 1 ∧ 2 ∈ S ∧ r - 1 ∈ S ∧ 4 ≤ r)) := by
  by_cases hall : ∀ v ∈ Icc r n, v ∈ S
  · exact ⟨fun v hv hvn => hall v (Finset.mem_Icc.2 ⟨by omega, hvn⟩),
      Or.inl (hall r (Finset.mem_Icc.2 ⟨le_rfl, hrn⟩))⟩
  · push Not at hall
    obtain ⟨v₀, hv₀, hv₀S⟩ := hall
    have hne : ((Icc r n).filter (fun v => v ∉ S)).Nonempty :=
      ⟨v₀, Finset.mem_filter.2 ⟨hv₀, hv₀S⟩⟩
    obtain ⟨a, haM, hamax'⟩ := Finset.exists_max_image _ (fun v => v) hne
    have hamax : ∀ v ∈ (Icc r n).filter (fun v => v ∉ S), v ≤ a := hamax'
    rw [Finset.mem_filter, Finset.mem_Icc] at haM
    have hab : ∀ v, a < v → v ≤ n → v ∈ S := by
      intro v hav hvn
      by_contra hvS
      have := hamax v (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hvn⟩, hvS⟩)
      omega
    obtain ⟨har, hρ, h2, ha1, ha4⟩ := key hS hmin hk hr haM.1.1 haM.1.2 haM.2 hab
    rw [har] at hab ha1 ha4
    exact ⟨hab, Or.inr ⟨hρ, h2, ha1, ha4⟩⟩

/-- Lemma 4.7 (corrected): let `n + 1 ≤ k < n(n-1)/2` and let `S` realise `m(n, k)`. If the
remainder `k - 1 - (n + ⋯ + (n - i₀))` is not `1`, then `n - i ∈ S` for every `i ≤ i₀`; in
every case, `n - i ∈ S` for every `i < i₀`. -/
theorem main (n k : ℕ) (hn : 4 ≤ n) (hk : n + 1 ≤ k) (_hk' : k < n * (n - 1) / 2)
    (S : Finset ℕ) (hS : SatisfiesC n k S) (hmin : ∏ v ∈ S, v = m n k) :
    (k - 1 - ∑ t ∈ range (i₀ n k + 1), (n - t) ≠ 1 → ∀ i ≤ i₀ n k, n - i ∈ S) ∧
      ∀ i < i₀ n k, n - i ∈ S := by
  obtain ⟨hI, hP⟩ := i₀_spec hk
  rw [sum_range_sub_eq n (i₀ n k) (by omega)] at hP ⊢
  have hst := structure_of_minimiser (r := n - i₀ n k)
    (ρ := k - 1 - ∑ v ∈ Icc (n - i₀ n k) n, v) hS hmin (by omega) (by omega) (by omega)
  refine ⟨fun hρ i hi => ?_, fun i hi => hst.1 _ (by omega) (by omega)⟩
  rcases Nat.lt_or_ge (n - i₀ n k) (n - i) with h | h
  · exact hst.1 _ h (by omega)
  · have heq : n - i = n - i₀ n k := by omega
    rw [heq]
    rcases hst.2 with h' | h'
    · exact h'
    · exact absurd h'.1 hρ

end PermutationRecords.Proofs.Lemma4_7
