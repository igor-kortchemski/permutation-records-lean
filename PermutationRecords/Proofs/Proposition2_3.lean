module

public import PermutationRecords.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Order.Fin.Basic

/-!
# Proof of Proposition 2.3

Helper declarations for the proof of the matching statement of `PermutationRecords.Statements`.
-/

@[expose] public section

open Finset Filter Topology

namespace PermutationRecords.Proofs.Proposition2_3

open PermutationRecords

/-- Append a value to a permutation, increasing the old values above the appended value. -/
noncomputable def extendLast {n : ℕ} (τ : Equiv.Perm (Fin n)) (r : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.snoc (fun i => r.succAbove (τ i)) r)
    (Fin.snoc_injective_of_injective
      (Fin.succAbove_right_injective.comp τ.injective)
      (by simp)).bijective_of_finite

@[simp] theorem extendLast_castSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) (r : Fin (n + 1))
    (i : Fin n) : extendLast τ r i.castSucc = r.succAbove (τ i) := by
  simp [extendLast]

@[simp] theorem extendLast_last {n : ℕ} (τ : Equiv.Perm (Fin n)) (r : Fin (n + 1)) :
    extendLast τ r (Fin.last n) = r := by
  simp [extendLast]

/-- The append-and-compress decomposition of a permutation is bijective. -/
theorem extendLast_bijective (n : ℕ) :
    Function.Bijective (fun p : Equiv.Perm (Fin n) × Fin (n + 1) => extendLast p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨τ, r⟩ ⟨τ', r'⟩ h
    have hr : r = r' := by simpa using congr($h (Fin.last n))
    subst r'
    have hτ : τ = τ' := by
      apply Equiv.ext
      intro i
      apply Fin.succAbove_right_injective (p := r)
      simpa using congr($h i.castSucc)
    subst τ'
    rfl
  · simp [Fintype.card_perm, Nat.factorial_succ, Nat.mul_comm]

/-- The inversion code at an earlier position is unchanged by `extendLast`. -/
theorem inversionCode_extendLast_castSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) (r : Fin (n + 1))
    (i : Fin n) : inversionCode (extendLast τ r) i.castSucc = inversionCode τ i := by
  unfold inversionCode
  symm
  apply Finset.card_bij (fun j _ => j.castSucc)
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hj.1,
      by simpa using (Fin.succAbove_lt_succAbove_iff (p := r)).mpr hj.2⟩
  · intro j hj j' hj' h
    exact Fin.castSucc_injective n h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    have hblast : b ≠ Fin.last n := Fin.ne_of_lt (hb.1.trans i.castSucc_lt_last)
    refine ⟨b.castPred hblast, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨(Fin.castPred_lt_iff hblast).mpr hb.1, ?_⟩
      have hb2 : r.succAbove (τ i) < r.succAbove (τ (b.castPred hblast)) := by
        calc
          r.succAbove (τ i) = extendLast τ r i.castSucc := by simp
          _ < extendLast τ r b := hb.2
          _ = extendLast τ r (b.castPred hblast).castSucc :=
            congrArg (extendLast τ r) (Fin.castSucc_castPred b hblast).symm
          _ = r.succAbove (τ (b.castPred hblast)) :=
            extendLast_castSucc τ r (b.castPred hblast)
      exact Fin.succAbove_lt_succAbove_iff.mp hb2
    · exact Fin.castSucc_castPred b hblast

/-- The last inversion code is the number of values above the last entry. -/
theorem inversionCode_extendLast_last {n : ℕ} (τ : Equiv.Perm (Fin n)) (r : Fin (n + 1)) :
    inversionCode (extendLast τ r) (Fin.last n) = n - r.val := by
  unfold inversionCode
  rw [show (univ.filter fun j : Fin (n + 1) =>
      j < Fin.last n ∧ extendLast τ r (Fin.last n) < extendLast τ r j).card =
    (Ioi r).card by
    apply Finset.card_bij (fun j _ => extendLast τ r j)
    · intro j hj
      simpa using mem_Ioi.mpr (mem_filter.mp hj).2.2
    · intro j hj j' hj' h
      exact (extendLast τ r).injective h
    · intro b hb
      have hbr : b ≠ r := (mem_Ioi.mp hb).ne'
      obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hbr
      refine ⟨(τ.symm x).castSucc, ?_, ?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_univ _, Fin.castSucc_lt_last _, ?_⟩
        simpa [hx] using mem_Ioi.mp hb
      · simp [hx]]
  rw [Fin.card_Ioi]
  omega

/-- The inversion code at position `i` is at most `i`. -/
theorem inversionCode_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    inversionCode σ i ≤ i.val := by
  calc
    inversionCode σ i ≤ (Iio i).card := by
      apply card_le_card
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact mem_Iio.mpr hj.1
    _ = i.val := Fin.card_Iio i

/-- The inversion code, packaged with its tight bound. -/
noncomputable def inversionCodeFin {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Fin (i.val + 1) :=
  ⟨inversionCode σ i, Nat.lt_succ_of_le (inversionCode_le σ i)⟩

/-- The inversion code determines a permutation. -/
theorem inversionCode_injective (n : ℕ) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) => (fun i => inversionCode σ i)) := by
  induction n with
  | zero => intro σ τ h; ext i; exact i.elim0
  | succ n ih =>
    intro σ τ h
    obtain ⟨⟨σ', r⟩, rfl⟩ := (extendLast_bijective n).2 σ
    obtain ⟨⟨τ', s⟩, rfl⟩ := (extendLast_bijective n).2 τ
    have hrs : n - r.val = n - s.val := by
      simpa only [inversionCode_extendLast_last] using congrFun h (Fin.last n)
    have hrs' : r = s := by
      apply Fin.ext
      omega
    subst s
    have hστ : σ' = τ' := by
      apply ih
      funext i
      simpa only [inversionCode_extendLast_castSucc] using congrFun h i.castSucc
    subst τ'
    rfl

/-- Rényi's inversion-code bijection onto bounded tuples. -/
noncomputable def inversionCodeEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ (∀ i : Fin n, Fin (i.val + 1)) :=
  Equiv.ofBijective (inversionCodeFin (n := n)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro σ τ h
      apply inversionCode_injective n
      funext i
      exact congrArg Fin.val (congrFun h i)
    · simp only [Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
      rw [Finset.prod_fin_eq_prod_range]
      calc
        n.factorial = ∏ i ∈ range n, (i + 1) := Nat.factorial_eq_prod_range_add_one n
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [Finset.mem_range.mp hi]

/-- A position is a record exactly when its inversion code vanishes. -/
theorem isRecord_iff_inversionCode_eq_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    IsRecord σ i ↔ inversionCode σ i = 0 := by
  rw [inversionCode, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [mem_univ, forall_const]
  constructor
  · intro h j hj
    exact (not_lt_of_ge (h j hj.1).le) hj.2
  · intro h j hij
    have hj' : ¬ σ i < σ j := by
      intro hlt
      exact h ⟨hij, hlt⟩
    exact lt_of_le_of_ne (le_of_not_gt hj') (σ.injective.ne (Fin.ne_of_lt hij))

@[simp] theorem inversionCodeFin_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    inversionCodeFin σ i = 0 ↔ IsRecord σ i := by
  unfold inversionCodeFin
  simp only [Fin.ext_iff, Fin.val_zero]
  exact (isRecord_iff_inversionCode_eq_zero σ i).symm


/-- Position zero is always a record. -/
theorem isRecord_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    IsRecord σ ⟨0, hn⟩ := by
  intro i hi
  exact (Nat.not_lt_zero i.val hi).elim

/-- Equality of record sets, coordinate by coordinate in the inversion code. -/
theorem recordPositions_eq_iff_inversionCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Finset (Fin n)) : recordPositions σ = T ↔
      ∀ i, inversionCodeFin σ i = 0 ↔ i ∈ T := by
  simp only [recordPositions, Finset.ext_iff, mem_filter, mem_univ, true_and,
    inversionCodeFin_eq_zero_iff]

/-- Bounded code tuples having zeros exactly at the prescribed record positions. -/
noncomputable def codeFiber {n : ℕ} (T : Finset (Fin n)) :
    Finset (∀ i : Fin n, Fin (i.val + 1)) :=
  Fintype.piFinset fun i => if i ∈ T then {0} else univ.erase 0

/-- The number of permutations with a prescribed set of records. -/
theorem card_recordPositions_eq {n : ℕ} (hn : 1 ≤ n) (T : Finset (Fin n)) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => recordPositions σ = T).card =
      if (⟨0, hn⟩ : Fin n) ∈ T then ∏ j ∈ univ \ T, (j : ℕ) else 0 := by
  classical
  by_cases hzero : (⟨0, hn⟩ : Fin n) ∈ T
  · simp only [hzero, ↓reduceIte]
    calc
      (univ.filter fun σ : Equiv.Perm (Fin n) => recordPositions σ = T).card =
          (codeFiber T).card := by
        apply Finset.card_bij (fun σ _ => inversionCodeFin σ)
        · intro σ hσ
          have hrec := (recordPositions_eq_iff_inversionCode σ T).mp
            (mem_filter.mp hσ).2
          apply Fintype.mem_piFinset.mpr
          intro i
          by_cases hi : i ∈ T
          · simp [hi, (hrec i).mpr hi]
          · simp [hi, ne_eq, (hrec i).not.mpr hi]
        · intro σ hσ τ hτ h
          exact (inversionCodeEquiv n).injective h
        · intro r hr
          refine ⟨(inversionCodeEquiv n).symm r, ?_, (inversionCodeEquiv n).apply_symm_apply r⟩
          apply mem_filter.mpr
          refine ⟨mem_univ _, (recordPositions_eq_iff_inversionCode _ T).mpr ?_⟩
          intro i
          have hi := Fintype.mem_piFinset.mp hr i
          have hir : inversionCodeFin ((inversionCodeEquiv n).symm r) = r :=
            (inversionCodeEquiv n).apply_symm_apply r
          rw [hir]
          by_cases hiT : i ∈ T
          · exact iff_of_true (by simpa [hiT] using hi) hiT
          · exact iff_of_false (by simpa [hiT] using hi) hiT
      _ = ∏ i : Fin n, if i ∈ T then 1 else (i : ℕ) := by
        rw [codeFiber, Fintype.card_piFinset]
        apply Finset.prod_congr rfl
        intro i hi
        by_cases hiT : i ∈ T <;> simp [hiT]
      _ = ∏ i : Fin n, if i ∈ univ \ T then (i : ℕ) else 1 := by
        apply Finset.prod_congr rfl
        intro i hi
        by_cases hiT : i ∈ T <;> simp [hiT]
      _ = ∏ j ∈ univ \ T, (j : ℕ) := Fintype.prod_ite_mem _ _
  · simp only [hzero, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ hσ hrec
    have hmem : (⟨0, hn⟩ : Fin n) ∈ recordPositions σ := by
      exact mem_filter.mpr ⟨mem_univ _, isRecord_zero σ hn⟩
    exact hzero (hrec ▸ hmem)

/-- Reindex a sum over permutations by inversion codes. -/
theorem sum_inversionCode {R : Type*} [AddCommMonoid R] (n : ℕ)
    (F : (∀ i : Fin n, Fin (i.val + 1)) → R) :
    ∑ σ : Equiv.Perm (Fin n), F (inversionCodeFin σ) = ∑ r, F r :=
  (inversionCodeEquiv n).sum_comp F

/-- A coordinate sum separates the zero code from the `i` nonzero codes. -/
theorem sum_code_coordinate {R : Type*} [AddCommMonoid R] (i : ℕ) (f g : R) :
    ∑ a : Fin (i + 1), (if a = 0 then f else g) = f + i • g := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0]
  have hcard : Fintype.card {x : Fin (i + 1) // x ≠ 0} = i :=
    (Fintype.card_congr (finSuccAboveEquiv (0 : Fin (i + 1))).symm).trans
      (Fintype.card_fin i)
  congr 1
  calc
    ∑ x : {x : Fin (i + 1) // x ≠ 0}, (if (x : Fin (i + 1)) = 0 then f else g) =
        ∑ _x : {x : Fin (i + 1) // x ≠ 0}, g := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [x.property, ↓reduceIte]
    _ = i • g := by simp only [Finset.sum_const, Finset.card_univ, hcard]

/-- Products of record-dependent weights factor into independent coordinate sums. -/
theorem sum_recordWeights {R : Type*} [CommSemiring R] {n : ℕ} (f g : Fin n → R) :
    ∑ σ : Equiv.Perm (Fin n), ∏ i, (if IsRecord σ i then f i else g i) =
      ∏ i, (f i + (i : ℕ) • g i) := by
  calc
    ∑ σ : Equiv.Perm (Fin n), ∏ i, (if IsRecord σ i then f i else g i) =
        ∑ σ : Equiv.Perm (Fin n), ∏ i,
          (if inversionCodeFin σ i = 0 then f i else g i) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      apply Finset.prod_congr rfl
      intro i hi
      simp only [inversionCodeFin_eq_zero_iff]
    _ = ∑ r : ∀ i : Fin n, Fin (i.val + 1), ∏ i,
          (if r i = 0 then f i else g i) := sum_inversionCode n (fun r => ∏ i, if r i = 0 then f i else g i)
    _ = ∏ i, ∑ a : Fin (i.val + 1), (if a = 0 then f i else g i) :=
      (Fintype.prod_sum (fun i a => if a = 0 then f i else g i)).symm
    _ = ∏ i, (f i + (i : ℕ) • g i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact sum_code_coordinate i.val (f i) (g i)

/-- The uniform law of a set of permutations is its cardinality divided by `n!`. -/
theorem uniformPerm_real (n : ℕ) (A : Set (Equiv.Perm (Fin n))) :
    (uniformPerm n).real A = ((Set.toFinite A).toFinset.card : ℝ) / n.factorial := by
  rw [MeasureTheory.Measure.real, uniformPerm, ProbabilityTheory.uniformOn_univ,
    MeasureTheory.Measure.count_apply_finite A (Set.toFinite A), ENNReal.toReal_div]
  simp [Fintype.card_perm]


/-- The factorial as a product over the finite positions, with real values. -/
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable local instance (n : ℕ) : MeasureTheory.IsFiniteMeasure (uniformPerm n) := by
  unfold uniformPerm
  infer_instance

theorem natCast_factorial_eq_prod (n : ℕ) :
    (n.factorial : ℝ) = ∏ i : Fin n, ((i : ℝ) + 1) := by
  calc
    (n.factorial : ℝ) = ((∏ i ∈ range n, (i + 1) : ℕ) : ℝ) :=
      congrArg (fun m : ℕ => (m : ℝ)) (Nat.factorial_eq_prod_range_add_one n)
    _ = ∏ i ∈ range n, ((i : ℝ) + 1) := by
      simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
    _ = ∏ i : Fin n, ((i : ℝ) + 1) := by
      rw [Finset.prod_fin_eq_prod_range]
      apply Finset.prod_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]

/-- The normalized form of `sum_recordWeights` over the reals. -/
theorem normalized_sum_recordWeights {n : ℕ} (f g : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, (if IsRecord σ i then f i else g i)) /
        n.factorial =
      ∏ i, (f i + (i : ℕ) • g i) / ((i : ℝ) + 1) := by
  calc
    (∑ σ : Equiv.Perm (Fin n), ∏ i, (if IsRecord σ i then f i else g i)) /
        n.factorial =
        ∑ σ : Equiv.Perm (Fin n), ∏ i,
          (if IsRecord σ i then f i / ((i : ℝ) + 1) else g i / ((i : ℝ) + 1)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [show (n.factorial : ℝ) = ∏ i : Fin n, ((i : ℝ) + 1) from
        natCast_factorial_eq_prod n]
      simp only [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      split_ifs <;> rfl
    _ = ∏ i, (f i / ((i : ℝ) + 1) + (i : ℕ) • (g i / ((i : ℝ) + 1))) :=
      sum_recordWeights _ _
    _ = ∏ i, (f i + (i : ℕ) • g i) / ((i : ℝ) + 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi0 : ((i : ℝ) + 1) ≠ 0 := by positivity
      rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_div_assoc, ← add_div]

/-- Uniform probability as a normalized sum of zero-one weights. -/
theorem uniformPerm_real_eq_sum (n : ℕ) (A : Set (Equiv.Perm (Fin n))) :
    (uniformPerm n).real A = (∑ σ : Equiv.Perm (Fin n), if σ ∈ A then (1 : ℝ) else 0) /
      n.factorial := by
  rw [uniformPerm_real]
  have hfin : (Set.toFinite A).toFinset = univ.filter (fun σ => σ ∈ A) := by
    ext σ
    simp
  rw [hfin, Finset.card_filter]
  simp

/-- Weight `1` at a record, for a specified joint indicator event. -/
noncomputable def eventOne {n : ℕ} (I : Finset (Fin n)) (sets : ∀ _ : Fin n, Set ℕ)
    (i : Fin n) : ℝ :=
  if i ∈ I then (if 1 ∈ sets i then 1 else 0) else 1

/-- Weight `1` at a non-record, for a specified joint indicator event. -/
noncomputable def eventZero {n : ℕ} (I : Finset (Fin n)) (sets : ∀ _ : Fin n, Set ℕ)
    (i : Fin n) : ℝ :=
  if i ∈ I then (if 0 ∈ sets i then 1 else 0) else 1

/-- The product of joint-event weights is the indicator of the joint event. -/
theorem prod_eventWeights {n : ℕ} (I : Finset (Fin n)) (sets : ∀ _ : Fin n, Set ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ∏ i, (if IsRecord σ i then eventOne I sets i else eventZero I sets i) =
      if σ ∈ ⋂ i ∈ I, recordIndicator i ⁻¹' sets i then (1 : ℝ) else 0 := by
  classical
  by_cases hA : σ ∈ ⋂ i ∈ I, recordIndicator i ⁻¹' sets i
  · have hmem : ∀ i, i ∈ I → recordIndicator i σ ∈ sets i :=
      Set.mem_iInter₂.mp hA
    simp only [hA, ↓reduceIte]
    apply Finset.prod_eq_one
    intro i hi
    by_cases hiI : i ∈ I
    · have hv := hmem i hiI
      by_cases hr : IsRecord σ i
      · have hv1 : 1 ∈ sets i := by simpa [recordIndicator, hr] using hv
        simp [eventOne, hiI, hr, hv1]
      · have hv0 : 0 ∈ sets i := by simpa [recordIndicator, hr] using hv
        simp [eventZero, hiI, hr, hv0]
    · by_cases hr : IsRecord σ i <;> simp [eventOne, eventZero, hiI, hr]
  · have hnot : ¬ ∀ i, i ∈ I → recordIndicator i σ ∈ sets i := by
      intro h
      exact hA (Set.mem_iInter₂.mpr h)
    push Not at hnot
    obtain ⟨i, hiI, hv⟩ := hnot
    simp only [hA, ↓reduceIte]
    apply Finset.prod_eq_zero (mem_univ i)
    by_cases hr : IsRecord σ i
    · have hv1 : 1 ∉ sets i := by simpa [recordIndicator, hr] using hv
      simp [eventOne, hiI, hr, hv1]
    · have hv0 : 0 ∉ sets i := by simpa [recordIndicator, hr] using hv
      simp [eventZero, hiI, hr, hv0]

/-- Probability of an arbitrary finite joint event for record indicators. -/
theorem real_iInter_recordIndicator {n : ℕ} (I : Finset (Fin n))
    (sets : ∀ _ : Fin n, Set ℕ) :
    (uniformPerm n).real (⋂ i ∈ I, recordIndicator i ⁻¹' sets i) =
      ∏ i ∈ I, ((if 1 ∈ sets i then (1 : ℝ) else 0) +
        (i : ℕ) • (if 0 ∈ sets i then (1 : ℝ) else 0)) / ((i : ℝ) + 1) := by
  rw [uniformPerm_real_eq_sum]
  have hsum : (∑ σ : Equiv.Perm (Fin n),
      if σ ∈ ⋂ i ∈ I, recordIndicator i ⁻¹' sets i then (1 : ℝ) else 0) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i,
        (if IsRecord σ i then eventOne I sets i else eventZero I sets i) := by
    apply Finset.sum_congr rfl
    intro σ hσ
    exact (prod_eventWeights I sets σ).symm
  rw [hsum, normalized_sum_recordWeights]
  have hout : ∀ i : Fin n, i ∉ I →
      (eventOne I sets i + (i : ℕ) • eventZero I sets i) / ((i : ℝ) + 1) = 1 := by
    intro i hi
    simp only [eventOne, eventZero, hi, ↓reduceIte, nsmul_eq_mul, mul_one]
    have hi0 : ((i : ℝ) + 1) ≠ 0 := by positivity
    rw [add_comm 1 (i : ℝ), div_self hi0]
  rw [show (∏ i, (eventOne I sets i + (i : ℕ) • eventZero I sets i) /
      ((i : ℝ) + 1)) = ∏ i ∈ I, (eventOne I sets i + (i : ℕ) • eventZero I sets i) /
        ((i : ℝ) + 1) by
    symm
    apply Finset.prod_subset (Finset.subset_univ I)
    intro i hi huni
    exact hout i huni]
  apply Finset.prod_congr rfl
  intro i hi
  simp [eventOne, eventZero, hi]


/-- The product in Lemmas 3.2 and 4.2, as a quotient by `n!`. -/
theorem record_weight {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    (∏ v ∈ S, (1 : ℝ) / v) * ∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v) =
      (∏ v ∈ Icc 1 n \ S, ((v : ℝ) - 1)) / n.factorial := by
  classical
  have hfac : (∏ v ∈ Icc 1 n, v) = n.factorial := by
    rw [show Icc 1 n = Ico 1 (n + 1) by ext v; simp only [mem_Icc, mem_Ico]; omega]
    exact Finset.prod_Ico_id_eq_factorial n
  have hfacR : (∏ v ∈ Icc 1 n, (v : ℝ)) = (n.factorial : ℝ) := by
    rw [← Nat.cast_prod, hfac]
  have hsplit : (∏ v ∈ S, (v : ℝ)) * ∏ v ∈ Icc 1 n \ S, (v : ℝ) =
      (n.factorial : ℝ) := by
    rw [mul_comm, Finset.prod_sdiff hS]
    exact hfacR
  rw [← hsplit]
  have hrec : (∏ v ∈ S, (1 : ℝ) / v) = 1 / ∏ v ∈ S, (v : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have hcomp : (∏ v ∈ Icc 1 n \ S, (1 - (1 : ℝ) / v)) =
      (∏ v ∈ Icc 1 n \ S, ((v : ℝ) - 1)) / ∏ v ∈ Icc 1 n \ S, (v : ℝ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro v hv
    have hv0 : (v : ℝ) ≠ 0 := by
      have hv' := (Finset.mem_sdiff.mp hv).1
      simp only [mem_Icc] at hv'
      exact_mod_cast (by omega : v ≠ 0)
    field_simp
  rw [hrec, hcomp, div_mul_div_comm, one_mul]

/-- Expand the count of a record-set predicate over all possible record sets. -/
theorem card_recordPredicate_eq_sum {n : ℕ} (hn : 1 ≤ n) (P : Finset (Fin n) → Prop)
    [DecidablePred P] :
    (univ.filter fun σ : Equiv.Perm (Fin n) => P (recordPositions σ)).card =
      ∑ T ∈ univ.powerset with (⟨0, hn⟩ : Fin n) ∈ T ∧ P T,
        ∏ j ∈ univ \ T, (j : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (s := univ.filter fun σ : Equiv.Perm (Fin n) => P (recordPositions σ))
    (t := univ.powerset.filter fun T => (⟨0, hn⟩ : Fin n) ∈ T ∧ P T)
    (f := recordPositions) ?_]
  · apply Finset.sum_congr rfl
    intro T hT
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hT
    have hEq : (univ.filter fun σ : Equiv.Perm (Fin n) => P (recordPositions σ)).filter
        (fun σ => recordPositions σ = T) =
        univ.filter fun σ : Equiv.Perm (Fin n) => recordPositions σ = T := by
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hT.2, h⟩
    rw [hEq, card_recordPositions_eq hn T]
    simp only [hT.1, ↓reduceIte]
  · intro σ hσ
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (subset_univ _),
      mem_filter.mpr ⟨mem_univ _, isRecord_zero σ hn⟩, (mem_filter.mp hσ).2⟩

/-- Convert zero-based finite positions to the paper's one-based positions. -/
def toOneBased {n : ℕ} (T : Finset (Fin n)) : Finset ℕ :=
  T.image fun j => j.val + 1

@[simp] theorem mem_toOneBased {n : ℕ} {T : Finset (Fin n)} {v : ℕ} :
    v ∈ toOneBased T ↔ ∃ j ∈ T, j.val + 1 = v := by
  exact mem_image

@[simp] theorem card_toOneBased {n : ℕ} (T : Finset (Fin n)) :
    (toOneBased T).card = T.card := by
  apply Finset.card_image_of_injective
  intro i j hij
  apply Fin.ext
  change i.val + 1 = j.val + 1 at hij
  omega

@[simp] theorem sum_toOneBased {n : ℕ} (T : Finset (Fin n)) :
    ∑ v ∈ toOneBased T, v = ∑ j ∈ T, (j.val + 1) := by
  apply Finset.sum_image
  intro i hi j hj hij
  apply Fin.ext
  change i.val + 1 = j.val + 1 at hij
  omega

theorem one_mem_toOneBased_iff {n : ℕ} (hn : 1 ≤ n) (T : Finset (Fin n)) :
    1 ∈ toOneBased T ↔ (⟨0, hn⟩ : Fin n) ∈ T := by
  constructor
  · intro h
    obtain ⟨j, hj, heq⟩ := mem_toOneBased.mp h
    have hj0 : j = ⟨0, hn⟩ := by apply Fin.ext; simp; omega
    simpa [hj0] using hj
  · intro h
    exact mem_toOneBased.mpr ⟨⟨0, hn⟩, h, rfl⟩

theorem toOneBased_subset {n : ℕ} (T : Finset (Fin n)) : toOneBased T ⊆ Icc 1 n := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := mem_toOneBased.mp hv
  simp only [mem_Icc]
  omega

theorem toOneBased_injective {n : ℕ} : Function.Injective (toOneBased (n := n)) := by
  intro T U h
  ext j
  have hval := Finset.ext_iff.mp h (j.val + 1)
  simp only [mem_toOneBased] at hval
  constructor
  · intro hj
    obtain ⟨i, hi, heq⟩ := hval.mp ⟨j, hj, rfl⟩
    have : i = j := by apply Fin.ext; change i.val + 1 = j.val + 1 at heq; omega
    simpa [this] using hi
  · intro hj
    obtain ⟨i, hi, heq⟩ := hval.mpr ⟨j, hj, rfl⟩
    have : i = j := by apply Fin.ext; change i.val + 1 = j.val + 1 at heq; omega
    simpa [this] using hi

theorem toOneBased_compl {n : ℕ} (T : Finset (Fin n)) :
    Icc 1 n \ toOneBased T = (univ \ T).image (fun j : Fin n => j.val + 1) := by
  ext v
  constructor
  · intro hv
    have hvIcc := (mem_sdiff.mp hv).1
    have hvnot := (mem_sdiff.mp hv).2
    simp only [mem_Icc] at hvIcc
    apply mem_image.mpr
    let j : Fin n := ⟨v - 1, by omega⟩
    refine ⟨j, Finset.mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro hjT
      exact hvnot (mem_toOneBased.mpr ⟨j, hjT, by simp [j]; omega⟩)
    · simp [j]
      omega
  · intro hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hjT : j ∉ T := (mem_sdiff.mp hj).2
    apply Finset.mem_sdiff.mpr
    constructor
    · exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hmem
      obtain ⟨i, hi, heq⟩ := mem_toOneBased.mp hmem
      have hij : i = j := by apply Fin.ext; change i.val + 1 = j.val + 1 at heq; omega
      exact hjT (hij ▸ hi)

/-- The numerator of `record_weight` after converting the record set. -/
theorem prod_toOneBased_compl {n : ℕ} (T : Finset (Fin n)) :
    (∏ v ∈ Icc 1 n \ toOneBased T, ((v : ℝ) - 1)) = ∏ j ∈ univ \ T, (j : ℝ) := by
  rw [toOneBased_compl, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro j hj
    norm_num
  · intro i hi j hj hij
    apply Fin.ext
    change i.val + 1 = j.val + 1 at hij
    omega

/-- Proposition 2.3. -/
theorem main (n : ℕ) (hn : 1 ≤ n) :
    ProbabilityTheory.iIndepFun (fun k : Fin n => recordIndicator k) (uniformPerm n) ∧
      ∀ k : Fin n, (uniformPerm n).real {σ | recordIndicator k σ = 1} = 1 / ((k : ℝ) + 1) := by
  have _hn := hn
  constructor
  · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro I sets hsets
    apply (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top (uniformPerm n) _)
      (ENNReal.prod_ne_top fun _ _ => MeasureTheory.measure_ne_top (uniformPerm n) _)).mp
    simp only [ENNReal.toReal_prod]
    change (uniformPerm n).real (⋂ i ∈ I, recordIndicator i ⁻¹' sets i) =
      ∏ i ∈ I, (uniformPerm n).real (recordIndicator i ⁻¹' sets i)
    rw [real_iInter_recordIndicator]
    apply Finset.prod_congr rfl
    intro i hi
    have hsingle := real_iInter_recordIndicator (n := n) {i} sets
    simpa using hsingle.symm
  · intro k
    have hsingle := real_iInter_recordIndicator (n := n) {k} (fun _ => {1})
    have heq : (recordIndicator k ⁻¹' {1}) = {σ | recordIndicator k σ = 1} := by
      ext σ
      simp
    rw [← heq]
    simpa using hsingle

end PermutationRecords.Proofs.Proposition2_3

