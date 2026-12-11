# Formalization report

## Purpose and scope

This report records which results of the paper are covered by proved Lean declarations, and the
substantive differences between the printed statements and proofs and the formal ones. It is a
completion artifact for a paper-companion formalization, not a log of every Lean edit.

- **Paper and version:** I. Kortchemski, *Asymptotic behavior of permutation records*,
  arXiv:0804.0446, version 3 (the numbering below is that of this version).
- **Publication status:** published, J. Combin. Theory Ser. A 116 (2009) 1154–1166,
  doi:10.1016/j.jcta.2009.03.003. Per the published version (J. Combin. Theory Ser. A 116 (2009)),
  which was compared with arXiv v3, the appendix results are numbered A.1, A.2, A.3; these are
  Theorem 5.1, Proposition 5.2 and Lemma 5.3 of the arXiv version, and the numbering is otherwise
  the same.
- **Declared formalization scope:** every numbered result of arXiv v3: Definitions 2.1, 2.5, 4.3,
  4.4; Examples 2.2, 2.4; Propositions 2.3, 2.6, 4.5, 4.6, 4.9, 4.11, 5.2 (= A.2); Theorems 3.1, 4.1;
  Lemmas 3.2, 3.3, 4.2, 4.7, 4.8, 4.10, 4.12, 5.3 (= A.3). Excluded: Theorem 5.1 (= A.1, Temme's
  uniform asymptotic expansion), which is a result cited from the literature; it appears only through
  the definition of the expression used in Proposition 5.2. As written in the paper, that expression is
  built from `∏_{j=1}^n (u+j)`, whose coefficient of `u^m` is `c(n+1, m+1)` (Proposition 2.6), so it
  concerns `c(n+1, m+1)` rather than `c(n, m)` as the paper states; Proposition 5.2 is stated for the
  expression as written (see "Corrections to the paper").
- **Lean repository and revision:** the repository containing this file, at the revision that
  contains it.
- **Lean/Mathlib versions:** Lean 4 `v4.35.0`, with the Mathlib revision pinned in the repository's
  Lake manifest.

All 19 numbered statements in scope (Examples, Propositions, Lemmas, Theorems) are proved. The
definitions are in `PermutationRecords/Defs.lean`, the statements in
`PermutationRecords/Statements.lean` (each is closed by `exact Proofs.<Module>.main …`), and the
proofs in `PermutationRecords/Proofs/*.lean`. `Challenge.lean` restates the statements and every
definition they reach, importing only Mathlib; `Solution.lean` is the matching solution module;
`comparator.json` lists the 19 theorem names.

## Result correspondence

All Lean names are in the namespace `PermutationRecords`. "Departures" refers to the numbered
differences D1–D10 below.

| Paper result | Lean declaration | Status | Departures from the printed statement |
| --- | --- | --- | --- |
| Definition 2.1 (record, `rec`, `srec`, generating functions `T_n`, `P_n`, indicators `X_k`) | `IsRecord`, `recordPositions`, `rec`, `srec`, `recGF`, `srecGF`, `recordIndicator` | defined | zero-based positions (D1) |
| Example 2.2 | `example_2_2` | proved | none (the permutation is shifted to values `0..7`; the statement is read back in one-based terms) |
| Proposition 2.3 (Rényi) | `proposition_2_3` | proved | `n ≥ 1` (D5); independence stated as Mathlib `iIndepFun` (D1); `hn` unused (D7) |
| Example 2.4 | `example_2_4` | proved | none (the inversion code `inversionCode`, zero-based) |
| Definition 2.5 (`𝒞(n,k)`) | `bigC` (and `c` for `c(n,k)`, Introduction (I)) | defined | cardinalities of finite sets (D1) |
| Proposition 2.6 | `proposition_2_6` | proved | `n ≥ 1` (D5); coefficients stated as `coeff k = c n k` / `bigC n k`; `hn` unused (D7) |
| Theorem 3.1 | `theorem_3_1` | proved | `n ≥ 2` (D3); sup stated pointwise in `x` with one constant, here 5 (D1, D9) |
| Lemma 3.2 | `lemma_3_2` | proved | `n ≥ 1` (D5); tuples as finite sets (D1) |
| Lemma 3.3 | `lemma_3_3` | proved | `n ≥ 1` (D5) |
| Theorem 4.1 | `theorem_4_1` | proved | `n ≥ 2` (D3); pointwise bound, one constant, here 7 (D1, D9); the `n = 2` overlap of the branches of `φ_n` (D1) |
| Lemma 4.2 | `lemma_4_2` | proved | `n ≥ 1` (D5); tuples as finite sets (D1) |
| Definition 4.3 (condition `(C_{k,n})`) | `SatisfiesC` | defined | tuple encoded as a finite set (D1) |
| Definition 4.4 (`m(n,k)`) | `m` (by `sInf`) | defined | junk value `0` outside the meaningful range (D1) |
| Proposition 4.5 | `proposition_4_5` | proved | `n ≥ 1` (D5) |
| Proposition 4.6 | `proposition_4_6` | proved | `n ≥ 4` (D4) |
| Lemma 4.7 | `lemma_4_7` | proved, **corrected statement** | printed statement false in one case, which is kept as an exception (D6); `n ≥ 4` (D4), used; `hk'` unused (D7) |
| Lemma 4.8 | `lemma_4_8` | proved | `n ≥ 4` (D4); stated as bounds on `m(n,k)` (D8) |
| Proposition 4.9 | `proposition_4_9` | proved | `n ≥ 4` (D4) |
| Lemma 4.10 | `lemma_4_10` | proved | `n ≥ 4` (D4); stated as bounds on `m(n,k)` (D8) |
| Proposition 4.11 | `proposition_4_11` | proved | `n ≥ 4` (D4) |
| Lemma 4.12 | `lemma_4_12` | proved | `n ≥ 4` (D4) |
| Theorem 5.1 (= A.1, Temme) | — | out of scope (cited result) | not formalized |
| Proposition 5.2 (= A.2) | `proposition_5_2` | proved | `u₁` defined as a supremum, uniqueness proved (D2) |
| Lemma 5.3 (= A.3) | `lemma_5_3` | proved | `u₁` as in D2; "for `n` large enough" stated as `∀ᶠ n in atTop`; proof route differs (D10) |

The functions `f_n` and `φ_n` of equations (2) and (3) are `f` and `φ`; `i₀` of equation (16) is
`i₀`; Temme's quantities `ϕ`, `ϕ''`, `u₁`, `t₁`, `B`, `g(t₁)` and the expression
`e^B g(t₁) binom(n,m)` are `temmePhi`, `temmePhi''`, `temmeU₁`, `temmeT₁`, `temmeB`, `temmeG`,
`temmeApprox`.

## Encodings and conventions

These are formalization choices with no mathematical effect; they are recorded so that the
statements can be read back against the paper.

- **Zero-based positions and values.** A permutation of length `n` is `σ : Equiv.Perm (Fin n)`;
  the paper's word `a₁ … aₙ` is `σ 0, …, σ (n-1)`. Shifting positions and values down by one
  preserves their order. The paper's position `j` is the `Fin n` index `j - 1`, and sums of
  positions add `j.val + 1`, so `srec` agrees with the paper's.
- **Uniform law.** `uniformPerm n` is Mathlib's `uniformOn Set.univ` on `Equiv.Perm (Fin n)` with the
  discrete σ-algebra.
- **Proposition 2.3.** Independence of the record indicators `X_1, …, X_n` is Mathlib's
  `iIndepFun`, and `P(X_k = 1) = 1/k` is stated for each index (as `1/(k+1)` for the zero-based
  `k : Fin n`).
- **Increasing tuples.** A tuple `1 = v₁ < ⋯ < v_r ≤ n` is the finite set of its entries
  (`S ⊆ {1,…,n}` with `1 ∈ S`); the complementary tuple `v_{r+1} < ⋯ < v_n` of Lemmas 3.2 and 4.2
  is the set complement in `{1,…,n}`. Products and sums over a tuple are products and sums over the
  set.
- **Counting functions.** `c(n,k)` and `𝒞(n,k)` are cardinalities of filtered finite sets of
  permutations.
- **The minimum `m(n,k)`.** Defined by `sInf` over the products of the sets satisfying `(C_{k,n})`;
  it takes the junk value `0` when no set satisfies the condition, which never occurs under the
  hypotheses of the results that use `m`.
- **`i₀(n,k)`.** Defined by `Nat.findGreatest` over `0, …, n-1` of the condition
  `n + (n-1) + ⋯ + (n-i) ≤ k - 1`; junk value `0` when `k - 1 < n`, outside the range of the results.
- **Temme's `u₁`.** Defined as the supremum of the positive solutions of
  `∑_{j=1}^n 1/(u+j) = m/u`. Uniqueness of the positive solution for `1 ≤ m < n` is proved in the
  development, not assumed, so the definition agrees with the paper's.
- **Sup bounds of Theorems 3.1 and 4.1.** The paper's `sup_{x∈[0,1]} |…| ≤ C/ln n` is stated as
  "there is one constant `C` such that for every `n ≥ 2` and every `x ∈ [0,1]`,
  `|…| ≤ C/ln n`", which is equivalent.
- **The `n = 2` overlap in `φ_n`.** For `n = 2` the first two branches of equation (3) overlap on
  `[2/3, 1)`, where both equal `1`; `φ` takes the first branch there.

## Substantive differences

### D1 — Encodings (see "Encodings and conventions")

- **Classification:** formalization choice.
- **Mathematical effect:** none. The encodings listed above preserve the paper's statements; the one
  place where the printed text is ambiguous (the `n = 2` overlap of the two branches of `φ_n`) is
  harmless because both branches give the same value.

### D2 — Temme's `u₁` as a supremum

- **Paper:** `u₁` is "the positive solution" of `ϕ'(u) = 0`.
- **Formalization:** `temmeU₁` is the supremum of the positive roots; uniqueness for `1 ≤ m < n` is
  proved as part of the development.
- **Classification:** formalization choice (the paper's uniqueness is implicit).
- **Mathematical effect:** none.

### D3 — `n ≥ 2` in Theorems 3.1 and 4.1

- **Paper:** the bounds are stated for all `n` with right-hand side `C/ln n`.
- **Formalization:** `n ≥ 2`; for `n = 1`, `ln 1 = 0` and the right-hand side `C/ln n` is a division
  by zero (`0` in Lean), so the bound would read `|ln f_1(x)/0 − (1−x)| ≤ 0`, i.e. `1 − x ≤ 0`,
  which fails for `x < 1`; hence `n ≥ 2`.
- **Classification:** imprecision (implicit lower bound on `n`).
- **Mathematical effect:** changed hypothesis, as intended by the paper.

### D4 — `n ≥ 4` from Proposition 4.6 on

- **Paper:** Section 4 says "`n` will be considered as an integer greater than 3".
- **Formalization:** the hypothesis `4 ≤ n` is written explicitly in Propositions 4.6, 4.9, 4.11 and
  Lemmas 4.7, 4.8, 4.10, 4.12. Theorem 4.1 is proved for `n ≥ 2`, the cases `n < 4` being handled by
  direct bounds.
- **Classification:** imprecision (stated once, globally, in the paper).
- **Mathematical effect:** none.

### D5 — `n ≥ 1` in Propositions 2.3, 2.6, 4.5 and Lemmas 3.2, 3.3, 4.2

- **Paper:** `n` is implicitly a positive integer.
- **Formalization:** `1 ≤ n` is an explicit hypothesis. It is used in Lemmas 3.2, 3.3, 4.2 and
  Proposition 4.5 (to name position `0`), and is not needed in Propositions 2.3 and 2.6 (see D7).
- **Classification:** imprecision.
- **Mathematical effect:** none.

### D6 — Lemma 4.7 is false as printed in one case, and is corrected

- **Paper:** for `n + 1 ≤ k < n(n-1)/2`, a tuple `S` realising `m(n,k)` contains `n - i` for every
  `0 ≤ i ≤ i₀`.
- **Failure:** the claim fails exactly when the remainder `k - 1 - (n + (n-1) + ⋯ + (n - i₀))` equals
  `1`. Example: `n = 6`, `k = 8`. Then `i₀ = 0` and the remainder is `8 - 1 - 6 = 1`; the only
  minimiser is `{1, 2, 5}` (product 10; the only other admissible set is `{1, 3, 4}`, of product
  12), and it does not contain `n - i₀ = 6`.
- **Formalization:** `lemma_4_7` states two conclusions: if the remainder is not `1`, then
  `n - i ∈ S` for every `i ≤ i₀`; in every case, `n - i ∈ S` for every `i < i₀`. The corrected
  statement therefore drops the conclusion for `i = i₀` when the remainder is `1`. The form
  `{1, 2, r-1} ∪ {r+1, …, n}` of the minimiser in that case, with `r = n - i₀ ≥ 4`, is shown in the
  proof; it is not part of the exported statement.
- **Classification:** error in the paper (a false statement; counterexample above).
- **Mathematical effect:** correction. The downstream results (Lemmas 4.8, 4.10 and Propositions 4.9,
  4.11) are unaffected: their bounds also cover the exceptional case (the factor `2(r-1) ≥ r` is
  absorbed in the lower bound by the structure of the minimiser), and they are proved.
- **Paper argument checked:** partly; the exchange argument of the paper is re-proved with the
  remainder-1 case kept (see "Proof routes that differ from the paper's").
- **Manuscript action:** revision required (erratum).

### D7 — Hypotheses unused by the proofs (statements unchanged)

Each `main` was read for binders prefixed `_` or not used in the proof.

- Lemma 4.7: `hk'` (`k < n(n-1)/2`) is not used by the exchange argument. The hypothesis `hn`
  (`4 ≤ n`) is used: it supplies `1 ≤ n`, and removing it breaks the proof.
- Proposition 2.3: `hn` (`1 ≤ n`) is bound and discarded.
- Proposition 2.6: `hn` (`1 ≤ n`) is bound and discarded.

All other hypotheses of the 19 statements are used, directly or through the results they invoke. The
statements are kept as frozen, with the paper's hypotheses.

- **Classification:** formalization choice (hypotheses kept as printed).
- **Mathematical effect:** none; the results hold under weaker hypotheses than stated.

### D8 — Lemmas 4.8 and 4.10 stated as bounds on `m(n,k)`

- **Paper:** the lemmas are stated for a tuple `(v₁, …, v_r)` realising the minimum, with the bounds
  on `m(n,k)`.
- **Formalization:** the bounds are stated directly for `m n k`, with no tuple in the statement; the
  tuple only appears in the proof. The two statements are equivalent, since the minimum is attained.
- **Classification:** formalization choice.
- **Mathematical effect:** none.

### D9 — Explicit constants in Theorems 3.1 and 4.1

- **Paper:** an unspecified constant `C` (resp. `C̃`).
- **Formalization:** `C = 5` for Theorem 3.1 and `C = 7` for Theorem 4.1, obtained from elementary
  bounds on `ln j!` (`j ln j - j ≤ ln j! ≤ j ln j`) together with Lemma 3.3 (resp. Propositions 4.6
  and 4.11 and Lemma 4.12).
- **Classification:** formalization choice.
- **Mathematical effect:** stronger result (explicit constants).

### D10 — Lemma 5.3: the paper's upper-bound comparison is invalid

- **Paper:** the upper bound passes through a comparison with `x + 1/n`, concluding
  `u₁ ≤ n(x + 1/n)/(1 - (x + 1/n)) ≤ nx/(1 - x) + 1` "for `n` large enough". That comparison is
  not valid.
- **Failure:** the step `(nx+1)/(1-x-1/n) ≤ nx/(1-x) + 1` fails for every fixed `0 < x < 1` and
  large `n`.
- **Formalization:** `⌊nx⌋ ≤ nx` gives `u₁ ≤ nx/(1-x)`, hence the stated bound
  `u₁/n ≤ x/(1-x) + 1/n` directly (the statement of Lemma 5.3, and the one used in Proposition 5.2).
- **Classification:** error in the paper (a proof step that does not follow); the statement is
  correct and is proved.
- **Mathematical effect:** different proof route; statement unchanged.
- **Manuscript action:** revision required (erratum).

## Proof routes that differ from the paper's

- **Lemmas 4.7, 4.8, 4.10:** the lower bounds of Lemmas 4.8 and 4.10 use the paper's exchange argument
  (Lemma 4.7, re-proved with the remainder-1 case kept, D6). Only the upper bounds differ: they use
  explicit tuples satisfying `(C_{k,n})` instead of the paper's AM–GM estimate. Lemma 4.10 is proved
  without the paper's false claim `m(n,k) = n!/u`: it uses only `m(n,k) ≤ n!` and `(r-1)! ≤ eⁿ`,
  from `j + 1 ≤ e^j` and the maximality of `i₀`.
- **Proposition 4.9 (and 4.11):** the relation used is `𝒞(n,k) = n! · P(srec = k)`; the printed proof
  writes `𝒞(n,k) = P(srec = k)/n!`, which is a slip. Proposition 4.11 reuses Proposition 4.9's
  argument with Lemma 4.10 in place of Lemma 4.8 when `k ≥ n(n-1)/2`.
- **Lemma 5.3:** the upper bound from `⌊nx⌋ ≤ nx`, as in D10.
- **Theorems 3.1 and 4.1:** explicit constants (5 and 7) from elementary log-factorial bounds
  (D9), instead of unspecified constants from Stirling's formula.

## Corrections to the paper

Within the reviewed scope, the following errors in the paper were found; each has a checkable reason
in the entry cited:

- the statement of Lemma 4.7 is false in the case where the remainder equals `1` (D6);
- the comparison with `x + 1/n` in the proof of the upper bound of Lemma 5.3 does not follow (D10);
- the proof of Proposition 4.9 inverts the relation between `𝒞(n,k)` and `P(srec = k)` (see "Proof
  routes that differ from the paper's"); the statement is correct.
- Theorem 5.1 and its expression `e^B g(t₁) binom(n, m)` (equation (23)): `ϕ` is built from
  `∏_{j=1}^n (u+j)`, whose coefficient of `u^m` is `c(n+1, m+1)` by Proposition 2.6, so the expression as
  written concerns `c(n+1, m+1)`, not `c(n, m)`; at `m = 1` its ratio to `c(n, 1)` is unbounded. Theorem
  5.1 is not formalized; Proposition 5.2 is stated for the expression as written.

The imprecisions (D3, D4, D5) are boundary conventions and do not affect any statement. No error
was identified in a cited work within the reviewed scope; whether Temme's original statement has the
same indexing was not checked.

## Verification and assumptions

- **Checks before submission (December 2026):** all Lean sources are those of commit `6f9fe84`;
  later commits change documentation only. The strict build, the axiom check and the local
  Comparator run passed on the development sources and in a fresh clone of `6f9fe84`; the CI
  workflow passed on `e3add73`, `f570b4a`, `c73b073` and `230f216`; the official Palomar full
  preflight passed on `f570b4a` (tag `v1.0.0`), `c73b073` (tag `v1.0.1`) and `230f216` (tag `v1.0.2`).
  A later commit corrects the docstring of `temmeApprox` in `Defs.lean` and `Challenge.lean`; the code
  with comments removed is identical, and the recorded types of the frozen declarations are unchanged.
- **Build:** `lake build PermutationRecords Solution Challenge` builds the library, the solution
  module and the challenge module.
- **Axioms:** the advertised exports depend only on `propext`, `Classical.choice` and `Quot.sound`,
  which are exactly the permitted axioms of `comparator.json`.
- **Semantic dependencies:** the main statements rest on the definitions of `Defs.lean` (and, in
  `Challenge.lean`, their verbatim restatement importing only Mathlib): `Equiv.Perm (Fin n)`,
  `uniformPerm`, `IsRecord`, `rec`, `srec`, `recGF`, `srecGF`, `recordIndicator`, `inversionCode`,
  `c`, `bigC`, `f`, `φ`, `SatisfiesC`, `m`, `i₀`, and the `temme…` definitions. The conventions that
  differ from the paper are those of "Encodings and conventions".
- **Statement preservation:** the 19 statements of `Statements.lean` are the frozen declarations;
  each proof in that file is a one-line `exact` of the matching `Proofs.<Module>.main`.
- **Comparator:** configuration `comparator.json` (challenge module `Challenge`, solution module
  `Solution`, the 19 theorem names, permitted axioms `propext`, `Quot.sound`, `Classical.choice`);
  the check compares each theorem statement in `Challenge` with the corresponding statement in
  `Solution` and requires the proofs to use only the permitted axioms.

Building and kernel checking show that the Lean statements are proved from the listed axioms; they do
not show that the statements say what the paper says, and a Challenge and a Solution can share a
misreading of the paper. The correspondence table, D1–D10 and the conventions above are the basis for
reading the statements back against the paper.

## Unresolved coverage or correspondence obligations

None within the declared scope. Theorem 5.1 (= A.1) is out of scope by declaration, being a cited
result.
