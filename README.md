# Asymptotic behavior of permutation records

[![CI](https://github.com/igor-kortchemski/permutation-records-lean/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/permutation-records-lean/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The CI badge above shows the build of the current `main` (strict build, the Challenge, and the axioms
of the 19 numbered declarations). Before submission (December 2026), the official Palomar full
preflight passed on commits `f570b4a` (tag `v1.0.0`), `c73b073` (tag `v1.0.1`) and `230f216` (tag
`v1.0.2`); see
[Verify](#verify) for the checks and the revisions they cover.

Lean 4 formalization of *Asymptotic behavior of permutation records* by Igor Kortchemski
([arXiv:0804.0446v3](https://arxiv.org/abs/0804.0446v3)), published in *Journal of Combinatorial
Theory, Series A* 116 (2009) 1154–1166,
[doi:10.1016/j.jcta.2009.03.003](https://doi.org/10.1016/j.jcta.2009.03.003).
**Every numbered result of arXiv v3 is stated in Lean and proved (19 theorems), except Theorem 5.1
(Temme's uniform asymptotic expansion), a result cited from the literature, which is not
formalized. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no
`sorry` outside the Challenge.**
Links: [statements](PermutationRecords/Statements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

The formalization follows arXiv v3. Per the published version (*J. Combin. Theory Ser. A* 116
(2009)), which was compared with arXiv v3, the appendix results are numbered A.1, A.2, A.3 (Theorem
5.1, Proposition 5.2, Lemma 5.3 of v3); the numbering is otherwise the same.
Definitions 2.1, 2.5, 4.3 and 4.4 are Lean definitions in
[Defs.lean](PermutationRecords/Defs.lean); Theorem 5.1 enters only through the definition of
the expression used in Proposition 5.2. As written in the paper, Temme's expression is built from $\prod_{j=1}^n(u+j)$, whose coefficient of $u^m$ is $c(n+1,m+1)$ (Proposition 2.6), so it concerns $c(n+1,m+1)$ rather than $c(n,m)$ as the paper states; Proposition 5.2 is stated for the expression as written.

## Principal results

A record of a permutation $\sigma$ of $\{1,\dots,n\}$ is a position $j$ with $\sigma(j)>\sigma(i)$ for
all $i<j$. Let $c(n,k)$ be the number of permutations with $k$ records and $\mathcal C(n,k)$ the
number of those whose record positions sum to $k$. The results below are compared with a
Mathlib-only statement file; names are in the namespace `PermutationRecords`.

| Paper | Lean | Statement |
| --- | --- | --- |
| Proposition 2.3 | `proposition_2_3` | (Rényi) the record indicators $X_1,\dots,X_n$ are independent and $\mathbb P(X_k=1)=1/k$ |
| Proposition 2.6 | `proposition_2_6` | $\sum_k c(n,k)q^k=q(q+1)\cdots(q+n-1)$ and $\sum_k\mathcal C(n,k)q^k=q(q^2+1)(q^3+2)\cdots(q^n+n-1)$ |
| Theorem 3.1 | `theorem_3_1` | $\ln f_n(x)/(n\ln n)\to 1-x$, where $f_n(x)=c(n,\lfloor nx\rfloor)$ for $x\ge 1/n$ and $f_n(x)=c(n,1)$ otherwise, uniformly in $x\in[0,1]$, with error $O(1/\ln n)$ |
| Theorem 4.1 | `theorem_4_1` | $\ln \varphi_n(x)/(n\ln n)\to\sqrt{1-x}$, where $\varphi_n(x)=\mathcal C(n,1)$ for $x<6/(n(n+1))$, $\varphi_n(x)=\mathcal C(n,n(n+1)/2)$ for $x\ge 1-2/(n(n+1))$, and $\varphi_n(x)=\mathcal C(n,\lfloor x\,n(n+1)/2\rfloor)$ otherwise, uniformly in $x\in[0,1]$, with error $O(1/\ln n)$ |
| Propositions 4.5, 4.6, 4.9, 4.11 | `proposition_4_5`, `proposition_4_6`, `proposition_4_9`, `proposition_4_11` | two-sided bounds on $\mathbb P(\mathrm{srec}=k)$ (4.5) and on $\mathcal C(n,k)$ (4.6, 4.9, 4.11), in terms of $m(n,k)$, $k-1$ and $\Gamma(n-i_0)$ |
| Proposition 5.2 | `proposition_5_2` | for $m=\lfloor nx\rfloor$ and $0<x<1$, the logarithm of the paper's Temme expression $e^B g(t_1)\binom{n}{m}$ (which, as written, concerns $c(n+1,m+1)$), over $n\ln n$, tends to $1-x$ |

All 19 theorems are compared (see [comparator.json](comparator.json)). The other numbered results
are in [Statements.lean](PermutationRecords/Statements.lean), named after the paper's results in
lower case with underscores:

| Paper | Lean |
| --- | --- |
| Examples 2.2, 2.4 | `example_2_2`, `example_2_4` |
| Lemmas 3.2, 3.3 | `lemma_3_2`, `lemma_3_3` |
| Lemma 4.2 | `lemma_4_2` |
| Lemmas 4.7, 4.8, 4.10, 4.12 | `lemma_4_7`, `lemma_4_8`, `lemma_4_10`, `lemma_4_12` |
| Lemma 5.3 | `lemma_5_3` |

## Corrections and departures

The formalization found one false statement and two faulty proofs. Lemma 4.7 is false as printed
when a remainder equals $1$ (for example $n=6$, $k=8$); the Lean statement is the corrected one and
keeps that case as an exception. In Lemma 5.3, the comparison with $x+1/n$ in the upper bound does
not follow; the statement is correct and is proved by another route. The printed proof of
Proposition 4.9 inverts the relation between $\mathcal C(n,k)$ and $\mathbb P(\mathrm{srec}=k)$; the
statement is correct. In Lemmas 4.8 and 4.10 the lower bounds use the paper's exchange argument
(Lemma 4.7, re-proved with the remainder-1 case kept); only the upper bounds differ, with explicit
tuples instead of the paper's AM–GM estimate, and Lemma 4.10 is proved without the paper's false
claim $m(n,k)=n!/u$ (see the report). Boundary conventions are made explicit: $n\ge 2$ in Theorems
3.1 and 4.1, $n\ge 4$ from
Proposition 4.6 on, and $n\ge 1$ where it is implicit. Theorems 3.1 and 4.1 are proved with explicit
constants. A few hypotheses are unused by the proofs and kept as printed; the report lists them.
See [Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper) and
[Substantive differences](FORMALIZATION_REPORT.md#substantive-differences). Form choices:
permutations are `Equiv.Perm (Fin n)` with zero-based positions and values; increasing tuples are
finite sets.

## Where to start

- [Challenge.lean](Challenge.lean): the 19 compared statements with every definition they reach,
  importing only Mathlib. Its `sorry`s are deliberate holes, filled by
  [Solution.lean](Solution.lean).
- [Statements.lean](PermutationRecords/Statements.lean) and
  [Defs.lean](PermutationRecords/Defs.lean): the 19 statements and the definitions.
- [Proofs/](PermutationRecords/Proofs): one module per result.
- [FORMALIZATION_REPORT.md](FORMALIZATION_REPORT.md): the correspondence between the paper and the
  Lean declarations, with the departures and the corrections.

There is no library dependency other than Mathlib.

## Verify

The project pins Lean `v4.35.0` and Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`), locked in [lake-manifest.json](lake-manifest.json).
Install Lean with the [official guide](https://leanprover-community.github.io/install/project.html),
then run:

```bash
git clone https://github.com/igor-kortchemski/permutation-records-lean.git
cd permutation-records-lean
lake exe cache get
lake build --wfail PermutationRecords Solution
lake build Challenge
```

Do not run `lake update`. To compare the Challenge with the Solution, run
`python3 -I scripts/local_compare.py ../compare-out` from the clone. The output folder must lie
outside the checkout and be new or empty. The script builds both, checks that the declarations of
[comparator.json](comparator.json) match and use only the permitted axioms, and replays the
Solution in `leanchecker` and NanoDa. It runs without the Linux sandbox of `lake comparator` and
is not an official Palomar report. The [CI workflow](.github/workflows/lean_action_ci.yml) runs
the builds above and checks the axioms of the 19 theorems; it does not run Comparator. The
[Palomar workflow](.github/workflows/palomar.yml) is a manual run of the official preflight.

Status of the checks before submission (December 2026). All Lean declarations are those of commit
`6f9fe84`; the later commits `e3add73`, `f570b4a`, `c73b073`, `230f216` and this one change
documentation only (this one also a docstring in `Defs.lean` and `Challenge.lean`; the code with
comments removed is identical, and the recorded types of the 50 frozen declarations are unchanged).
- On the development sources and again in a fresh clone of `6f9fe84`: the strict build, the axiom
  check of the 19 declarations and the local Comparator run (statement comparison, axiom check,
  `leanchecker` and NanoDa replay) passed.
- The CI workflow (strict build, Challenge, axioms of the 19 declarations) passed on `e3add73`,
  `f570b4a`, `c73b073` and `230f216`.
- The official Palomar full preflight (pipeline `e54accd4`, profile `palomar-standard-v1`) passed on
  `f570b4a` (tag `v1.0.0`), `c73b073` (tag `v1.0.1`) and `230f216` (tag `v1.0.2`): Comparator,
  Lean's kernel, con-ron and NanoDa accepted the Solution.
  This is the submitter's preflight; Palomar's own verification of the submitted commit is recorded
  by Palomar.

## How it was made

The formalization was produced with AI coding agents under the direction of Igor Kortchemski, with a
coordinating agent. The statements were drafted and frozen before the proofs; they were audited by
independent agents against the source, read back blind, and approved by the author. The proofs of the main and corrected
results were re-audited by agents of another model family than their authors, and every proof was
kernel-checked against the frozen statements. No human line-by-line review is claimed.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not
cover the paper, which is not redistributed here. Author and maintainer of the formalization:
Igor Kortchemski. To cite the mathematics, cite the paper; to cite this formalization, see
[CITATION.cff](CITATION.cff) and give the commit used. Report problems or propose changes through
the [issue tracker](https://github.com/igor-kortchemski/permutation-records-lean/issues)
or a pull request, keeping the pinned versions and the statements unchanged.
