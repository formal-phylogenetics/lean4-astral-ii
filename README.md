# ASTRAL-II (Mirarab, Warnow 2015), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-astral-ii/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-astral-ii/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Siavash Mirarab and Tandy Warnow (2015), "ASTRAL-II:
coalescent-based species tree estimation with many hundreds of taxa and thousands of genes",
Bioinformatics 31(12), i44-i52 (ISMB/ECCB 2015),
[doi:10.1093/bioinformatics/btv234](https://doi.org/10.1093/bioinformatics/btv234), with its
Supplementary Material. ASTRAL estimates a species tree from gene trees: a dynamic program finds the
binary tree, with bipartitions from a set `X`, that shares the most quartet trees with the gene trees.
ASTRAL-II computes the weights of the dynamic program faster (Algorithm 1, Theorem 2: `O(nk|X|²)`
against `O(n²k|X|²)`), enlarges `X` by heuristics (Section 3.2), handles gene trees with polytomies
(Section 3.3), and stays statistically consistent under the multispecies coalescent (Theorems 1
and 3).

Every mathematical claim of the paper and of its supplement is formalized, and proved or, for the
claims that the audit finds wrong (E1, E3, E5), refuted. The proofs follow the paper's own
arguments, except the bound on the running time with polytomies, whose paper's argument goes through
a worst case that is not one (E5). The results of ASTRAL-I (Mirarab et al. 2014) that the proofs use
come from [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which formalizes that
paper; the two steps of its proof of consistency are proved here, by its argument, for every species
tree whose unrooted tree is binary, with the four-taxon probabilities of Allman, Degnan, Rhodes 2011
from [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011). The paper belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in the
collection rooted at [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Section 2: the WQ score, tripartitions, Eqs. (1) and (2), the score from the nodes, the dynamic program | Proved; the description of Eq. (1) refuted (E1) |
| Theorem 1: consistency with any `X` containing the bipartitions of the gene trees | Proved for every species tree whose unrooted tree is binary, exactly those for which it holds (E2) |
| Section 3.1: Algorithm 1, Theorem 2, the factor `n` | Proved, the running times as counts of the operations of the search over a given `X` |
| Section 3.2: the similarity, Algorithm 2, greedy consensus, UPGMA, resolving polytomies, Algorithm 3 | Proved; Algorithm 2 does not compute the similarity (E3) |
| Section 3.3 and Fig. S14b: gene trees with polytomies, Eq. (3), the running time | Proved; the worst case is the star tree (E5) |
| Theorem 3: ASTRAL-II is statistically consistent | Proved, for every species tree whose unrooted tree is binary (E2) |
| Sections 4 to 7: experiments | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/AstralII/Challenge.lean`](palomar/AstralII/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 ✓ | [`AstralII.theorem1`](AstralII/Background/Theorem1.lean#L57) | Under the multispecies coalescent on a species tree whose unrooted tree is binary, ASTRAL with any sets of bipartitions `X ⊇ X₀` (those of the gene trees) returns the unrooted species tree with probability tending to 1. |
| Algorithm 1 ✓ | [`AstralII.alg1`](AstralII/Method/Weight.lean#L241), [`AstralII.alg1_sum`](AstralII/Method/Weight.lean#L321), [`AstralII.alg1_sum_weight`](AstralII/Method/Weight.lean#L329) | WEIGHT, a post-order traversal with a stack, computes each gene tree's term of Eq. (2), however the gene tree is rooted; summed over the gene trees, `w` of Eq. (2), the weight of the tripartition. |
| Theorem 2 ✓ | [`AstralII.theorem2`](AstralII/Method/RunningTime.lean#L97) | ASTRAL-II's search over a given set `X` takes at most `24 n k \|X\|²` operations, for `k ≥ 1` gene trees on `n` taxa. |
| Section 1 | [`AstralII.intro_factor`](AstralII/Method/RunningTime.lean#L135) | ASTRAL-I's weights cost `n(n - 2)` per tripartition and gene tree, ASTRAL-II's `2n - 1`. |
| Section 3.3 ✓ | [`AstralII.poly_intact`](AstralII/Method/Polytomies.lean#L506) | For gene trees with polytomies, Eq. (3) at their nodes gives the weights of the tripartitions. |
| Section 3.3 | [`AstralII.poly_time`](AstralII/Method/Polytomies.lean#L728), [`AstralII.poly_worst_strict`](AstralII/Method/Polytomies.lean#L811) | With polytomies, at most `24 n³ k \|X\|²` operations; the star tree is the only worst case. |
| Theorem 3 ✓ | [`AstralII.theorem3`](AstralII/Method/Consistency.lean#L57) | ASTRAL-II is statistically consistent, whatever bipartitions its heuristics add. |
| Section 3.2.1 | [`AstralII.alg2`](AstralII/Method/Similarity.lean#L387), [`AstralII.alg2_counterexample`](AstralII/Method/Similarity.lean#L462) | What Algorithm 2 computes, and a gene tree on which it gives a similarity of `0` for a pair whose similarity is `1`. |

The Challenge also compares [`AstralIIChallenge.exists_isMSCSample`](palomar/AstralII/Challenge.lean#L618) (independent gene trees under the
multispecies coalescent exist), [`AstralIIChallenge.weight_example`](palomar/AstralII/Challenge.lean#L626) (Algorithm 1 on the tree
`((a,b),(c,d))` and the tripartition `({a,b}|{c}|{d})` gives `1`) and
[`AstralIIChallenge.pectinate_example`](palomar/AstralII/Challenge.lean#L632) (the example of Table S3), which tie the Challenge's definitions
to known values.

## What the audit found

| | Finding |
| --- | --- |
| E3 | Algorithm 2 as printed does not compute the similarity of Section 3.2.1: on gene trees "rooted arbitrarily" it counts only the quartet trees whose other two taxa lie outside the subtree of the pair's least common ancestor, so it depends on the rooting and can give `0` for a similarity of `1`. ASTRAL's code had fixed this (version 4.6.3) before the paper; Theorem 3 holds for any similarity. |
| E1 | Eq. (1) is not "the number of quartets shared by `T` and `T'`" (as in ASTRAL-I's supplement); the formula, and the weights it gives, are right. |
| E2 | Theorems 1 and 3 need a species tree whose unrooted tree is binary: ASTRAL returns only binary trees. They hold for all such species trees, including those whose root has three children. |
| E5 | An imprecision: the worst case with polytomies is the star tree, not a polytomy of degree `n/2`; the bound `O(n³k\|X\|²)` holds. |
| E4, E6 | Algorithm 3 uses the first nine samples where the text says ten; typos. |

The full list is in [REPORT.md](docs/AstralII/REPORT.md). Every formal proof follows the paper's
argument except the running time with polytomies, whose paper's step goes through the worst case that
E5 refutes; the route check records the uses of results that the paper leaves implicit
([REPORT.md](docs/AstralII/REPORT.md), Section 7).

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only
  on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists the results of ASTRAL-I that each result
  uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's proof cites ([`docs/AstralII/paper_routes.tsv`](docs/AstralII/paper_routes.tsv), written
  from the text, since the paper has no TeX source).
- Comparator accepts the Solution under the Lean and NanoDa kernels.
- AI agents reviewed the statements against the paper before the proofs, and the proofs against the
  paper's arguments afterwards. No person has reviewed the formalization yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Finite sets, lists, probability |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | Trees as split families and hierarchies, rooted gene trees, quartet trees, the multispecies coalescent, ASTRAL's recursion and backtracking |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) | The hub's library of species tree estimation |
| [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) | ASTRAL-I (Mirarab et al. 2014): MQSST, Lemma 1, `QI` and the weights, Theorems 1 and 2 |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011) | Allman, Degnan, Rhodes 2011: the probabilities of the unrooted gene trees on four taxa, for every species tree whose unrooted tree on them is resolved |
| [lean4-phylo-astral](https://github.com/formal-phylogenetics/lean4-phylo-astral) | Through lean4-astral: the library of ASTRAL and the methods built on it, whose dominance of a tree's quartet trees ends lean4-astral's proof of Theorem 2 |
| [lean4-complexity](https://github.com/vltanh/lean4-complexity) | Through lean4-astral: Cyclic Ordering is NP-complete |

## Palomar

[`palomar/AstralII/`](palomar/AstralII) holds the submission: [`Challenge.lean`](palomar/AstralII/Challenge.lean) (the statements, in Mathlib's vocabulary,
with the definitions copied from [`AstralII/Defs.lean`](AstralII/Defs.lean)), [`Solution.lean`](palomar/AstralII/Solution.lean) (their proofs, from the
library, through [`AstralII/Bridge.lean`](AstralII/Bridge.lean)) and [`comparator.json`](palomar/AstralII/comparator.json). To compare them:

```sh
lake env lake comparator --config=palomar/AstralII/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloSpeciesTree PhyloAstral Astral Allman2011 Complexity
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/AstralII/paper_routes.tsv --accept docs/AstralII/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The audit reads every module of the required libraries:
build them first.

## Layout

| Path | Holds |
| --- | --- |
| [`AstralII/Background/`](AstralII/Background) | Section 2: the WQ score, tripartitions, Eqs. (1) and (2), the score from the nodes, the dynamic program, Theorem 1 |
| [`AstralII/Method/`](AstralII/Method) | Section 3: Algorithm 1 and Theorem 2, the similarity and Algorithm 2, the heuristics and Algorithm 3, polytomies, Theorem 3 |
| [`AstralII/Trees.lean`](AstralII/Trees.lean) | Facts about trees that the proofs use: the nodes of binary trees, the star tree |
| [`AstralII/External/`](AstralII/External) | The results of ASTRAL-I that the paper uses, proved from lean4-astral ([README](AstralII/External/Mirarab2014/README.md)), and the four-taxon probabilities of Allman, Degnan, Rhodes 2011, from lean4-allman2011 ([README](AstralII/External/Allman2011/README.md)) |
| [`AstralII/Defs.lean`](AstralII/Defs.lean), [`AstralII/Bridge.lean`](AstralII/Bridge.lean) | The Challenge's definitions in Mathlib's vocabulary, and their agreement with the library's |
| [`palomar/AstralII/`](palomar/AstralII) | The Palomar submission |
| [`docs/AstralII/`](docs/AstralII) | The audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | The audit, the route check, the documentation checks |

## Related work and credits

- ASTRAL-III (Zhang, Rabiee, Sayyari, Mirarab 2018) bounds the search space to `O(nk)` bipartitions,
  scores a polytomy in time linear in its degree, and runs in `O(D(nk)^1.726)`, with Kane and Tao's
  bound on the number of tripartitions. The paper's place in the literature, and what could come
  next: [REPORT.md](docs/AstralII/REPORT.md), Sections 10 and 11.
- Formalizations: [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) formalizes
  ASTRAL-I, and this repository requires it;
  [lean4phylo](https://github.com/chaoszhang/lean4phylo), independent, proves in Lean 4 that the
  maximizers of the unconstrained quartet score are consistent for binary species trees, given
  four-taxon dominance as a hypothesis ([REPORT.md](docs/AstralII/REPORT.md), Section 10).
- The formalization was written by AI agents (Claude Opus 5.5, in Claude Code), at the request of
  The-Anh Vu-Le, following the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) procedure; no person has
  reviewed the proofs yet. How it was made: [CREDITS.md](docs/AstralII/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
