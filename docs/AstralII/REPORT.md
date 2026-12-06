# Audit of the paper and the formalization

Paper: S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds
of taxa and thousands of genes*, Bioinformatics 31(12) (2015) i44-i52 (ISMB/ECCB 2015),
[doi:10.1093/bioinformatics/btv234](https://doi.org/10.1093/bioinformatics/btv234), with its
Supplementary Material. The paper has no public TeX source: the audit was made against the published
text (the PDF, and the PubMed Central XML for the formulas) and the supplement's PDF. Section, theorem,
algorithm and equation numbers are the paper's; Fig. S14 and Table S3 are the supplement's. No later
version or erratum of the paper was found.

Status of the formalization:

- Every mathematical claim of the paper and of its supplement is stated and proved:
  - Section 2, which recalls ASTRAL-I: the weighted quartet (WQ) score, tripartitions and the quartet
    trees of a node, Eqs. (1) and (2), the score from the nodes, the dynamic program, and Theorem 1;
  - Section 3.1: Algorithm 1, its stack invariant and its value, its number of steps, Theorem 2 and
    the comparison with ASTRAL-I's running time;
  - Section 3.2: the similarity, Algorithm 2, the greedy consensus, UPGMA, the resolution of a
    polytomy according to a tree on a sample, pectinate trees, and the trees that Algorithm 3 and
    Section 3.2.3 add to the search space;
  - Section 3.3 and Fig. S14b: the nodes to which resolved and unresolved quartets map, Eq. (3), the
    weights from gene trees with polytomies, and the running time;
  - Section 3.4: Theorem 3; and the remark of Section 5.1.2 on the search space.
- The results of ASTRAL-I (Mirarab et al. 2014) that the proofs use are proved in
  [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which this repository
  requires at commit `c111153`; they are restated in
  [`AstralII/External/Mirarab2014`](../../AstralII/External/Mirarab2014/README.md) and proved there
  from its theorems (Section 2). Nothing is assumed.
- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of
  the library depends only on `propext`, `Classical.choice` and `Quot.sound`, and lists what each
  result uses (Section 8).
- The main results are restated in Mathlib's vocabulary in
  [`palomar/AstralII/Challenge.lean`](../../palomar/AstralII/Challenge.lean) and proved in
  [`palomar/AstralII/Solution.lean`](../../palomar/AstralII/Solution.lean); Comparator accepts the
  Solution under the Lean and NanoDa kernels.
- Statements: Theorems 1 and 3 hold for a binary species tree only, and the formalization assumes a
  binary rooted species tree (E2). The description of Eq. (1) (E1), the claim that Algorithm 2
  computes the similarity (E3) and the worst case of Section 3.3 (E5) are refuted in Lean; the
  formulas, the algorithm's actual value and the running time are proved.
- Every formal proof follows the paper's argument. The route check records one use of a fact that
  the paper leaves implicit (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: Eq. (1) is not "the number of quartets shared by `T` and `T'`" (inherited from ASTRAL-I's supplement). E3: Algorithm 2 does not compute the similarity it is meant to compute, and depends on the rooting of the gene trees. E5: the worst case of Section 3.3 is not "a polytomy with `d = n/2`" but the star tree; the bound `O(n³k\|X\|²)` holds. |
| Missing hypotheses | E2: Theorems 1 and 3 need a binary species tree. Theorem 2 needs at least one gene tree (Section 4). |
| Inconsistencies | E4: Algorithm 3 builds pectinate trees from the first nine random samples, Section 3.2.2 says the first ten. |
| Typos | E6: "similarly" for "similarity"; "frequency above a given threshold" for "at least"; Table S3's description of `sortBy` exchanges its arguments. |
| Use of cited results | ASTRAL-I's consistency proof, formula, recursion and running time are used correctly (Section 2). |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

Every result below is ASTRAL-I's (S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson,
T. Warnow, *ASTRAL: genome-scale coalescent-based species tree estimation*, Bioinformatics 30(17)
(2014) i541-i548). lean4-astral formalizes that paper by its own arguments; each statement in
`External/` is proved by the lean4-astral theorem named in the last column.

| Result | Where the paper uses it | Theorem in `External/` | Argument |
| --- | --- | --- | --- |
| Supplement, Lemma 1: a quartet tree induced by an unrooted tree maps to exactly two of its nodes | the score from the nodes; Section 3.3 | `External.Mirarab2014.lemma1` | `Astral.lemma1` |
| Section 2: the quartet trees of a node number `F(a, b, c) = abc(a + b + c - 3)/2` | Section 2, `F` | `External.Mirarab2014.two_mul_F` | `Astral.two_mul_F` |
| Supplement: what `QI` counts, and a counterexample to its description | Eq. (1) | `External.Mirarab2014.qi_eq_card`, `External.Mirarab2014.qi_ne_card_anchoredAt_both` | `Astral.qi_eq_card`, `Astral.qi_ne_card_anchoredAt_both` |
| Supplement: the weight `W(N) = Σ_g Σ_M QI(N, M)` for binary gene trees | Eq. (2); Algorithm 1 | `External.Mirarab2014.supp_W` | `Astral.supp_W` |
| Section 2: what the recursion computes | `V(A)` | `External.Mirarab2014.astralValue_eq_sup_nodeCount` | `Astral.astralValue_eq_sup_nodeCount` |
| Theorem 1: ASTRAL solves MQSST | Theorem 1; Section 3.3 | `External.Mirarab2014.theorem1` | `Astral.theorem1` |
| Supplement, Theorem 1 and Theorem 1's running time | the running times | `External.Mirarab2014.supp_theorem1`, `External.Mirarab2014.theorem1_time` | `Astral.supp_theorem1`, `Astral.theorem1_time` |
| Theorem 2: consistency in default mode, and the two steps of its proof | Theorem 1 | `External.Mirarab2014.theorem2_default`, `External.Mirarab2014.unique_max`, `External.Mirarab2014.gene_tree_eq` | `Astral.theorem2_default`, `Astral.unique_max`, `Astral.gene_tree_eq` |

Theorem 1 of ASTRAL-II uses more than the statement of ASTRAL-I's Theorem 2: its proof, rerun with a
larger set of bipartitions. The formal proof takes the two steps of that proof from lean4-astral and
reruns the rest (Section 7).

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A rooted gene tree whose leaves are the taxa, each once, is a binary hierarchy, and its unrooted tree is binary | Algorithm 1, Theorem 2 | `GeneTree.isBinaryHierarchy_clusters`, `GeneTree.isBinaryTree_unroot` |
| The nodes of the unrooted tree of a binary rooted tree are its clusters other than the root with two taxa or more; a binary tree on `n ≥ 2` taxa has `n - 2` nodes | Algorithm 1, the factor `n` | `vertices_unroot_eq_image`, `injOn_insert_compl`, `card_vertices_of_isBinaryTree` |
| A binary tree on `n` taxa induces one quartet tree on each set of four taxa | the multiset of `k · C(n, 4)` quartet trees | `card_displays_eq_choose`, from `Phylogenetics.IsBinaryTree.exists_displays` and `Phylogenetics.IsUnrootedTree.displays_unique` |
| Four taxa that a tree does not resolve have a unique centre | Section 3.3 | `Phylogenetics.existsUnique_center` |
| Pairwise compatible splits, with the trivial ones, form a tree | Section 3.2 | `Phylogenetics.isUnrootedTree_iff` |
| Under the multispecies coalescent, gene trees are binary almost surely | Theorem 3 | `msc_binary`, from `Astral.ae_isBinaryHierarchy` |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| ASTRAL-I's proof of consistency in default mode | Theorem 1 | Correct: the proof uses only that `X` contains the bipartitions of the gene trees, given a binary species tree (E2). |
| ASTRAL-I's formula for `QI` and the weights | Eqs. (1), (2) | The formulas are correct; their description is not (E1). |
| ASTRAL-I's recursion and the score from the nodes | Section 2 | Correct. |
| ASTRAL-I's running time | Abstract, Section 3.1 | Correct. |

The other citations give context and are not used in proofs: the coalescent and incomplete lineage
sorting (Rannala and Yang 2003, Maddison 1997, Degnan and Rosenberg 2009, Edwards 2009), concatenation
(Roch and Steel 2014, Kubatko and Degnan 2007), the methods compared (MP-EST, NJst, *BEAST,
FastTree, RAxML, Bayzid et al. 2014, Zimmermann et al. 2014), the robustness of summary methods to
gene tree estimation error (Roch and Warnow 2015), and the simulation and biological datasets.

## 3. Errors and gaps in the paper

### E1. Section 2, Eq. (1): "The number of quartets shared by `T` and `T'` is as follows"

Section 2 says that Mirarab et al. (2014a) "presented a formula for calculating the number of shared
induced quartet trees between two given tripartitions", and gives Eq. (1),
`QI(T, T') = Σ_{(a,b,c) ∈ G₃} F(C_{1a}, C_{2b}, C_{3c})`, as "the number of quartets shared by `T` and
`T'`". It is not. The tree `ab|cd` has the nodes `T = ({a, b}|{c}|{d})` and `T' = ({a}|{b}|{c, d})`;
both define its quartet tree `ab|cd` (any tree with either node induces it), and Eq. (1) gives `0`
(`eq1_not_shared`, from lean4-astral's counterexample to the same description in ASTRAL-I's
supplement). What Eq. (1) counts is the quartet trees associated with both tripartitions with the same
cherry inside a part of each (`eq1_count`). This is what Eq. (2) needs: with it, `w(T)` counts each
quartet tree of each binary gene tree once (`eq2`), and the score is half the sum of `w` over the nodes
of the species tree (`wq_half`, `wq_half_score`). The description is wrong; the formula and the
algorithm are right.

### E2. Theorem 1 (Section 2) and Theorem 3 (Section 3.4): a binary species tree

Neither theorem names the species tree's shape. ASTRAL returns binary trees only
(`returns_isBinaryTree`): a species tree whose unrooted tree is not binary is never returned, so the
probability of returning it is `0`, and both theorems fail for it. ASTRAL-I's Theorem 2 needs the
same hypothesis (lean4-astral, its E6). The formalization assumes a binary rooted
species tree, as lean4-astral's Theorem 2 does: this also leaves out rooted species trees whose root
has three children and whose unrooted tree is binary, for which both theorems still hold but are not
proved here (Section 6).

### E3. Section 3.2.1 and Algorithm 2: the similarity matrix

"We define the similarly between a pair of taxa as the number of quartet trees induced by gene trees
where the pair appear on the same side of the quartet. We compute a similarity matrix by traversing
all nodes of input gene trees, rooted arbitrarily (Algorithm 2). For each node `u`, we look at all
pairs of leaves chosen each from one of the children of `u`. For each such pair, we add `C(y, 2)` to
their similarity score, where `y` is the number of leaves outside the subtree below `u`."

Algorithm 2 adds, for the pair `l, r`, the number of pairs of taxa outside the subtree of their least
common ancestor in the rooted gene tree (`alg2`): it counts only the quartet trees `lr|xy` whose taxa
`x` and `y` lie outside that subtree, and misses those with `x` and `y` below it, on the side of the
root's edge. So its value depends on the rooting and is at most the similarity (`alg2_le`). On the
caterpillar `((a,b),c,(d,e))`, the similarity of `a` and `c` is `1` (the quartet tree `ac|de`);
rooted on the pendant edge of `a`, Algorithm 2 gives `S[a, c] = 0`, and rooted on the edge between `c`
and `(d, e)`, it gives `1` (`alg2_counterexample`). The claims about the algorithm itself hold: each
pair of leaves is processed at exactly one node (`alg2_once`), and a gene tree makes `C(n, 2)` updates
(`alg2_time`).

The similarity matrix feeds only heuristics that add bipartitions to the search space. Theorem 3 holds
for any similarity matrix (`theorem3`), so the finding does not affect it.

### E4. Section 3.2.2 and Algorithm 3: the number of samples resolved by pectinate trees

Section 3.2.2: "for the two first greedy threshold values and the first 10 random subsamples, we also
use a third strategy". In Algorithm 3, `c ← 0`, and the loop runs `c ← c + 1` before it tests
`if t ≤ LTH and c < MIT` with `MIT = 10`: the pectinate trees come from the samples with
`c = 1, …, 9`, the first nine. The thresholds agree (`t ≤ LTH = 1/100` holds for the first two values
of `THS`). The formalization's relation `Alg3Tree` does not bound the number of samples, so it covers
both readings.

### E5. Section 3.3: "the worst case is when all gene trees have a polytomy with `d = n/2`"

"In the presence of polytomies, the running time analysis can change because analyzing each polytomy
requires time cubic in its degree and the degree can increase with `n`. It is not hard to see that the
worst case is when all gene trees have a polytomy with `d = n/2`; in this case, the running time is
`O(n³k|X|²)`."

The cost of Eq. (3) at a node of degree `d` is its `d(d - 1)(d - 2)` terms (`card_orderings`). The
worst case is the star tree, with its single polytomy of degree `n`: every gene tree costs at most
`n + n(n - 1)(n - 2)` per tripartition (`poly_time`), the star tree attains it (`poly_worst`), and every
other gene tree costs strictly less (`poly_worst_strict`), including one with a polytomy of degree
`n/2`. The order is right: a polytomy of degree `n/2` already costs order `n³` (`poly_worst`), and the
running time is `O(n³k|X|²)` for all gene trees (`poly_time`, at most `24 n³ k |X|²`).

### E6. Typos

- Section 3.2.1: "We define the similarly between a pair of taxa": "similarity".
- Section 3.2.2: the greedy consensus "ends when no remaining bipartition has frequency above a given
  threshold"; Algorithm 3's caption includes "only branches with frequency `≥ t`" and Table S3 "discards
  those with frequency below `t`": the threshold is inclusive.
- Table S3: "`sortBy(S, s, sample)`: Sorts a list of taxa `s` based on their decreasing similarity to
  `sample`": the roles of `s` and `sample` are exchanged; Algorithm 3 and Section 3.2.2 sort the sample
  by similarity to the taxon `s`.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorems 1 and 3 | a binary species tree (E2) | any species tree whose unrooted tree is not binary: ASTRAL never returns it (`returns_isBinaryTree`) | a binary rooted species tree, `σ.IsBinary` |
| Theorem 2, the abstract | at least one gene tree | with no gene tree, computing the tripartitions still takes about `n\|X\|²` operations, more than `nk\|X\|² = 0` | `1 ≤ k` in `theorem2` and `abs_time`, as in lean4-astral's Theorem 1 |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| The score from the nodes (`wq-half`) | a binary species tree | `wq_half` holds for every unrooted tree |
| The quartet trees of a node (`node-quartets`) | a binary tree | `node_quartets` holds for every tree with that node |
| Algorithm 1 (`alg1`) | that `X\|Y\|Z` partitions the taxa | `alg1` holds for any three sets; `alg1_sum` needs only that they are disjoint |
| Eqs. (1) to (3), `poly_intact` | that the parts of the tripartition cover the taxa | the statements ask for three pairwise disjoint sets |
| The number of updates of Algorithm 2 | distinct leaf labels | the paper's argument (`alg2_time`) uses them; the count holds without them (`alg2_time_induction`) |

## 6. How the formalization reads the paper

- **Trees.** An unrooted tree is the set of the sides of its splits, pendant edges included; a rooted
  tree is the set of its clusters (a hierarchy). A node of degree at least three is the partition of
  the taxa that it induces (`Astral.vertices`); a tripartition is a node with three parts. The gene
  trees are a list `Fin k → Finset (Finset X)`, so topologies may repeat. Algorithm 1 traverses a
  rooted binary gene tree, a `Phylogenetics.GeneTree`; rooting the unrooted gene tree "arbitrarily" is
  any gene tree with that unrooted tree, and the statements hold for each.
- **Algorithm 1.** The stack is a list; the first count pulled is the right child's, the second the
  left child's. Its matrix `C` has the gene tree's parts as rows and `X, Y, Z` as columns, the transpose
  of Eq. (1)'s; `QI` is the same for both (`QI1_transpose`).
- **ASTRAL-II's output.** It is ASTRAL's output (`Astral.Returns`) on its set `X`: the dynamic program
  over the clusters `X'` with the weights of the tripartitions, which Algorithm 1 and Eq. (3) compute
  for every gene tree (`alg1_sum`, `poly_intact`).
- **Statistical consistency.** The gene trees are an independent sequence with the law of the
  multispecies coalescent on the species tree (lean4-astral's `Astral.IsMSCSample`); consistency means
  that the probability that the method returns the unrooted species tree, whatever its rule for
  breaking ties, tends to one. The set `X` may depend on the sample and on any other randomness (a
  family `𝒳 k ω`); Theorem 1 asks that it contain `X₀` and consist of bipartitions almost surely.
- **The species tree.** It is a binary rooted species tree, as in lean4-astral (E2).
- **The heuristics.** They are random and break ties arbitrarily, so each is a relation that holds of
  every result some run can give: the greedy consensus (`IsGreedyConsensus`, with any sorted order of
  the bipartitions and any binary resolution when its polytomies are "randomly resolved"), UPGMA
  (`UpgmaRun`, any pair of highest similarity), samples of a polytomy (`IsSample`), `sortBy`
  (`IsSortedBy`, in which the reference taxon may stand anywhere: the paper does not place it), and
  the trees that Algorithm 3 and Sections 3.2.1 and 3.2.3 add (`Alg3Tree`, `AddedTree`). A set that
  ASTRAL-II can search (`IsSearchSpace`) contains the bipartitions of the gene trees, and its other
  bipartitions come from such trees; Theorem 3 holds for every such set. The counters of Algorithm 3
  (`MIT`, `RWD`, `FRQ`) decide how many samples a run draws, not which trees it can build.
- **Section 3.2.3.** The paper says only "we use the two resolved greedy consensus trees to infer a
  resolution of the polytomy". The formalization reads it as the resolution of the polytomy according
  to the resolved consensus restricted to a sample of the polytomy, with any binary resolution of the
  consensus (UPGMA's among them).
- **The similarity.** The paper's similarity is formalized without the normalization that it mentions
  and does not show; the heuristics take any matrix.
- **Running times.** As in lean4-astral, a running time is a count of the operations that the paper
  charges, read from what each step enumerates; there is no machine model. ASTRAL-II keeps ASTRAL-I's
  steps that compute the tripartitions and run the dynamic program, and charges Algorithm 1 one
  operation per step of the traversal of each gene tree for each tripartition. As in the paper's
  argument, the counts are those of the search over a given set `X`: the heuristics that build `X` are
  not counted. With polytomies, the paper does not spell out the extension of Algorithm 1; its cost is
  counted as the terms of Eq. (3) at each node, `d(d - 1)(d - 2)` at a node of degree `d`, and one per
  taxon (`polyTreeOperations`).
- **"Maps to a node".** For a set of four taxa, it lies in at least three parts of the node
  (`MapsTo`): for a resolved quartet tree this is ASTRAL-I's "maps" (`poly_two_nodes`).
- **Fig. S14a, "conversely any given tripartition defines a node".** Read both ways: three sides of a
  tree that partition the taxa form one of its nodes (`tripartition`), and every partition of the taxa
  into three nonempty parts is a node of some binary tree (`tripartition_exists`).

## 7. Departures from the paper's proofs

Every formal proof follows the paper's argument. Theorem 1's proof is ASTRAL-I's proof of consistency
in default mode, as lean4-astral formalizes it, with `X` in place of the bipartitions of the gene
trees: the paper's own argument. The route check
([`route_differences.tsv`](route_differences.tsv)) records one use of a fact that the paper leaves
implicit:

| Result | The paper's argument | The formalization's | Why |
| --- | --- | --- | --- |
| Theorem 3 | the gene trees are binary, and `X` contains their bipartitions, so Theorem 1 applies | the same, with Theorem 1's condition that `X` consist of bipartitions, which the trees that the heuristics add give (`addedTree_isUnrootedTree`) | the paper takes for granted that its heuristics add bipartitions of the taxa |

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean). Every result depends only on `propext`,
`Classical.choice` and `Quot.sound`.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| The multiset of quartet trees | `wq_multiset` | none |
| The WQ score | `score_eq_sum_card` | none |
| Nodes and tripartitions | `tripartition`, `tripartition_exists` | none |
| The quartet trees of a node | `node_quartets` | `External.Mirarab2014.two_mul_F` |
| Eq. (1), what it counts, the counterexample | `eq1`, `eq1_count`, `eq1_not_shared` | `External.Mirarab2014.qi_eq_card`, `External.Mirarab2014.qi_ne_card_anchoredAt_both` |
| `F` | `F_closed_form` | `External.Mirarab2014.two_mul_F` |
| Eq. (2) | `eq2` | `External.Mirarab2014.supp_W` |
| The score from the nodes | `wq_half`, `wq_half_score` | `External.Mirarab2014.lemma1`, `External.Mirarab2014.supp_W` |
| `X'`, the recursion, `V(A)`, the bipartitions of the tree | `mem_sides_iff`, `dp_recursion`, `dp`, `dp_restricted` | `External.Mirarab2014.astralValue_eq_sup_nodeCount` |
| ASTRAL returns binary trees | `returns_isBinaryTree` | none |
| Theorem 1 | `theorem1` | `External.Mirarab2014.theorem1`, `External.Mirarab2014.unique_max`, `External.Mirarab2014.gene_tree_eq` |
| The number of tripartitions; ASTRAL-I's weights | `tripartitions_count`, `astral1_weight_time` | `External.Mirarab2014.supp_theorem1` |
| Algorithm 1 | `foldl_weightStep_postOrder`, `alg1`, `alg1_sum`, `length_postOrder` | `External.Mirarab2014.supp_W` |
| Theorem 2, the factor `n`, the abstract | `theorem2`, `intro_factor`, `abs_time` | `External.Mirarab2014.theorem1_time` |
| Algorithm 2 | `alg2_once`, `alg2_time`, `alg2`, `alg2_le`, `alg2_counterexample` | none |
| The heuristics | `greedy`, `greedy_resolved`, `upgma`, `resolve_compatible`, `resolveNode_isResolutionOf`, `resolveNode_restrict`, `pectinate_example`, `addedTree_isUnrootedTree` | none |
| Section 3.3 | `poly_two_nodes`, `poly_one_node`, `resolved_iff_two_nodes`, `poly_selection`, `eq3`, `qiNode_eq_sum_powersetCard`, `poly_intact`, `supp_S14b`, `supp_S14b_unresolved` | `External.Mirarab2014.lemma1` |
| Polytomies, ASTRAL-II solves MQSST | `poly_astral` | `External.Mirarab2014.lemma1`, `External.Mirarab2014.theorem1` |
| The running time with polytomies | `poly_time`, `poly_worst`, `poly_worst_strict` | none |
| Binary gene trees; Theorem 3; the search space | `msc_binary`, `theorem3`, `search_space` | `External.Mirarab2014.theorem1`, `External.Mirarab2014.unique_max`, `External.Mirarab2014.gene_tree_eq` |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py),
[`paper_routes.tsv`](paper_routes.tsv)) confirms that every proof uses the results that the paper's
proof cites, except the difference of Section 7.

## 9. Not formalized

- The experiments and their conclusions (Sections 4 to 7): accuracy, running times measured on
  simulated and biological data, and the comparisons with other methods.
- "ASTRAL solves a likely NP-hard problem" (Section 1): a hedge, not a claim. lean4-astral proves the
  problem NP-hard (`Astral.mqsst_npHard`, from Lafond and Scornavacca's reduction).
- "To solve the problem exactly, all ways of dividing a subset need to be considered (this is
  exponential)" (Section 2): a remark with no precise statement.
- The normalization of the similarity, which the paper mentions and does not show.
- The extension of Algorithm 1 to Eq. (3), which the paper calls straightforward and does not give: its
  value is Eq. (3) at each node (`poly_intact`), and its cost is counted from Eq. (3)'s terms
  (Section 6).

## 10. The paper in the literature

## 11. What's next
