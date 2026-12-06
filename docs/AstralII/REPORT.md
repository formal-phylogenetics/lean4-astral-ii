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
  [`AstralII/External/Mirarab2014`](../../AstralII/External/Mirarab2014) and proved there
  from its theorems (Section 2). Nothing is assumed.
- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of
  the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists what each
  result uses (Section 8).
- The main results are restated in Mathlib's vocabulary in
  [`palomar/AstralII/Challenge.lean`](../../palomar/AstralII/Challenge.lean) and proved in
  [`palomar/AstralII/Solution.lean`](../../palomar/AstralII/Solution.lean); Comparator accepts the
  Solution under the Lean and NanoDa kernels.
- Statements: Theorems 1 and 3 hold for a binary species tree only, and the formalization assumes a
  binary rooted species tree (E2). The description of Eq. (1) (E1), the claim that Algorithm 2
  computes the similarity (E3) and the worst case of Section 3.3 (E5) are refuted in Lean; the
  formulas, the algorithm's actual value and the running time are proved.
- Every formal proof follows the paper's argument but one: the running time with polytomies, whose
  paper's step goes through the worst case that E5 refutes (Section 7). The route check records two
  uses of results that the paper leaves implicit.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: Eq. (1) is not "the number of quartets shared by `T` and `T'`" (inherited from ASTRAL-I's supplement). E3: Algorithm 2 as printed does not compute the similarity it is meant to compute, and depends on the rooting of the gene trees; ASTRAL's code had fixed this before the paper. E5: the worst case of Section 3.3 is not "a polytomy with `d = n/2`" but the star tree; the bound `O(n³k\|X\|²)` holds. |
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
| Supplement, Lemma 1: a quartet tree induced by an unrooted tree maps to exactly two of its nodes | the score from the nodes; Section 3.3 | [`External.Mirarab2014.lemma1`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L35) | [`Astral.lemma1`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Tripartitions.lean#L167) |
| Section 2: the quartet trees of a node number `F(a, b, c) = abc(a + b + c - 3)/2` | Section 2, `F` | [`External.Mirarab2014.two_mul_F`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L54) | [`Astral.two_mul_F`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Tripartitions.lean#L310) |
| Supplement: what `QI` counts, and a counterexample to its description | Eq. (1) | [`External.Mirarab2014.qi_eq_card`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L61), [`External.Mirarab2014.qi_ne_card_anchoredAt_both`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L73) | [`Astral.qi_eq_card`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Weights.lean#L600), [`Astral.qi_ne_card_anchoredAt_both`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Weights.lean#L638) |
| Supplement: the weight `W(N) = Σ_g Σ_M QI(N, M)` for binary gene trees | Eq. (2); Algorithm 1 | [`External.Mirarab2014.supp_W`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L82) | [`Astral.supp_W`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Weights.lean#L749) |
| Section 2: what the recursion computes | `V(A)` | [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](../../AstralII/External/Mirarab2014/Theorems.lean#L36) | [`Astral.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Recursion.lean#L655) |
| Theorem 1: ASTRAL solves MQSST | Theorem 1; Section 3.3 | [`External.Mirarab2014.theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L57) | [`Astral.theorem1`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem1.lean#L38) |
| Supplement, Theorem 1 and Theorem 1's running time | the running times | [`External.Mirarab2014.supp_theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L66), [`External.Mirarab2014.theorem1_time`](../../AstralII/External/Mirarab2014/Theorems.lean#L77) | [`Astral.supp_theorem1`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/RunningTime.lean#L158), [`Astral.theorem1_time`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/RunningTime.lean#L277) |
| Theorem 2: consistency in default mode, and the two steps of its proof | Theorem 1 | [`External.Mirarab2014.theorem2_default`](../../AstralII/External/Mirarab2014/Theorems.lean#L110), [`External.Mirarab2014.unique_max`](../../AstralII/External/Mirarab2014/Theorems.lean#L85), [`External.Mirarab2014.gene_tree_eq`](../../AstralII/External/Mirarab2014/Theorems.lean#L98) | [`Astral.theorem2_default`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem2.lean#L356), [`Astral.unique_max`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem2.lean#L297), [`Astral.gene_tree_eq`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem2.lean#L316) |

Theorem 1 of ASTRAL-II uses more than the statement of ASTRAL-I's Theorem 2: its proof, rerun with a
larger set of bipartitions. The formal proof takes the two steps of that proof from lean4-astral and
reruns the rest (Section 7).

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A rooted gene tree whose leaves are the taxa, each once, is a binary hierarchy, and its unrooted tree is binary | Algorithm 1, Theorem 2 | [`GeneTree.isBinaryHierarchy_clusters`](../../AstralII/Trees.lean#L129), [`GeneTree.isBinaryTree_unroot`](../../AstralII/Trees.lean#L139) |
| The nodes of the unrooted tree of a binary rooted tree are its clusters other than the root with two taxa or more; a binary tree on `n ≥ 2` taxa has `n - 2` nodes | Algorithm 1, the factor `n` | [`vertices_unroot_eq_image`](../../AstralII/Trees.lean#L147), [`injOn_insert_compl`](../../AstralII/Trees.lean#L161), [`card_vertices_of_isBinaryTree`](../../AstralII/Trees.lean#L193) |
| A binary tree on `n` taxa induces one quartet tree on each set of four taxa | the multiset of `k · C(n, 4)` quartet trees | [`card_displays_eq_choose`](../../AstralII/Background/Tripartitions.lean#L55), from [`Phylogenetics.IsBinaryTree.exists_displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Splits.lean#L578) and [`Phylogenetics.IsUnrootedTree.displays_unique`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Splits.lean#L528) |
| Four taxa that a tree does not resolve have a unique centre | Section 3.3 | [`Phylogenetics.existsUnique_center`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Splits.lean#L914) |
| Pairwise compatible splits, with the trivial ones, form a tree | Section 3.2 | [`Phylogenetics.isUnrootedTree_iff`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Splits.lean#L169) |
| Under the multispecies coalescent, gene trees are binary almost surely | Theorem 3 | [`msc_binary`](../../AstralII/Method/Consistency.lean#L47), from [`Astral.ae_isBinaryHierarchy`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem2.lean#L256) |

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
([`eq1_not_shared`](../../AstralII/Background/Tripartitions.lean#L320), from lean4-astral's counterexample to the same description in ASTRAL-I's
supplement). What Eq. (1) counts is the quartet trees associated with both tripartitions with the same
cherry inside a part of each ([`eq1_count`](../../AstralII/Background/Tripartitions.lean#L307)). This is what Eq. (2) needs: with it, `w(T)` counts each
quartet tree of each binary gene tree once (`eq2`), and the score is half the sum of `w` over the nodes
of the species tree ([`wq_half`](../../AstralII/Background/Score.lean#L72), [`wq_half_score`](../../AstralII/Background/Score.lean#L96)). The description is wrong; the formula and the
algorithm are right.

### E2. Theorem 1 (Section 2) and Theorem 3 (Section 3.4): a binary species tree

Neither theorem names the species tree's shape. ASTRAL returns binary trees only
([`returns_isBinaryTree`](../../AstralII/Background/Theorem1.lean#L46)): a species tree whose unrooted tree is not binary is never returned, so the
probability of returning it is `0`, and both theorems fail for it. ASTRAL-I's Theorem 2 needs the
same hypothesis (lean4-astral, its E6). The formalization assumes a binary rooted
species tree, as lean4-astral's Theorem 2 does: this also leaves out rooted species trees whose root
has three children and whose unrooted tree is binary, to which the counterexample does not apply and
which the formalization does not cover (Sections 6 and 11).

### E3. Section 3.2.1 and Algorithm 2: the similarity matrix

"We define the similarly between a pair of taxa as the number of quartet trees induced by gene trees
where the pair appear on the same side of the quartet. We compute a similarity matrix by traversing
all nodes of input gene trees, rooted arbitrarily (Algorithm 2). For each node `u`, we look at all
pairs of leaves chosen each from one of the children of `u`. For each such pair, we add `C(y, 2)` to
their similarity score, where `y` is the number of leaves outside the subtree below `u`."

Algorithm 2 adds, for the pair `l, r`, the number of pairs of taxa outside the subtree of their least
common ancestor in the rooted gene tree ([`alg2`](../../AstralII/Method/Similarity.lean#L387)): it counts only the quartet trees `lr|xy` whose taxa
`x` and `y` lie outside that subtree, and misses those with `x` and `y` below it, on the side of the
root's edge. So its value depends on the rooting and is at most the similarity ([`alg2_le`](../../AstralII/Method/Similarity.lean#L431)). On the
caterpillar `((a,b),c,(d,e))`, the similarity of `a` and `c` is `1` (the quartet tree `ac|de`);
rooted on the pendant edge of `a`, Algorithm 2 gives `S[a, c] = 0`, and rooted on the edge between `c`
and `(d, e)`, it gives `1` ([`alg2_counterexample`](../../AstralII/Method/Similarity.lean#L462)). The claims about the algorithm itself hold: each
pair of leaves is processed at exactly one node ([`alg2_once`](../../AstralII/Method/Similarity.lean#L161)), and a gene tree makes `C(n, 2)` updates
([`alg2_time`](../../AstralII/Method/Similarity.lean#L186)).

The text's definition is what ASTRAL computes. ASTRAL's changelog records for version 4.6.3 a "Fixed bug
in calculation of the distance matrix for addition of extra bipartitions", the commit
[6786680](https://github.com/smirarab/ASTRAL/commit/6786680faab0af3c64ee1f99bd354b9b20cf08af) of
2014-10-01, "fix calculation of distance matrix. consider all three sides". The code before that commit
is Algorithm 2 as printed; from then on, and in every version with ASTRAL-II's features (4.7 and
later), each node is treated as unrooted with three sides, and each pair of sides gets
`C(|third side|, 2)`, which gives the defined similarity whatever the rooting
([`SimilarityMatrix.java` at v4.7.12](https://github.com/smirarab/ASTRAL/blob/84e438d08cf3b2df706d0830be5123be8c4d80dc/main/phylonet/coalescent/SimilarityMatrix.java#L103-L176)).
The paper prints the algorithm from before the fix.

The similarity matrix feeds only heuristics that add bipartitions to the search space. Theorem 3 holds
for any similarity matrix ([`AstralII.theorem3`](../../AstralII/Method/Consistency.lean#L57)), so the finding does not affect it.

### E4. Section 3.2.2 and Algorithm 3: the number of samples resolved by pectinate trees

Section 3.2.2: "for the two first greedy threshold values and the first 10 random subsamples, we also
use a third strategy". In Algorithm 3, `c ← 0`, and the loop runs `c ← c + 1` before it tests
`if t ≤ LTH and c < MIT` with `MIT = 10`: the pectinate trees come from the samples with
`c = 1, …, 9`, the first nine. The thresholds agree (`t ≤ LTH = 1/100` holds for the first two values
of `THS`). The formalization's relation [`AstralII.Alg3Tree`](../../AstralII/Method/Additions.lean#L74) does not bound the number of samples, so it covers
both readings.

### E5. Section 3.3: "the worst case is when all gene trees have a polytomy with `d = n/2`"

"In the presence of polytomies, the running time analysis can change because analyzing each polytomy
requires time cubic in its degree and the degree can increase with `n`. It is not hard to see that the
worst case is when all gene trees have a polytomy with `d = n/2`; in this case, the running time is
`O(n³k|X|²)`."

The cost of Eq. (3) at a node of degree `d` is its `d(d - 1)(d - 2)` terms ([`card_orderings`](../../AstralII/Method/Polytomies.lean#L607)). The
worst case is the star tree, with its single polytomy of degree `n`: every gene tree costs at most
`n + n(n - 1)(n - 2)` per tripartition ([`poly_time`](../../AstralII/Method/Polytomies.lean#L728)), the star tree attains it ([`poly_worst`](../../AstralII/Method/Polytomies.lean#L796)), and every
other gene tree costs strictly less ([`poly_worst_strict`](../../AstralII/Method/Polytomies.lean#L811)), including one with a polytomy of degree
`n/2`. The order is right: a polytomy of degree `n/2` already costs order `n³` ([`poly_worst`](../../AstralII/Method/Polytomies.lean#L796)), and the
running time is `O(n³k|X|²)` for all gene trees ([`poly_time`](../../AstralII/Method/Polytomies.lean#L728), at most `24 n³ k |X|²`).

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
| Theorems 1 and 3 | a binary species tree (E2) | any species tree whose unrooted tree is not binary: ASTRAL never returns it ([`returns_isBinaryTree`](../../AstralII/Background/Theorem1.lean#L46)) | a binary rooted species tree, `σ.IsBinary` |
| Theorem 2, the abstract | at least one gene tree | with no gene tree, computing the tripartitions still takes about `n\|X\|²` operations, more than `nk\|X\|² = 0` | `1 ≤ k` in [`AstralII.theorem2`](../../AstralII/Method/RunningTime.lean#L97) and [`abs_time`](../../AstralII/Method/RunningTime.lean#L153), as in lean4-astral's Theorem 1 |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| The score from the nodes (`wq-half`) | a binary species tree | [`wq_half`](../../AstralII/Background/Score.lean#L72) holds for every unrooted tree |
| The quartet trees of a node (`node-quartets`) | a binary tree | [`node_quartets`](../../AstralII/Background/Tripartitions.lean#L225) holds for every tree with that node |
| Algorithm 1 ([`alg1`](../../AstralII/Method/Weight.lean#L290), `alg1:w`) | that `X\|Y\|Z` partitions the taxa | [`alg1`](../../AstralII/Method/Weight.lean#L290) and [`AstralII.alg1_sum`](../../AstralII/Method/Weight.lean#L368) hold for any three sets; [`alg1_sum_weight`](../../AstralII/Method/Weight.lean#L376), the weight of the tripartition, needs only that they are disjoint |
| Eqs. (1) to (3), [`AstralII.poly_intact`](../../AstralII/Method/Polytomies.lean#L506) | that the parts of the tripartition cover the taxa | the statements ask for three pairwise disjoint sets |
| The number of updates of Algorithm 2 | distinct leaf labels | the paper's argument ([`alg2_time`](../../AstralII/Method/Similarity.lean#L186)) uses them; the count holds without them ([`alg2_time_induction`](../../AstralII/Method/Similarity.lean#L171)) |

## 6. How the formalization reads the paper

- **Trees.** An unrooted tree is the set of the sides of its splits, pendant edges included; a rooted
  tree is the set of its clusters (a hierarchy). A node of degree at least three is the partition of
  the taxa that it induces ([`Astral.vertices`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Tripartitions.lean#L41)); a tripartition is a node with three parts. The gene
  trees are a list `Fin k → Finset (Finset X)`, so topologies may repeat. Algorithm 1 traverses a
  rooted binary gene tree, a [`Phylogenetics.GeneTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/GeneTree/Basic.lean#L28); rooting the unrooted gene tree "arbitrarily" is
  any gene tree with that unrooted tree, and the statements hold for each.
- **Algorithm 1.** The stack is a list; the first count pulled is the right child's, the second the
  left child's. Its matrix `C` has the gene tree's parts as rows and `X, Y, Z` as columns, the transpose
  of Eq. (1)'s; `QI` is the same for both ([`QI1_transpose`](../../AstralII/Background/Tripartitions.lean#L292)).
- **ASTRAL-II's output.** It is ASTRAL's output ([`Astral.Returns`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/MQSST.lean#L89)) on its set `X`: the dynamic program
  over the clusters `X'` with the weights of the tripartitions, which Algorithm 1 and Eq. (3) compute
  for every gene tree ([`AstralII.alg1_sum`](../../AstralII/Method/Weight.lean#L368), [`AstralII.poly_intact`](../../AstralII/Method/Polytomies.lean#L506)).
- **Statistical consistency.** The gene trees are an independent sequence with the law of the
  multispecies coalescent on the species tree (lean4-astral's [`Astral.IsMSCSample`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Coalescent.lean#L47)); consistency means
  that the probability that the method returns the unrooted species tree, whatever its rule for
  breaking ties, tends to one. The set `X` may depend on the sample and on any other randomness (a
  family `𝒳 k ω`); Theorem 1 asks that it contain `X₀` and consist of bipartitions almost surely.
- **The species tree.** It is a binary rooted species tree, as in lean4-astral (E2).
- **The heuristics.** They are random and break ties arbitrarily, so each is a relation that holds of
  every result some run can give: the greedy consensus ([`AstralII.IsGreedyConsensus`](../../AstralII/Method/Consensus.lean#L77), with any sorted order of
  the bipartitions and any binary resolution when its polytomies are "randomly resolved"), UPGMA
  ([`AstralII.UpgmaRun`](../../AstralII/Method/Upgma.lean#L46), any pair of highest similarity), samples of a polytomy ([`AstralII.IsSample`](../../AstralII/Method/Resolve.lean#L57)), `sortBy`
  ([`AstralII.IsSortedBy`](../../AstralII/Method/Resolve.lean#L307), in which the reference taxon may stand anywhere: the paper does not place it), and
  the trees that Algorithm 3 and Sections 3.2.1 and 3.2.3 add ([`AstralII.Alg3Tree`](../../AstralII/Method/Additions.lean#L74), [`AstralII.AddedTree`](../../AstralII/Method/Additions.lean#L97)). A set that
  ASTRAL-II can search ([`AstralII.IsSearchSpace`](../../AstralII/Method/Additions.lean#L113)) contains the bipartitions of the gene trees, and its other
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
  taxon ([`polyTreeOperations`](../../AstralII/Method/Polytomies.lean#L612)).
- **"Maps to a node".** For a set of four taxa, it lies in at least three parts of the node
  ([`MapsTo`](../../AstralII/Method/Polytomies.lean#L61)): for a resolved quartet tree this is ASTRAL-I's "maps" ([`poly_two_nodes`](../../AstralII/Method/Polytomies.lean#L142)).
- **Fig. S14a, "conversely any given tripartition defines a node".** Read both ways: three sides of a
  tree that partition the taxa form one of its nodes ([`tripartition`](../../AstralII/Background/Tripartitions.lean#L185)), and every partition of the taxa
  into three nonempty parts is a node of some binary tree ([`tripartition_exists`](../../AstralII/Background/Tripartitions.lean#L196)).

## 7. Departures from the paper's proofs

Every formal proof follows the paper's argument, except one, which the paper's error forces. Theorem
1's proof is ASTRAL-I's proof of consistency in default mode, as lean4-astral formalizes it, with `X`
in place of the bipartitions of the gene trees: the paper's own argument. Section 3.3's weights are
proved by ASTRAL-I's argument for binary gene trees run at nodes of any degree, through the two facts
that the paper cites ([`poly_two_nodes`](../../AstralII/Method/Polytomies.lean#L142), [`poly_selection`](../../AstralII/Method/Polytomies.lean#L250)).

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| The running time with polytomies ([`poly_time`](../../AstralII/Method/Polytomies.lean#L728)) | each polytomy costs time cubic in its degree, and the worst case is a polytomy of degree `n/2` in every gene tree | each ordered triple of distinct parts of a node holds a triple of distinct taxa, and a triple of distinct taxa lies in distinct parts of at most one node: the terms of Eq. (3) over a gene tree number at most `n(n - 1)(n - 2)` | the paper's worst case is not the worst case, and would not bound a gene tree with several polytomies | E5 |

The route check ([`route_differences.tsv`](route_differences.tsv)) records two uses of results that the paper leaves implicit:

| Result | The paper's argument | The formalization's | Why |
| --- | --- | --- | --- |
| Theorem 2 | `O(\|X\|²)` tripartitions, each scored in `O(nk)` | the same, and the operations of ASTRAL-I's other two steps (computing the tripartitions, the dynamic program), bounded by ASTRAL-I's supplement, Theorem 1 | the paper counts only the weights; the other steps are ASTRAL-I's |
| Theorem 3 | the gene trees are binary, and `X` contains their bipartitions, so Theorem 1 applies | the same, with Theorem 1's condition that `X` consist of bipartitions, which the gene trees, being trees, and the trees that the heuristics add ([`addedTree_isUnrootedTree`](../../AstralII/Method/Additions.lean#L176)) give | the paper takes for granted that its heuristics add bipartitions of the taxa; the gene trees' binarity, which the paper uses to set aside the handling of polytomies, enters only through their being trees, since ASTRAL-II's output is defined from the weights of the tripartitions, which its computations give for any gene tree |

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean). Every result depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
[`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| The multiset of quartet trees | [`wq_multiset`](../../AstralII/Background/Tripartitions.lean#L75) | none |
| The WQ score | [`score_eq_sum_card`](../../AstralII/Background/Tripartitions.lean#L85) | none |
| Nodes and tripartitions | [`tripartition`](../../AstralII/Background/Tripartitions.lean#L185), [`tripartition_exists`](../../AstralII/Background/Tripartitions.lean#L196) | none |
| The quartet trees of a node | [`node_quartets`](../../AstralII/Background/Tripartitions.lean#L225) | [`External.Mirarab2014.two_mul_F`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L54) |
| Eq. (1), what it counts, the counterexample | `eq1`, [`eq1_count`](../../AstralII/Background/Tripartitions.lean#L307), [`eq1_not_shared`](../../AstralII/Background/Tripartitions.lean#L320) | [`External.Mirarab2014.qi_eq_card`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L61), [`External.Mirarab2014.qi_ne_card_anchoredAt_both`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L73) |
| `F` | [`F_closed_form`](../../AstralII/Background/Tripartitions.lean#L299) | [`External.Mirarab2014.two_mul_F`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L54) |
| Eq. (2) | `eq2` | [`External.Mirarab2014.supp_W`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L82) |
| The score from the nodes | [`wq_half`](../../AstralII/Background/Score.lean#L72), [`wq_half_score`](../../AstralII/Background/Score.lean#L96) | [`External.Mirarab2014.lemma1`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L35), [`External.Mirarab2014.supp_W`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L82) |
| `X'`, the recursion, `V(A)`, the bipartitions of the tree | [`mem_sides_iff`](../../AstralII/Background/Score.lean#L116), [`dp_recursion`](../../AstralII/Background/Score.lean#L133), `dp`, [`dp_restricted`](../../AstralII/Background/Score.lean#L154) | [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](../../AstralII/External/Mirarab2014/Theorems.lean#L36) |
| ASTRAL returns binary trees | [`returns_isBinaryTree`](../../AstralII/Background/Theorem1.lean#L46) | none |
| Theorem 1 | [`AstralII.theorem1`](../../AstralII/Background/Theorem1.lean#L57) | [`External.Mirarab2014.theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L57), [`External.Mirarab2014.unique_max`](../../AstralII/External/Mirarab2014/Theorems.lean#L85), [`External.Mirarab2014.gene_tree_eq`](../../AstralII/External/Mirarab2014/Theorems.lean#L98) |
| The number of tripartitions; ASTRAL-I's weights | [`tripartitions_count`](../../AstralII/Method/RunningTime.lean#L71), [`astral1_weight_time`](../../AstralII/Method/RunningTime.lean#L81) | [`External.Mirarab2014.supp_theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L66) |
| Algorithm 1 | [`foldl_weightStep_postOrder`](../../AstralII/Method/Weight.lean#L114), [`alg1`](../../AstralII/Method/Weight.lean#L290), [`AstralII.alg1_sum`](../../AstralII/Method/Weight.lean#L368), [`length_postOrder`](../../AstralII/Method/Weight.lean#L393) | none |
| WEIGHT and the weight of the tripartition | [`alg1_sum_weight`](../../AstralII/Method/Weight.lean#L376) | [`External.Mirarab2014.supp_W`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L82) |
| Theorem 2, the factor `n`, the abstract | [`AstralII.theorem2`](../../AstralII/Method/RunningTime.lean#L97), [`intro_factor`](../../AstralII/Method/RunningTime.lean#L135), [`abs_time`](../../AstralII/Method/RunningTime.lean#L153) | [`External.Mirarab2014.supp_theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L66), [`External.Mirarab2014.theorem1_time`](../../AstralII/External/Mirarab2014/Theorems.lean#L77) |
| Algorithm 2 | [`alg2_once`](../../AstralII/Method/Similarity.lean#L161), [`alg2_time`](../../AstralII/Method/Similarity.lean#L186), [`alg2`](../../AstralII/Method/Similarity.lean#L387), [`alg2_le`](../../AstralII/Method/Similarity.lean#L431), [`alg2_counterexample`](../../AstralII/Method/Similarity.lean#L462) | none |
| The heuristics | [`greedy`](../../AstralII/Method/Consensus.lean#L202), [`greedy_resolved`](../../AstralII/Method/Consensus.lean#L230), [`upgma`](../../AstralII/Method/Upgma.lean#L235), [`resolve_compatible`](../../AstralII/Method/Resolve.lean#L75), [`resolveNode_isResolutionOf`](../../AstralII/Method/Resolve.lean#L125), [`resolveNode_restrict`](../../AstralII/Method/Resolve.lean#L212), [`AstralII.pectinate_example`](../../AstralII/Method/Resolve.lean#L284), [`addedTree_isUnrootedTree`](../../AstralII/Method/Additions.lean#L176) | none |
| Section 3.3 | [`poly_two_nodes`](../../AstralII/Method/Polytomies.lean#L142), [`poly_one_node`](../../AstralII/Method/Polytomies.lean#L178), [`resolved_iff_two_nodes`](../../AstralII/Method/Polytomies.lean#L221), [`poly_selection`](../../AstralII/Method/Polytomies.lean#L250), `eq3`, [`qiNode_eq_sum_powersetCard`](../../AstralII/Method/Polytomies.lean#L349), [`AstralII.poly_intact`](../../AstralII/Method/Polytomies.lean#L506), [`supp_S14b`](../../AstralII/Method/Polytomies.lean#L533), [`supp_S14b_unresolved`](../../AstralII/Method/Polytomies.lean#L556) | [`External.Mirarab2014.lemma1`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L35) |
| Polytomies, ASTRAL-II solves MQSST | [`poly_astral`](../../AstralII/Method/Consistency.lean#L79) | [`External.Mirarab2014.lemma1`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L35), [`External.Mirarab2014.theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L57) |
| The running time with polytomies | [`poly_time`](../../AstralII/Method/Polytomies.lean#L728), [`poly_worst`](../../AstralII/Method/Polytomies.lean#L796), [`poly_worst_strict`](../../AstralII/Method/Polytomies.lean#L811) | none |
| Binary gene trees; Theorem 3; the search space | [`msc_binary`](../../AstralII/Method/Consistency.lean#L47), [`AstralII.theorem3`](../../AstralII/Method/Consistency.lean#L57), [`search_space`](../../AstralII/Method/Consistency.lean#L92) | [`External.Mirarab2014.theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L57), [`External.Mirarab2014.unique_max`](../../AstralII/External/Mirarab2014/Theorems.lean#L85), [`External.Mirarab2014.gene_tree_eq`](../../AstralII/External/Mirarab2014/Theorems.lean#L98) |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py),
[`paper_routes.tsv`](paper_routes.tsv)) confirms that every proof uses the results that the paper's
proof cites, except the differences of Section 7.

## 9. Not formalized

- The experiments and their conclusions (Sections 4 to 7): accuracy, running times measured on
  simulated and biological data, and the comparisons with other methods.
- "ASTRAL solves a likely NP-hard problem" (Section 1): a hedge, not a claim. lean4-astral proves the
  problem NP-hard ([`Astral.mqsst_npHard`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/NPHard.lean#L375), from Lafond and Scornavacca's reduction).
- "To solve the problem exactly, all ways of dividing a subset need to be considered (this is
  exponential)" (Section 2): a remark with no precise statement.
- The normalization of the similarity, which the paper mentions and does not show.
- The extension of Algorithm 1 to Eq. (3), which the paper calls straightforward and does not give: its
  value is Eq. (3) at each node ([`AstralII.poly_intact`](../../AstralII/Method/Polytomies.lean#L506)), and its cost is counted from Eq. (3)'s terms
  (Section 6).

## 10. The paper in the literature

From the paper's own account (Sections 1, 2 and 7) and a search made on 2026-12-05: the works that
the paper cites and that cite it, the later versions of ASTRAL, the ASTRAL source code on GitHub and
its changelog, and searches for formalizations. All the works below are published, except where a
preprint is said.

### Before the paper

- ASTRAL-I: S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow,
  [Bioinformatics 30(17) (2014) i541-i548](https://doi.org/10.1093/bioinformatics/btu462). It defines
  the problem of the species tree, with bipartitions from a set `X`, that shares the most quartet
  trees with the gene trees, solves it exactly in `O(n²|X|²k)`, and proves ASTRAL consistent with `X`
  the bipartitions of the gene trees (Section 2). ASTRAL-II is a new version of it.
- D. Bryant, M. Steel, [Constructing optimal trees from quartets, J. Algorithms 38 (2001)
  237-259](https://doi.org/10.1006/jagm.2000.1133), which the paper does not cite: quartet optimization
  over trees whose splits come from a given set is polynomial for bounded degree, and NP-complete
  without a degree bound. ASTRAL's dynamic program is its case of binary trees.
- The fact that the proofs of consistency use, that the most probable unrooted gene tree on four taxa
  matches the species tree: E. S. Allman, J. H. Degnan, J. A. Rhodes,
  [J. Math. Biol. 62 (2011) 833-862](https://doi.org/10.1007/s00285-010-0355-7), and J. H. Degnan,
  [Syst. Biol. 62 (2013) 574-590](https://doi.org/10.1093/sysbio/syt023), who shows that anomalous
  unrooted gene trees exist from five taxa on, not for four.
- The divide-and-conquer methods that Section 7 asks to compare with: disk covering methods (Bayzid,
  Hunt, Warnow, [BMC Genomics 15 (2014) S7](https://doi.org/10.1186/1471-2164-15-S6-S7)) and BBCA
  (Zimmermann, Mirarab, Warnow, [BMC Genomics 15 (2014) S11](https://doi.org/10.1186/1471-2164-15-S6-S11)).
- The consistency of summary methods assumes error-free gene trees: S. Roch, T. Warnow,
  [Syst. Biol. 64 (2015) 663-676](https://doi.org/10.1093/sysbio/syv016), cited in Section 7: no proof
  is known that ASTRAL, MP-EST or BUCKy are consistent on estimated gene trees.

### Concurrent work

- ASTRID (P. Vachaspati, T. Warnow, [BMC Genomics 16 (2015) S3](https://doi.org/10.1186/1471-2164-16-S10-S3)):
  a redesign of NJst, consistent, about as accurate as ASTRAL-II on its tests and faster.
- SVDquartets (J. Chifman, L. Kubatko, [Bioinformatics 30 (2014) 3317-3324](https://doi.org/10.1093/bioinformatics/btu530)):
  quartets inferred directly from site patterns, without gene trees.
- Statistical binning (Mirarab et al., [Science 346 (2014) 1250463](https://doi.org/10.1126/science.1250463))
  and its weighted version, which makes it consistent (Bayzid, Mirarab, Boussau, Warnow,
  [PLoS ONE 10 (2015) e0129183](https://doi.org/10.1371/journal.pone.0129183)).

These are other methods for the same task; none of them proves or refutes ASTRAL-II's claims.

### Since the paper

- The similarity matrix in ASTRAL's code. The code of the similarity was added in version 4.5.1 (July
  2014) in the form of Algorithm 2; commit
  [6786680](https://github.com/smirarab/ASTRAL/commit/6786680faab0af3c64ee1f99bd354b9b20cf08af) of
  2014-10-01, released as 4.6.3, "consider[s] all three sides" of each node, which computes the
  defined similarity whatever the rooting (E3). Versions 4.6.3 to 4.10.12 still treated each node
  other than the root as having two children, which gave a wrong matrix for gene trees with
  polytomies; commit [1f296f6](https://github.com/smirarab/ASTRAL/commit/1f296f66cab8a8eb926adced019be2fb9a30522a)
  of 2017 fixed it (changelog, 4.10.13).
- ASTRAL-III (C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab,
  [BMC Bioinformatics 19 (2018) 153](https://doi.org/10.1186/s12859-018-2129-y)): ASTRAL-II "requires
  `Θ(d³)` time for computing `QI(.)`", and "in the worst case, `|X|` can grow exponentially, and thus,
  ASTRAL-II does not guarantee polynomial running time". ASTRAL-III scores a polytomy in `Θ(d)`,
  bounds `|X|` by `O(nk)`, and runs in `O(D(nk)^1.726)`, with the bound of Kane and Tao below; it also
  makes unresolved quartet trees of the gene trees count for nothing in the similarity.
- D. M. Kane, T. Tao, [A bound on partitioning clusters, Electron. J. Combin. 24(2) (2017)
  P2.31](https://doi.org/10.37236/6797), motivated by ASTRAL: the tripartitions that the dynamic
  program scores number at most `|X|^1.726`, and the exponent is optimal. So the factor `|X|²` of
  Theorem 2 is not tight in `|X|`, although an implementation that scans all pairs of clusters pays it.
- Consistency in other settings. With missing taxa, ASTRAL-II in default mode is consistent under
  every i.i.d. model of taxon deletion, because its set `X` contains ASTRAL-I's (M. Nute, J. Chou,
  E. K. Molloy, T. Warnow, [BMC Genomics 19 (2018) 286](https://doi.org/10.1186/s12864-018-4619-8),
  Theorem 7). The number of genes that ASTRAL needs (S. Shekhar, S. Roch, S. Mirarab,
  [IEEE/ACM TCBB 15 (2018) 1738-1747](https://doi.org/10.1109/TCBB.2017.2757930)) bounds ASTRAL-II's
  too, whose heuristics "evade straightforward mathematical formulation". Under gene duplication and
  loss, ASTRAL's constrained versions are consistent by Theorem 1's argument (B. Legried, E. K.
  Molloy, T. Warnow, S. Roch, [J. Comput. Biol. 28 (2021) 452-468](https://doi.org/10.1089/cmb.2020.0424);
  A. Markin, O. Eulenstein, [Bioinformatics 37 (2021) 4064-4074](https://doi.org/10.1093/bioinformatics/btab414)).
  With loci of bounded length, ASTRAL and other summary methods are inconsistent, because of long
  branch attraction in the gene trees (S. Roch, M. Nute, T. Warnow,
  [Syst. Biol. 68 (2019) 281-297](https://doi.org/10.1093/sysbio/syy061)), whatever `X` is.
- FASTRAL (S. Dibaeinia, S. Tabe-Bordbar, T. Warnow,
  [Bioinformatics 37 (2021) 2317-2324](https://doi.org/10.1093/bioinformatics/btab093)) builds `X` from
  ASTRID trees on samples of the genes, and proves consistency when `X` contains the species tree's
  bipartitions in the limit, a weaker condition than Theorem 1's `X₀ ⊆ X`.
- J. A. Rhodes ([IEEE/ACM TCBB 17 (2020) 2107-2118](https://doi.org/10.1109/TCBB.2019.2917204),
  Remark 10) notes that ASTRAL-II's similarity is essentially equivalent to the quartet metrization of
  the gene tree, a tree metric, which does not depend on rooting.
- Lafond and Scornavacca ([TCS 769 (2019) 1-17](https://doi.org/10.1016/j.tcs.2018.10.005)) prove
  ASTRAL's problem NP-hard, show that the constrained dynamic program with the gene trees' bipartitions
  is a 2-approximation for the minimization version, and note that ASTRAL's heuristic additions to `X`
  find the optimum on their hard instance.
- Later versions: ASTRAL-MP (C. Yin, C. Zhang, S. Mirarab,
  [Bioinformatics 35 (2019) 3961-3969](https://doi.org/10.1093/bioinformatics/btz211)) parallelizes the
  weights; ASTER and ASTRAL-IV (C. Zhang, R. Nielsen, S. Mirarab,
  [Mol. Biol. Evol. 42 (2025) msaf172](https://doi.org/10.1093/molbev/msaf172)) replace the heuristics
  of Section 3.2 by greedy placement and local search; ASTRAL-X (Saha and Bayzid, a bioRxiv preprint
  of 2026, [doi:10.64898/2026.07.31.742122](https://doi.org/10.64898/2026.07.31.742122)) keeps the UPGMA
  tree of the similarity in `X`.
- The review of S. Mirarab, L. Nakhleh, T. Warnow ([Annu. Rev. Ecol. Evol. Syst. 52 (2021)
  247-268](https://doi.org/10.1146/annurev-ecolsys-012121-095340)) restates Theorem 1 as consistency
  "whenever `X` is guaranteed to have all of the bipartitions from the input gene trees", without the
  binary species tree (E2).

No erratum, later paper or issue of the ASTRAL repository was found that points out E1, E2, E3 or E5.

### Formalizations

- [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) (Lean 4, in the same
  collection) formalizes ASTRAL-I, and this repository requires it (Section 2).
- [lean4phylo](https://github.com/chaoszhang/lean4phylo) (Lean 4, by Chao Zhang; read at commit
  `9c93b91`, 2026-11) is independent: it proves that the maximizers of the unconstrained quartet score
  agree with the true tree on every quartet, and that ASTRAL is consistent at the level of quartets and
  of tree topologies, for a binary species tree, with the four-taxon dominance of the multispecies
  coalescent as a field of a structure (instantiated for four taxa). It does not cover the constrained
  set `X`, Theorem 1 in its form with `X`, Algorithms 1 and 2, polytomies or running times. This
  formalization does not use it.
- No other formalization of ASTRAL-II or of quartet-based species tree estimation was found (searches
  of GitHub, the Lean Zulip, the Archive of Formal Proofs and arXiv).

## 11. What's next

### Open directions

- **Species trees with a root of degree three.** The counterexample of E2 needs a species tree whose
  unrooted tree is not binary, and the formalization proves Theorems 1 and 3 for a binary rooted species
  tree. A rooted species tree whose root has three children and whose unrooted tree is binary falls in
  between. The natural route is the four-taxon dominance (lean4-astral's [`Astral.quartet_prob_lt`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Coalescent.lean#L288)) for
  such a tree: a quartet whose induced rooted tree has the trichotomy at its root is still resolved in
  the unrooted tree.
- **Consistency from a weaker hypothesis on `X`.** The proof of Theorem 1 uses `X₀ ⊆ X` only to get
  that `X` contains the species tree's bipartitions with probability tending to one: the formalization
  could state Theorem 1 in that generality, which FASTRAL's theorem uses.
- **The size of ASTRAL-II's `X`.** ASTRAL-III asserts that it can grow exponentially in the worst case
  but gives no example; neither a polynomial bound nor an exponential family is known.
- **Does UPGMA on the similarity recover the species tree?** By Rhodes's remark, the expected
  similarity is an affine image of a tree metric that is not ultrametric, so UPGMA (which ASTRAL-II
  uses) is not guaranteed to recover the species tree in the limit, while neighbor joining is. Whether
  the UPGMA additions to `X` ever matter for consistency is open.
- **The paper's own questions** (Section 7, Section 5.5): comparing ASTRAL-II with divide-and-conquer
  methods, the effect of short recombination-free loci and of recombination within genes, and
  contracting branches by bootstrap support. They are experimental.

### Simpler proofs

- The number of updates of Algorithm 2 (`alg2:time`): the paper counts each pair of leaves once; an
  induction on the tree with `C(a + b, 2) = C(a, 2) + C(b, 2) + ab` gives it without distinct labels
  ([`alg2_time_induction`](../../AstralII/Method/Similarity.lean#L171), checked in Lean).
- The worst case with polytomies (E5): counting triples of taxa, one node for each triple of distinct
  taxa in distinct parts, bounds the cost of Eq. (3) on any gene tree by `n(n - 1)(n - 2)` and shows the
  star tree to be the only worst case, more simply than an analysis of the degrees (checked in Lean,
  [`poly_time`](../../AstralII/Method/Polytomies.lean#L728), [`poly_worst_strict`](../../AstralII/Method/Polytomies.lean#L811)).
- Algorithm 2 with three sides at each node, as ASTRAL's code does since version 4.6.3, computes the
  defined similarity by the same traversal and in the same time; its correctness follows from the fact
  that each quartet tree `lr|xy` is counted at the node where the path between `x` and `y` meets the
  path between `l` and `r` (not formalized).

### The formalization

- What could move up the collection's tree (lean4-phylogenetics, docs/CONVENTIONS.md, Section 4): the
  facts of [`AstralII/Trees.lean`](../../AstralII/Trees.lean) (gene trees as binary hierarchies, the nodes of a binary tree, the star
  tree, [`childClusters_union`](../../AstralII/Method/Weight.lean#L146)), the vertex partition built from three sides
  ([`edge_in_block_of_card_three`](../../AstralII/Background/Tripartitions.lean#L99), [`tripartition_exists`](../../AstralII/Background/Tripartitions.lean#L196)), the restriction of a tree to a set of taxa as
  a tree ([`isUnrootedTree_restrictSplits`](../../AstralII/Method/Additions.lean#L162)), and the count of quartet trees with a given cherry
  ([`card_filter_cherry`](../../AstralII/Method/Similarity.lean#L332)) would fit lean4-phylogenetics; the per-tree weight formula for unrooted gene
  trees ([`card_filter_isAnchoredAt_displays`](../../AstralII/Method/Polytomies.lean#L424)) generalizes lean4-astral's [`Astral.per_tree`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Weights.lean#L648), which is
  stated for binary trees. [`AstralII/Basic/`](../../AstralII/Basic) holds nothing.
- [`AstralII/External/`](../../AstralII/External) holds only restatements of lean4-astral's theorems; a formalization of
  ASTRAL-III, which builds on ASTRAL-II, could require this repository for Algorithm 1, the heuristics
  and Section 3.3.
- The extension of Algorithm 1 to gene trees with polytomies, an algorithm on rooted trees with any
  number of children, would turn the cost of Section 3.3 from a count of Eq. (3)'s terms into the count
  of an algorithm's steps.
- The bound of Kane and Tao on the number of tripartitions would improve Theorem 2's `|X|²` to
  `|X|^1.726`.
