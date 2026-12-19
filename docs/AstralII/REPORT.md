# Audit of the paper and the formalization

Paper: S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds
of taxa and thousands of genes*, Bioinformatics 31(12) (2015) i44-i52 (ISMB/ECCB 2015),
[doi:10.1093/bioinformatics/btv234](https://doi.org/10.1093/bioinformatics/btv234), with its
Supplementary Material. The paper has no public TeX source: the audit was made against the published
text (the PDF, and the PubMed Central XML for the formulas) and the supplement's PDF. Section, theorem,
algorithm and equation numbers are the paper's; Fig. S14 and Table S3 are the supplement's. No later
version or erratum of the paper was found.

Status of the formalization:

- Every mathematical claim of the paper and of its supplement is stated, and proved or, for the
  claims of E1, E3 and E5, refuted:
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
- The results of ASTRAL-I (Mirarab et al. 2014) that the proofs use are restated in
  [`AstralII/External/Mirarab2014`](../../AstralII/External/Mirarab2014) and proved from
  [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which this repository
  requires at commit `c111153`: by its theorems, and, for the two steps of ASTRAL-I's Theorem 2,
  which ASTRAL-II's Theorem 1 needs for more species trees than lean4-astral covers, by its argument
  from its lemmas, with the four-taxon probabilities of Allman, Degnan, Rhodes 2011 from
  [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011)
  ([`AstralII/External/Allman2011`](../../AstralII/External/Allman2011)) (Section 2).
- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of
  the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists what each
  result uses (Section 8).
- The main results are restated in Mathlib's vocabulary in
  [`palomar/AstralII/Challenge.lean`](../../palomar/AstralII/Challenge.lean) and proved in
  [`palomar/AstralII/Solution.lean`](../../palomar/AstralII/Solution.lean); Comparator accepts the
  Solution under the Lean and NanoDa kernels.
- Statements: Theorems 1 and 3 hold exactly for the species trees whose unrooted tree is binary, and
  are proved for all of them (E2). Theorem 2 and the other running times count the search over a
  given set `X`, as the paper's argument does; the heuristics that build `X` are not counted
  (Sections 6 and 9). The description of Eq. (1) (E1), the claim that Algorithm 2 computes the
  similarity (E3) and the worst case of Section 3.3 (E5) are refuted in Lean; the formulas, the
  algorithm's actual value and the running time are proved.
- Every formal proof follows the paper's argument except the running time with polytomies, whose
  paper's step goes through the worst case that E5 refutes (Section 7). The route check records the
  uses of results that the paper leaves implicit.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: Eq. (1) is not "the number of quartets shared by `T` and `T'`" (inherited from ASTRAL-I's supplement). E3: Algorithm 2 as printed does not compute the similarity it is meant to compute, and depends on the rooting of the gene trees; ASTRAL's code had fixed this before the paper. |
| Imprecisions | E5: the worst case of Section 3.3 is not "a polytomy with `d = n/2`" but the star tree; the bound `O(n³k\|X\|²)` holds. |
| Missing hypotheses | E2: Theorems 1 and 3 need a species tree whose unrooted tree is binary (Section 4). |
| Inconsistencies | E4: Algorithm 3 builds pectinate trees from the first nine random samples, Section 3.2.2 says the first ten. |
| Typos | E6: "similarly" for "similarity"; "frequency above a given threshold" for "at least"; Table S3's description of `sortBy` exchanges its arguments. |
| Redundant hypotheses | None; several results hold beyond the paper's setting (Section 5). |
| Use of cited results | ASTRAL-I's consistency proof, formula, recursion and running time are used correctly (Section 2). |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

The results below are ASTRAL-I's (S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson,
T. Warnow, *ASTRAL: genome-scale coalescent-based species tree estimation*, Bioinformatics 30(17)
(2014) i541-i548), and, for its Theorem 2, one of Allman, Degnan, Rhodes 2011. lean4-astral and
lean4-allman2011 formalize those papers by their own arguments; each statement in `External/` is
proved by the theorem, or the argument, named in the last column.

| Result | Where the paper uses it | Theorem in `External/` | Argument |
| --- | --- | --- | --- |
| Supplement, Lemma 1: a quartet tree induced by an unrooted tree maps to exactly two of its nodes | the score from the nodes; Section 3.3 | [`External.Mirarab2014.lemma1`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L35) | [`Astral.lemma1`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Tripartitions.lean#L168) |
| Section 2: the quartet trees of a node number `F(a, b, c) = abc(a + b + c - 3)/2` | Section 2, `F` | [`External.Mirarab2014.two_mul_F`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L54) | [`Astral.two_mul_F`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Tripartitions.lean#L311) |
| Supplement: what `QI` counts, and a counterexample to its description | Eq. (1) | [`External.Mirarab2014.qi_eq_card`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L61), [`External.Mirarab2014.qi_ne_card_anchoredAt_both`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L73) | [`Astral.qi_eq_card`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Weights.lean#L581), [`Astral.qi_ne_card_anchoredAt_both`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Weights.lean#L619) |
| Supplement: the weight `W(N) = Σ_g Σ_M QI(N, M)` for binary gene trees | Eq. (2); Algorithm 1 | [`External.Mirarab2014.supp_W`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L82) | [`Astral.supp_W`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Weights.lean#L730) |
| Section 2: what the recursion computes | `V(A)` | [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](../../AstralII/External/Mirarab2014/Theorems.lean#L58) | [`Astral.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Recursion.lean#L641) |
| Theorem 1: ASTRAL solves MQSST | Theorem 1; Section 3.3 | [`External.Mirarab2014.theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L79) | [`Astral.theorem1`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Theorem1.lean#L38) |
| Supplement, Theorem 1 and Theorem 1's running time | the running times | [`External.Mirarab2014.supp_theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L88), [`External.Mirarab2014.theorem1_time`](../../AstralII/External/Mirarab2014/Theorems.lean#L99) | [`Astral.supp_theorem1`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/RunningTime.lean#L158), [`Astral.theorem1_time`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/RunningTime.lean#L277) |
| Theorem 2: consistency in default mode, and the two steps of its proof, for every species tree whose unrooted tree is binary | Theorem 1 | [`External.Mirarab2014.theorem2_default`](../../AstralII/External/Mirarab2014/Theorems.lean#L303), [`External.Mirarab2014.unique_max`](../../AstralII/External/Mirarab2014/Theorems.lean#L267), [`External.Mirarab2014.gene_tree_eq`](../../AstralII/External/Mirarab2014/Theorems.lean#L286) | ASTRAL-I's argument, as lean4-astral formalizes it for a binary rooted species tree ([`Astral.unique_max`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Theorem2.lean#L265), [`Astral.gene_tree_eq`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Theorem2.lean#L284)), from its lemmas; the four-taxon comparison from the next row ([`External.Mirarab2014.quartet_prob_lt`](../../AstralII/External/Mirarab2014/Theorems.lean#L130)), and the matching gene tree from the positive probability of every binary rooted gene tree ([`Phylogenetics.geneTreeDist_pos`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Basic.lean#L75)) |
| Allman, Degnan, Rhodes 2011, Section 4.1, and Section 5 before Proposition 11 (the computation behind its case of Proposition 3): the unrooted gene trees on four taxa have probabilities `1 - (2/3)e^{-t}` and `(1/3)e^{-t}` whenever the species tree's unrooted tree on them is resolved, the species tree being binary or not | the four-taxon comparison of Theorem 2, for a species tree whose root has three children | [`External.Allman2011.four_taxon_probs`](../../AstralII/External/Allman2011/FourTaxa.lean#L33) | [`Allman2011.n4_unrootedDist_of_mem`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d1e93f071ed26e8deb3360ac50a9c17e4c4fe21c/Allman2011/Nonbinary/FourTaxa.lean#L186), [`Allman2011.n4_unrootedDist_of_ne`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d1e93f071ed26e8deb3360ac50a9c17e4c4fe21c/Allman2011/Nonbinary/FourTaxa.lean#L198) |

Theorem 1 of ASTRAL-II uses more than the statement of ASTRAL-I's Theorem 2: its proof, rerun with a
larger set of bipartitions. The formal proof takes the two steps of that proof from `External/` and
reruns the rest (Section 7). lean4-astral proves the two steps for a binary rooted species tree. A
species tree whose root has three children and whose unrooted tree is binary needs them too, and its
restriction to four taxa may be the nonbinary rooted tree `((a,b),c,d)`, outside lean4-astral's form
of the four-taxon comparison ([`External.Degnan2013.unrootedDist_lt_matching`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/External/Degnan2013/FourTaxa.lean#L71), for binary species
trees). The steps are therefore proved in `External/` by the same argument, with the four-taxon
probabilities of Allman, Degnan and Rhodes for every species tree whose unrooted tree on the four
taxa is resolved, binary as a rooted tree or not.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A rooted gene tree whose leaves are the taxa, each once, is a binary hierarchy, and its unrooted tree is binary | Algorithm 1, Theorem 2 | [`Phylogenetics.GeneTree.isBinaryHierarchy_clusters`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean#L428), [`Phylogenetics.GeneTree.isBinaryTree_unroot_clusters`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Quartets.lean#L449) |
| The nodes of the unrooted tree of a binary rooted tree are its clusters other than the root with two taxa or more; a binary tree on `n ≥ 2` taxa has `n - 2` nodes | Algorithm 1, the factor `n` | [`vertices_unroot_eq_image`](../../AstralII/Trees.lean#L64), [`injOn_insert_compl`](../../AstralII/Trees.lean#L78), [`card_vertices_of_isBinaryTree`](../../AstralII/Trees.lean#L110) |
| A binary tree on `n` taxa induces one quartet tree on each set of four taxa | the multiset of `k · C(n, 4)` quartet trees | [`Phylogenetics.IsBinaryTree.card_displays_eq_choose`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L934) |
| Four taxa that a tree does not resolve have a unique centre | Section 3.3 | [`Phylogenetics.existsUnique_center`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L1268) |
| Pairwise compatible splits, with the trivial ones, form a tree | Section 3.2 | [`Phylogenetics.isUnrootedTree_iff`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L184) |
| Under the multispecies coalescent, gene trees are binary almost surely | Theorem 3 | [`msc_binary`](../../AstralII/Method/Consistency.lean#L47), from [`Astral.ae_isBinaryHierarchy`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Theorem2.lean#L224) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| ASTRAL-I's proof of consistency in default mode | Theorem 1 | Correct: the proof uses only that `X` contains the bipartitions of the gene trees, given a species tree whose unrooted tree is binary (E2). |
| ASTRAL-I's formula for `QI` and the weights | Eqs. (1), (2) | The formulas are correct; their description is not (E1). |
| ASTRAL-I's recursion and the score from the nodes | Section 2 | Correct. |
| ASTRAL-I's running time | Abstract, Section 3.1 | Correct. |

The other citations give context and are not used in proofs: the coalescent and incomplete lineage
sorting (Rannala and Yang 2003, Maddison 1997, Degnan and Rosenberg 2009, Edwards 2009);
concatenation (Roch and Steel 2014, Kubatko and Degnan 2007); the methods that the experiments
compare with, MP-EST (Liu et al. 2010), NJst (Liu and Yu 2011) and concatenation under maximum
likelihood with FastTree-II (Price et al. 2010) or RAxML (Stamatakis 2014; Liu et al. 2011 compares
the two); the limits of other coalescent-based methods, *BEAST (Heled and Drummond 2010) and the
divide-and-conquer methods of Bayzid et al. (2014) and Zimmermann et al. (2014), which Section 7 also
names for comparisons to come; gene tree estimation error (Roch and Warnow 2015; Mirarab et al. 2014b,
2014c; Patel et al. 2013) and short recombination-free loci (Gatesy and Springer 2014); and the
simulation tools and the biological datasets.

## 3. Errors and gaps in the paper

### E1. Section 2, Eq. (1): "The number of quartets shared by `T` and `T'` is as follows"

Section 2 says that Mirarab et al. (2014a) "presented a formula for calculating the number of shared
induced quartet trees between two given tripartitions", and gives Eq. (1),
`QI(T, T') = Σ_{(a,b,c) ∈ G₃} F(C_{1a}, C_{2b}, C_{3c})`, as "the number of quartets shared by `T` and
`T'`". It is not. The tree `ab|cd` has the nodes `T = ({a, b}|{c}|{d})` and `T' = ({a}|{b}|{c, d})`;
both define its quartet tree `ab|cd` (any tree with either node induces it), and Eq. (1) gives `0`
([`eq1_not_shared`](../../AstralII/Background/Tripartitions.lean#L312), from lean4-astral's counterexample to the same description in ASTRAL-I's
supplement). What Eq. (1) counts is the quartet trees associated with both tripartitions with the same
cherry inside a part of each ([`eq1_count`](../../AstralII/Background/Tripartitions.lean#L299)). This is what Eq. (2) needs: with it, `w(T)` counts each
quartet tree of each binary gene tree once (`eq2`), and the score is half the sum of `w` over the nodes
of the species tree ([`wq_half`](../../AstralII/Background/Score.lean#L72), [`wq_half_score`](../../AstralII/Background/Score.lean#L96)). The description is wrong; the formula and the
algorithm are right.

### E2. Theorem 1 (Section 2) and Theorem 3 (Section 3.4): a species tree whose unrooted tree is binary

Neither theorem names the species tree's shape. ASTRAL returns binary trees only
([`returns_isBinaryTree`](../../AstralII/Background/Theorem1.lean#L46)): a species tree whose unrooted tree is not binary is never returned, so the
probability of returning it is `0`, and both theorems fail for it. What holds for such a species
tree is consistency up to resolution: ASTRAL's optimum is a binary resolution of it with probability
tending to one (Section 10). ASTRAL-I's Theorem 2 needs the same hypothesis; lean4-astral (its E6)
assumes a binary rooted species tree. The formalization proves both theorems for every species tree
whose unrooted tree is binary, the hypothesis that the counterexample calls for: a binary rooted
species tree, or one whose root has three children and whose every other cluster of two taxa or
more has two children.

### E3. Section 3.2.1 and Algorithm 2: the similarity matrix

"We define the similarly between a pair of taxa as the number of quartet trees induced by gene trees
where the pair appear on the same side of the quartet. We compute a similarity matrix by traversing
all nodes of input gene trees, rooted arbitrarily (Algorithm 2). For each node `u`, we look at all
pairs of leaves chosen each from one of the children of `u`. For each such pair, we add `C(y, 2)` to
their similarity score, where `y` is the number of leaves outside the subtree below `u`."

Algorithm 2 adds, for the pair `l, r`, the number of pairs of taxa outside the subtree of their least
common ancestor `u` in the rooted gene tree ([`alg2`](../../AstralII/Method/Similarity.lean#L387)): it counts the quartet trees `lr|xy` whose taxa
`x` and `y` lie outside that subtree, and misses those whose `x` and `y` lie inside it, in a subtree
that hangs off the path from `l` or from `r` to `u`. So its value depends on the rooting and is at
most the similarity ([`alg2_le`](../../AstralII/Method/Similarity.lean#L431)). On the caterpillar `((a,b),c,(d,e))`, the similarity of `a` and `c`
is `1` (the quartet tree `ac|de`); rooted on the pendant edge of `a`, Algorithm 2 gives `S[a, c] = 0`
(the subtree `(d,e)` hangs off the path from `c` to the root), and rooted on the edge between `c` and
`(d, e)`, it gives `1` ([`alg2_counterexample`](../../AstralII/Method/Similarity.lean#L462)). The claims about the algorithm itself hold: each pair
of leaves is processed at exactly one node ([`alg2_once`](../../AstralII/Method/Similarity.lean#L161)), a gene tree makes `C(n, 2)` updates
([`alg2_time`](../../AstralII/Method/Similarity.lean#L186)), and the matrix costs `O(n²k)` over the gene trees.

The text's definition is what ASTRAL computes. ASTRAL's code computed the matrix by Algorithm 2 at
every node but a root with three children, at which it updated the pairs of each two of the three
sides. Its changelog records for version 4.6.3: "Fixed bug in calculation of the distance matrix for
addition of extra bipartitions and completion of incomplete gene trees"; the commit is
[6786680](https://github.com/smirarab/ASTRAL/commit/6786680faab0af3c64ee1f99bd354b9b20cf08af) of
2014-10-01, "fix calculation of distance matrix. consider all three sides". From then on, and in
every version with ASTRAL-II's features (4.7 and later), each node is treated as unrooted with three
sides, and each pair of sides gets `C(|third side|, 2)`, which gives the defined similarity for
binary gene trees whatever the rooting
([`SimilarityMatrix.java` at v4.7.12](https://github.com/smirarab/ASTRAL/blob/84e438d08cf3b2df706d0830be5123be8c4d80dc/main/phylonet/coalescent/SimilarityMatrix.java#L103-L176)).
The paper prints the algorithm from before the fix. The code's traversal costs, per gene tree,
`Σ_u (|L||R| + |L||O| + |R||O|)` over the nodes `u` with sides `L`, `R` and `O`: order `n³` on a
caterpillar (`171,501` updates for `n = 100`, against `C(100, 2) = 4,950` for Algorithm 2), so the
paper's `O(n²k)` holds for the printed algorithm and not for the code. The defined similarity can be
computed in `O(n²)` per gene tree: from each leaf `l`, walking the tree and adding up
`C(|third side|, 2)` at the nodes of the path to each other leaf `r` gives the similarity of `l` and
`r`.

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
`n/2`. The claim about the worst case is wrong and the bound is right: a polytomy of degree `n/2`
already costs order `n³` ([`poly_worst`](../../AstralII/Method/Polytomies.lean#L796)), and the running time is `O(n³k|X|²)` for all gene trees
([`poly_time`](../../AstralII/Method/Polytomies.lean#L728), at most `24 n³ k |X|²`).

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
| Theorems 1 and 3 | a species tree whose unrooted tree is binary (E2) | any species tree whose unrooted tree is not binary: ASTRAL never returns it ([`returns_isBinaryTree`](../../AstralII/Background/Theorem1.lean#L46)) | `IsBinaryTree (unroot σ.clusters)` |

## 5. Redundant hypotheses

No statement of the paper has a hypothesis that its proof does not use. Several results hold beyond
the paper's setting, and are proved there:

| Result | The paper's setting | Proved for |
| --- | --- | --- |
| The score from the nodes (`wq-half`) | a binary species tree | every unrooted tree ([`wq_half`](../../AstralII/Background/Score.lean#L72)) |
| The quartet trees of a node (`node-quartets`) | a binary tree | every tree with that node ([`node_quartets`](../../AstralII/Background/Tripartitions.lean#L217)) |
| Algorithm 1 ([`alg1`](../../AstralII/Method/Weight.lean#L241), `alg1:w`) | a tripartition `X\|Y\|Z` of the taxa | any three sets ([`alg1`](../../AstralII/Method/Weight.lean#L241), [`AstralII.alg1_sum`](../../AstralII/Method/Weight.lean#L321)); the weight of the tripartition, for three pairwise disjoint sets ([`alg1_sum_weight`](../../AstralII/Method/Weight.lean#L329)) |
| Eqs. (1) to (3), [`AstralII.poly_intact`](../../AstralII/Method/Polytomies.lean#L506) | a tripartition of the taxa | three pairwise disjoint sets |
| The number of updates of Algorithm 2 | gene trees with distinct leaf labels | any labels ([`alg2_time_induction`](../../AstralII/Method/Similarity.lean#L171)); the paper's argument ([`alg2_time`](../../AstralII/Method/Similarity.lean#L186)) uses distinct labels |

## 6. How the formalization reads the paper

- **Trees.** An unrooted tree is the set of the sides of its splits, pendant edges included; a rooted
  tree is the set of its clusters (a hierarchy). A node of degree at least three is the partition of
  the taxa that it induces ([`Astral.vertices`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Tripartitions.lean#L42)); a tripartition is a node with three parts. The gene
  trees are a list `Fin k → Finset (Finset X)`, so topologies may repeat. Algorithm 1 traverses a
  rooted binary gene tree, a [`Phylogenetics.GeneTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Basic.lean#L29); rooting the unrooted gene tree "arbitrarily" is
  any gene tree with that unrooted tree, and the statements hold for each. The star tree, from
  which the greedy consensus starts, has the pendant edges as its splits; on at least two taxa it is
  lean4-phylogenetics's [`Phylogenetics.starTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Star.lean#L39) ([`starTree_eq`](../../AstralII/Trees.lean#L147)).
- **Algorithm 1.** The stack is a list; the first count pulled is the right child's, the second the
  left child's. Its matrix `C` has the gene tree's parts as rows and `X, Y, Z` as columns, the transpose
  of Eq. (1)'s; `QI` is the same for both ([`QI1_transpose`](../../AstralII/Background/Tripartitions.lean#L284)).
- **ASTRAL-II's output.** It is ASTRAL's output ([`Astral.Returns`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/MQSST.lean#L89)) on its set `X`: the dynamic program
  over the clusters `X'` with the weights of the tripartitions, which Algorithm 1 and Eq. (3) compute
  for every gene tree ([`AstralII.alg1_sum`](../../AstralII/Method/Weight.lean#L321), [`AstralII.poly_intact`](../../AstralII/Method/Polytomies.lean#L506)).
- **Statistical consistency.** The gene trees are an independent sequence with the law of the
  multispecies coalescent on the species tree (lean4-astral's [`Astral.IsMSCSample`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Coalescent.lean#L47)); consistency means
  that the probability that the method returns the unrooted species tree, whatever its rule for
  breaking ties, tends to one. The set `X` may depend on the sample and on any other randomness (a
  family `𝒳 k ω`); Theorem 1 asks that it contain `X₀` and consist of bipartitions almost surely.
- **The species tree.** It is a rooted species tree whose unrooted tree is binary (E2). lean4-astral's
  Theorem 2 assumes a binary rooted species tree; ASTRAL-II's Theorems 1 and 3 do not need it
  (Section 2).
- **The heuristics.** They are random and break ties arbitrarily, so each is a relation that holds of
  every result some run can give: the greedy consensus ([`AstralII.IsGreedyConsensus`](../../AstralII/Method/Consensus.lean#L77), with any sorted order of
  the bipartitions and any binary resolution when its polytomies are "randomly resolved"), UPGMA
  ([`AstralII.UpgmaRun`](../../AstralII/Method/Upgma.lean#L46), any pair of highest similarity), samples of a polytomy ([`AstralII.IsSample`](../../AstralII/Method/Resolve.lean#L57)), `sortBy`
  ([`AstralII.IsSortedBy`](../../AstralII/Method/Resolve.lean#L303), in which the reference taxon may stand anywhere: the paper does not place it), and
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
  operation per step of the traversal of each gene tree for each tripartition. Theorem 2 says "the
  running time of ASTRAL-II"; as in the paper's argument, the counts are those of the search over a
  given set `X`, and the heuristics that build `X` are not counted. The bounds are stated for at least
  one gene tree, as lean4-astral's Theorem 1 is: with none, computing the tripartitions still takes
  about `n\|X\|²` operations, while `nk\|X\|² = 0`, and an `O`-bound in `k` reads `k ≥ 1`. With
  polytomies, the paper does not spell out the extension of Algorithm 1; its cost is counted as the
  terms of Eq. (3) at each node, `d(d - 1)(d - 2)` at a node of degree `d`, and one per taxon
  ([`polyTreeOperations`](../../AstralII/Method/Polytomies.lean#L612)).
- **"Maps to a node".** For a set of four taxa, it lies in at least three parts of the node
  ([`MapsTo`](../../AstralII/Method/Polytomies.lean#L61)): for a resolved quartet tree this is ASTRAL-I's "maps" ([`poly_two_nodes`](../../AstralII/Method/Polytomies.lean#L142)).
- **Fig. S14a, "conversely any given tripartition defines a node".** Read both ways: three sides of a
  tree that partition the taxa form one of its nodes ([`tripartition`](../../AstralII/Background/Tripartitions.lean#L177)), and every partition of the taxa
  into three nonempty parts is a node of some binary tree ([`tripartition_exists`](../../AstralII/Background/Tripartitions.lean#L188)).

## 7. Departures from the paper's proofs

Every formal proof follows the paper's argument, except the running time with polytomies, where the
paper's error forces a departure. Theorem 1's proof is ASTRAL-I's proof of consistency in default
mode, as lean4-astral formalizes it, with `X` in place of the bipartitions of the gene trees: the
paper's own argument. Its two steps are proved for every species tree whose unrooted tree is binary
(Section 2). Section 3.3's weights are proved by ASTRAL-I's argument for binary gene trees
run at nodes of any degree, through the two facts that the paper cites ([`poly_two_nodes`](../../AstralII/Method/Polytomies.lean#L142),
[`poly_selection`](../../AstralII/Method/Polytomies.lean#L250)).

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| The running time with polytomies ([`poly_time`](../../AstralII/Method/Polytomies.lean#L728)) | each polytomy costs time cubic in its degree, and the worst case is a polytomy of degree `n/2` in every gene tree | each ordered triple of distinct parts of a node holds a triple of distinct taxa, and a triple of distinct taxa lies in distinct parts of at most one node: the terms of Eq. (3) over a gene tree number at most `n(n - 1)(n - 2)` | the paper's worst case is not the worst case, and would not bound a gene tree with several polytomies | E5 |

The route check ([`route_differences.tsv`](route_differences.tsv)) records the uses of results that
the paper leaves implicit:

| Result | The paper's argument | The formalization's | Why |
| --- | --- | --- | --- |
| Theorem 2 | `O(\|X\|²)` tripartitions, each scored in `O(nk)` | the same, and the operations of ASTRAL-I's other two steps (computing the tripartitions, the dynamic program), bounded by ASTRAL-I's supplement, Theorem 1 | the paper counts only the weights; the other steps are ASTRAL-I's |
| Theorem 3 | the gene trees are binary, and `X` contains their bipartitions, so Theorem 1 applies | the same, with Theorem 1's condition that `X` consist of bipartitions, which the gene trees, being trees, and the trees that the heuristics add ([`addedTree_isUnrootedTree`](../../AstralII/Method/Additions.lean#L176)) give | the paper takes for granted that its heuristics add bipartitions of the taxa; the gene trees' binarity, which the paper uses to set aside the handling of polytomies, enters only through their being trees, since ASTRAL-II's output is defined from the weights of the tripartitions, which its computations give for any gene tree |

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean). Every result depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
[`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| The multiset of quartet trees | [`wq_multiset`](../../AstralII/Background/Tripartitions.lean#L67) | none |
| The WQ score | [`score_eq_sum_card`](../../AstralII/Background/Tripartitions.lean#L77) | none |
| Nodes and tripartitions | [`tripartition`](../../AstralII/Background/Tripartitions.lean#L177), [`tripartition_exists`](../../AstralII/Background/Tripartitions.lean#L188) | none |
| The quartet trees of a node | [`node_quartets`](../../AstralII/Background/Tripartitions.lean#L217) | [`External.Mirarab2014.two_mul_F`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L54) |
| Eq. (1), what it counts, the counterexample | `eq1`, [`eq1_count`](../../AstralII/Background/Tripartitions.lean#L299), [`eq1_not_shared`](../../AstralII/Background/Tripartitions.lean#L312) | [`External.Mirarab2014.qi_eq_card`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L61), [`External.Mirarab2014.qi_ne_card_anchoredAt_both`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L73) |
| `F` | [`F_closed_form`](../../AstralII/Background/Tripartitions.lean#L291) | [`External.Mirarab2014.two_mul_F`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L54) |
| Eq. (2) | `eq2` | [`External.Mirarab2014.supp_W`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L82) |
| The score from the nodes | [`wq_half`](../../AstralII/Background/Score.lean#L72), [`wq_half_score`](../../AstralII/Background/Score.lean#L96) | [`External.Mirarab2014.lemma1`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L35), [`External.Mirarab2014.supp_W`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L82) |
| `X'`, the recursion, `V(A)`, the bipartitions of the tree | [`mem_sides_iff`](../../AstralII/Background/Score.lean#L116), [`dp_recursion`](../../AstralII/Background/Score.lean#L133), `dp`, [`dp_restricted`](../../AstralII/Background/Score.lean#L154) | [`External.Mirarab2014.astralValue_eq_sup_nodeCount`](../../AstralII/External/Mirarab2014/Theorems.lean#L58) |
| ASTRAL returns binary trees | [`returns_isBinaryTree`](../../AstralII/Background/Theorem1.lean#L46) | none |
| Theorem 1 | [`AstralII.theorem1`](../../AstralII/Background/Theorem1.lean#L57) | [`External.Mirarab2014.theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L79), [`External.Mirarab2014.unique_max`](../../AstralII/External/Mirarab2014/Theorems.lean#L267), [`External.Mirarab2014.gene_tree_eq`](../../AstralII/External/Mirarab2014/Theorems.lean#L286) |
| The number of tripartitions; ASTRAL-I's weights | [`tripartitions_count`](../../AstralII/Method/RunningTime.lean#L71), [`astral1_weight_time`](../../AstralII/Method/RunningTime.lean#L81) | [`External.Mirarab2014.supp_theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L88) |
| Algorithm 1 | [`foldl_weightStep_postOrder`](../../AstralII/Method/Weight.lean#L114), [`alg1`](../../AstralII/Method/Weight.lean#L241), [`AstralII.alg1_sum`](../../AstralII/Method/Weight.lean#L321), [`length_postOrder`](../../AstralII/Method/Weight.lean#L346) | none |
| WEIGHT and the weight of the tripartition | [`alg1_sum_weight`](../../AstralII/Method/Weight.lean#L329) | [`External.Mirarab2014.supp_W`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L82) |
| Theorem 2, the factor `n`, the abstract | [`AstralII.theorem2`](../../AstralII/Method/RunningTime.lean#L97), [`intro_factor`](../../AstralII/Method/RunningTime.lean#L135), [`abs_time`](../../AstralII/Method/RunningTime.lean#L153) | [`External.Mirarab2014.supp_theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L88), [`External.Mirarab2014.theorem1_time`](../../AstralII/External/Mirarab2014/Theorems.lean#L99) |
| Algorithm 2 | [`alg2_once`](../../AstralII/Method/Similarity.lean#L161), [`alg2_time`](../../AstralII/Method/Similarity.lean#L186), [`alg2`](../../AstralII/Method/Similarity.lean#L387), [`alg2_le`](../../AstralII/Method/Similarity.lean#L431), [`alg2_counterexample`](../../AstralII/Method/Similarity.lean#L462) | none |
| The heuristics | [`greedy`](../../AstralII/Method/Consensus.lean#L194), [`greedy_resolved`](../../AstralII/Method/Consensus.lean#L222), [`upgma`](../../AstralII/Method/Upgma.lean#L235), [`resolve_compatible`](../../AstralII/Method/Resolve.lean#L75), [`resolveNode_isResolutionOf`](../../AstralII/Method/Resolve.lean#L121), [`resolveNode_restrict`](../../AstralII/Method/Resolve.lean#L208), [`AstralII.pectinate_example`](../../AstralII/Method/Resolve.lean#L280), [`addedTree_isUnrootedTree`](../../AstralII/Method/Additions.lean#L176) | none |
| Section 3.3 | [`poly_two_nodes`](../../AstralII/Method/Polytomies.lean#L142), [`poly_one_node`](../../AstralII/Method/Polytomies.lean#L178), [`resolved_iff_two_nodes`](../../AstralII/Method/Polytomies.lean#L221), [`poly_selection`](../../AstralII/Method/Polytomies.lean#L250), `eq3`, [`qiNode_eq_sum_powersetCard`](../../AstralII/Method/Polytomies.lean#L349), [`AstralII.poly_intact`](../../AstralII/Method/Polytomies.lean#L506), [`supp_S14b`](../../AstralII/Method/Polytomies.lean#L533), [`supp_S14b_unresolved`](../../AstralII/Method/Polytomies.lean#L556) | [`External.Mirarab2014.lemma1`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L35) |
| Polytomies, ASTRAL-II solves MQSST | [`poly_astral`](../../AstralII/Method/Consistency.lean#L79) | [`External.Mirarab2014.lemma1`](../../AstralII/External/Mirarab2014/Tripartitions.lean#L35), [`External.Mirarab2014.theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L79) |
| The running time with polytomies | [`poly_time`](../../AstralII/Method/Polytomies.lean#L728), [`poly_worst`](../../AstralII/Method/Polytomies.lean#L796), [`poly_worst_strict`](../../AstralII/Method/Polytomies.lean#L811) | none |
| Binary gene trees; Theorem 3; the search space | [`msc_binary`](../../AstralII/Method/Consistency.lean#L47), [`AstralII.theorem3`](../../AstralII/Method/Consistency.lean#L57), [`search_space`](../../AstralII/Method/Consistency.lean#L92) | [`External.Mirarab2014.theorem1`](../../AstralII/External/Mirarab2014/Theorems.lean#L79), [`External.Mirarab2014.unique_max`](../../AstralII/External/Mirarab2014/Theorems.lean#L267), [`External.Mirarab2014.gene_tree_eq`](../../AstralII/External/Mirarab2014/Theorems.lean#L286) |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py),
[`paper_routes.tsv`](paper_routes.tsv)) confirms that every proof uses the results that the paper's
proof cites, except the differences of Section 7.

## 9. Not formalized

- The experiments and their conclusions (Sections 4 to 7): accuracy, running times measured on
  simulated and biological data, and the comparisons with other methods.
- The running time of the heuristics that build `X` (Section 3.2), which the paper does not analyze;
  Theorem 2 is proved for the search over a given `X` (Section 6).
- "ASTRAL solves a likely NP-hard problem" (Section 1): a hedge, not a claim. lean4-astral proves the
  problem NP-hard ([`Astral.mqsst_npHard`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/NPHard.lean#L375), from Lafond and Scornavacca's reduction).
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
- Statistical binning (Mirarab et al., [Science 346 (2014) 1250463](https://doi.org/10.1126/science.1250463),
  the paper's Mirarab et al. 2014c), cited in Section 7 for the improvement of gene trees.
- SVDquartets (J. Chifman, L. Kubatko, [Bioinformatics 30 (2014) 3317-3324](https://doi.org/10.1093/bioinformatics/btu530)),
  which the paper does not cite: quartets inferred directly from site patterns, without gene trees.
- The similarity matrix in ASTRAL's code. Version 4 (commit
  [7391145](https://github.com/smirarab/ASTRAL/commit/73911453573579f35d3c164e676c6508e09139c4),
  2014-05-10) introduced it to complete gene trees with missing taxa; version 4.5.1 (commit
  [eb4626f](https://github.com/smirarab/ASTRAL/commit/eb4626fdb0826ba88dbd54c9dc0a28d87be610c8),
  2014-07-17) first used it to add bipartitions; version 4.6.3 (commit
  [6786680](https://github.com/smirarab/ASTRAL/commit/6786680faab0af3c64ee1f99bd354b9b20cf08af),
  2014-10-01) made every node three-sided, which computes the defined similarity whatever the rooting
  (E3).

### Concurrent work

- Weighted statistical binning (M. S. Bayzid, S. Mirarab, B. Boussau, T. Warnow,
  [PLoS ONE 10 (2015) e0129183](https://doi.org/10.1371/journal.pone.0129183)), which makes binning
  statistically consistent.

### Since the paper

- The similarity matrix in ASTRAL's code. Versions 4.6.3 to 4.10.12 treated each node other than the
  root as having two children, which gave a wrong matrix for gene trees with polytomies; commit
  [1f296f6](https://github.com/smirarab/ASTRAL/commit/1f296f66cab8a8eb926adced019be2fb9a30522a) of
  2017-05-27 fixed it (changelog, 4.10.13).
- ASTRID (P. Vachaspati, T. Warnow, [BMC Genomics 16 (2015) S3](https://doi.org/10.1186/1471-2164-16-S10-S3)):
  a redesign of NJst, consistent, about as accurate as ASTRAL-II on its tests and faster.
- ASTRAL-III (C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab,
  [BMC Bioinformatics 19 (2018) 153](https://doi.org/10.1186/s12859-018-2129-y)): ASTRAL-II "requires
  `Θ(d³)` time for computing `QI(.)`", and "in the worst case, `|X|` can grow exponentially, and thus,
  ASTRAL-II does not guarantee polynomial running time". ASTRAL-III scores a polytomy in `Θ(d)`,
  bounds `|X|` by `O(nk)`, and runs in `O(D(nk)^1.726)`, with the bound of Kane and Tao below; it also
  makes unresolved quartet trees of the gene trees count for nothing in the similarity.
- D. M. Kane, T. Tao, [A bound on partitioning clusters, Electron. J. Combin. 24(2) (2017)
  P2.31](https://doi.org/10.37236/6797), motivated by ASTRAL: the splits of a set of `X'` into two sets
  of `X'` number `O(|X'|^α)` with `α = 3/log₃(27/4) ≈ 1.72598`, and the exponent is optimal. `X'` has
  at most `2|X|` sets, so the tripartitions that the dynamic program scores number `O(|X|^1.726)`, and
  the factor `|X|²` of Theorem 2 is not tight in `|X|`, although an implementation that scans all
  pairs of clusters pays it.
- Consistency in other settings. With missing taxa, ASTRAL-II in default mode is consistent under
  every i.i.d. model of taxon deletion, because its set `X` contains ASTRAL-I's (M. Nute, J. Chou,
  E. K. Molloy, T. Warnow, [BMC Genomics 19 (2018) 286](https://doi.org/10.1186/s12864-018-4619-8),
  Theorem 7). S. Shekhar, S. Roch, S. Mirarab
  ([IEEE/ACM TCBB 15 (2018) 1738-1747](https://doi.org/10.1109/TCBB.2017.2757930)) bound the number of
  genes that the unconstrained version, ASTRAL*, needs by `O(f⁻² log n)`, for a shortest branch of
  length `f`; ASTRAL-II's heuristics "evade straightforward mathematical formulation", and the
  bound for ASTRAL* combines, for ASTRAL-I and ASTRAL-II, with the number of genes for which every
  bipartition of the species tree appears in a gene tree, for which only loose bounds are known (L. H. Uricchio, T. Warnow, N. A. Rosenberg,
  [BMC Bioinformatics 17 (2016) 241-250](https://doi.org/10.1186/s12859-016-1266-4)). Under
  gene duplication and loss, ASTRAL-multi is consistent under the GDL model, in exact mode and in
  its default constrained version, by the argument of Theorem 1 (B. Legried, E. K. Molloy, T. Warnow,
  S. Roch, [J. Comput. Biol. 28 (2021) 452-468](https://doi.org/10.1089/cmb.2020.0424)), and ASTRAL-one
  and ASTRAL-multi are consistent under the DLCoal model (A. Markin, O. Eulenstein,
  [Bioinformatics 37 (2021) 4064-4074](https://doi.org/10.1093/bioinformatics/btab414)), whose
  argument concerns the optimal tree and not the constrained search. With loci
  of bounded length, ASTRAL with any `X` containing the gene trees' bipartitions, and other summary
  methods, are inconsistent, because of long branch attraction in the gene trees (S. Roch, M. Nute,
  T. Warnow, [Syst. Biol. 68 (2019) 281-297](https://doi.org/10.1093/sysbio/syy061)).
- FASTRAL (P. Dibaeinia, S. Tabe-Bordbar, T. Warnow,
  [Bioinformatics 37 (2021) 2317-2324](https://doi.org/10.1093/bioinformatics/btab093)) builds `X` from
  ASTRID trees on samples of the genes, and proves consistency when `X` contains the species tree's
  bipartitions in the limit, a weaker condition than Theorem 1's `X₀ ⊆ X`.
- Species trees that are not binary, through phylogenetic networks. Under models of gene trees on a
  network whose nodes may have any degree, the trees that maximize ASTRAL's criterion over all binary
  trees are, with probability tending to one, resolutions of the network's tree of blobs (J. A.
  Rhodes, E. S. Allman, C. Ané, H. Baños, a bioRxiv preprint of 2026,
  [doi:10.64898/2026.05.28.728501](https://doi.org/10.64898/2026.05.28.728501), Theorem 3.1 and
  Corollary 3.6). A species tree is its own tree of blobs, so for a species tree whose unrooted tree
  is not binary, the case of E2, the unconstrained optimum resolves it in the limit. J. Dai, Y. Han,
  E. K. Molloy ([Genome Res. (2026)](https://doi.org/10.1101/gr.282203.126), Theorem 1) prove the
  same for binary networks, which leaves out species trees with polytomies, and derive it for ASTRAL's
  search over the bipartitions of the gene trees.
- J. A. Rhodes ([IEEE/ACM TCBB 17 (2020) 2107-2118](https://doi.org/10.1109/TCBB.2019.2917204),
  Remark 10) notes that, for one gene tree, ASTRAL-II's similarity is essentially equivalent to the
  quartet metrization of the gene tree, a tree metric, which does not depend on rooting.
- Lafond and Scornavacca ([TCS 769 (2019) 1-17](https://doi.org/10.1016/j.tcs.2018.10.005)) prove
  ASTRAL's problem NP-hard, and show that the dynamic program restricted to the bipartitions of the
  input trees is a 2-approximation for the minimization version (Corollary 1). On their example of
  Fig. 4, the unique optimal tree, which shares 180 quartet trees with the input, has a bipartition
  that no input tree has, and the restricted program returns a tree with 176; they note that ASTRAL's
  heuristic optimizations find the optimum on that instance.
- Later versions: ASTRAL-MP (J. Yin, C. Zhang, S. Mirarab,
  [Bioinformatics 35 (2019) 3961-3969](https://doi.org/10.1093/bioinformatics/btz211)) parallelizes the
  weights; ASTER and ASTRAL-IV (C. Zhang, R. Nielsen, S. Mirarab,
  [Mol. Biol. Evol. 42 (2025) msaf172](https://doi.org/10.1093/molbev/msaf172)) replace the heuristics
  of Section 3.2 by greedy placement and local search; ASTRAL-X (Saha and Bayzid, a bioRxiv preprint
  of 2026, [doi:10.64898/2026.07.31.742122](https://doi.org/10.64898/2026.07.31.742122)) keeps the UPGMA
  tree of the similarity in `X`.
- The review of S. Mirarab, L. Nakhleh, T. Warnow ([Annu. Rev. Ecol. Evol. Syst. 52 (2021)
  247-268](https://doi.org/10.1146/annurev-ecolsys-012121-095340)) restates Theorem 1 as consistency
  "whenever `X` is guaranteed to have all of the bipartitions from the input gene trees", without the
  hypothesis on the species tree (E2).

No erratum, later paper or issue of the ASTRAL repository was found that points out E1, E2, E3 or E5
in the paper.

### Formalizations

- [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) (Lean 4, in the same
  collection) formalizes ASTRAL-I, and this repository requires it (Section 2).
- [lean4phylo](https://github.com/chaoszhang/lean4phylo) (Lean 4, by Chao Zhang; read at commit
  `9c93b91`, 2026-11) is independent: it proves that the maximizers of the unconstrained quartet score
  agree with the true tree on every quartet, and that ASTRAL is consistent at the level of quartets and
  of tree topologies, for a binary species tree. The law of large numbers for the sample is a field of
  a structure (`MSCSampling.converges`); the four-taxon dominance is derived for a set of four taxa
  from the gene tree frequencies `1 - (2/3)e^{-t}` and `(1/3)e^{-t}` (`majorizes_of_quartetWeights`),
  and the multispecies coalescent's frequencies on more taxa are not constructed. It does not cover
  the constrained set `X`, Theorem 1 in its form with `X`, Algorithms 1 and 2, polytomies or running
  times. This formalization does not use it.
- No other formalization of ASTRAL-II or of quartet-based species tree estimation was found (searches
  of GitHub, the Lean Zulip, the Archive of Formal Proofs and arXiv).

## 11. What's next

### Open directions

- **The size of ASTRAL-II's `X`.** ASTRAL-III asserts that it can grow exponentially in the worst case
  but gives no example, and no polynomial bound is known. A candidate family, not checked: gene trees
  of which 98% have the cherries `{x_i, y_i}` (`i ≤ d`) and 2% the split
  `{x_1, …, x_d} | {y_1, …, y_d}`. The greedy consensus at threshold `1/3` then has a polytomy of
  degree `d`; if each sample of it yields a new bipartition of frequency at least `FRQ`, Algorithm 3's
  reward (`RWD = 2`) keeps its loop going for about `2^(d-1)` samples, and `|X|` grows exponentially in
  `d` with `k` fixed.
- **Is UPGMA or neighbor joining on the similarity a consistent estimator of the species tree?**
  Rhodes's remark concerns one gene tree. The expected similarity under the multispecies coalescent
  is not an affine image of a tree metric with the species tree's topology. On the species tree
  `(((b,(a,e):0.617):0.0223,c):0.803,(d,f):0.776)` (branch lengths in coalescent units), let `D(xy)`
  be the expected number of quartet trees of a gene tree that separate `x` and `y`: on `{a, b, c, d}`,
  `D(ad) + D(bc) = 8.3394 < D(ab) + D(cd) = 8.3482`, while the species tree's quartet tree is
  `ab|cd`, and neighbor joining on `D` gives the splits `{d,f}`, `{a,e}`, `{b,c}` instead of `{d,f}`,
  `{a,e}`, `{c,d,f}` (a computation, not formalized). Whether either method recovers the species tree
  in the limit, or what they add to `X` that the gene trees miss, is open; Theorem 3 holds whatever
  they add.
- **The paper's own questions** (Section 7, Section 5.5): comparing ASTRAL-II with divide-and-conquer
  methods, the effect of short recombination-free loci and of recombination within genes, and
  contracting branches by bootstrap support. They are experimental.

### Simpler proofs

- The worst case with polytomies (E5): counting triples of taxa, one node for each triple of distinct
  taxa in distinct parts, bounds the cost of Eq. (3) on any gene tree by `n(n - 1)(n - 2)` and shows the
  star tree to be the only worst case, more simply than an analysis of the degrees (checked in Lean,
  [`poly_time`](../../AstralII/Method/Polytomies.lean#L728), [`poly_worst_strict`](../../AstralII/Method/Polytomies.lean#L811)).
- The number of updates of Algorithm 2 (`alg2:time`): besides the paper's count of each pair of
  leaves once, an induction on the tree with `C(a + b, 2) = C(a, 2) + C(b, 2) + ab` gives it without
  distinct labels ([`alg2_time_induction`](../../AstralII/Method/Similarity.lean#L171), checked in Lean). It is another argument, not a shorter
  one.

### The formalization

- **Species trees whose unrooted tree is not binary.** Theorems 1 and 3 fail for them (E2); the
  statement to prove is consistency up to resolution (Section 10), for ASTRAL-II's `X`: with
  probability tending to one, every tree that ASTRAL-II returns is a binary resolution of the species
  tree. Its ingredients are in the formalization or in its requirements: the four-taxon probabilities
  of a quartet that the species tree resolves, binary as a rooted tree or not
  ([`External.Allman2011.four_taxon_probs`](../../AstralII/External/Allman2011/FourTaxa.lean#L33)), those of a quartet that it leaves unresolved, `1/3` for each of
  the three gene tree topologies (Allman, Degnan and Rhodes 2011, Section 5; lean4-allman2011's
  [`Allman2011.four_unrootedDist_of_star`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d1e93f071ed26e8deb3360ac50a9c17e4c4fe21c/Allman2011/Nonbinary/FourTaxa.lean#L210)), and every binary rooted gene tree has positive probability, so that `X₀`,
  hence `X`, contains the bipartitions of a binary resolution of the species tree with probability
  tending to one. What remains is the comparison of scores: a binary tree that is not a resolution
  disagrees with the species tree on a resolved quartet, and loses there a margin linear in the
  number of genes, against fluctuations of lower order on the unresolved quartets.
- **Consistency from a weaker hypothesis on `X`.** The proof of Theorem 1 uses `X₀ ⊆ X` only to get
  that `X` contains the species tree's bipartitions with probability tending to one: the formalization
  could state Theorem 1 in that generality, which FASTRAL's theorem uses.
- **ASTRAL's similarity algorithm.** Algorithm 2 with three sides at each node, as ASTRAL's code since
  version 4.6.3, computes the defined similarity for binary gene trees: each quartet tree `lr|xy` is
  counted once, at the median of `l`, `r` and `x`, the node where the path from `x` joins the path
  between `l` and `r`. Its traversal costs order `n³` per gene tree on a caterpillar (E3); the walk
  from each leaf of E3 computes the same matrix in `O(n²)`. Neither is formalized.
- What could move up the collection's tree (lean4-phylogenetics, docs/CONVENTIONS.md, Section 4): the
  facts of [`AstralII/Trees.lean`](../../AstralII/Trees.lean) (the nodes of a binary tree, the node of the star tree), the vertex partition built from three sides
  ([`edge_in_block_of_card_three`](../../AstralII/Background/Tripartitions.lean#L91), [`tripartition_exists`](../../AstralII/Background/Tripartitions.lean#L188)), the restriction of a tree to a set of taxa as
  a tree ([`isUnrootedTree_restrictSplits`](../../AstralII/Method/Additions.lean#L162)), and the count of quartet trees with a given cherry
  ([`card_filter_cherry`](../../AstralII/Method/Similarity.lean#L332)) would fit lean4-phylogenetics; the per-tree weight formula for unrooted gene
  trees ([`card_filter_isAnchoredAt_displays`](../../AstralII/Method/Polytomies.lean#L424)) generalizes lean4-astral's [`Astral.per_tree`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Weights.lean#L629), which is
  stated for binary trees. [`AstralII/Basic/`](../../AstralII/Basic) holds nothing.
- [`AstralII/External/`](../../AstralII/External) holds restatements of the theorems of lean4-astral and lean4-allman2011, and
  the two steps of ASTRAL-I's Theorem 2 for every species tree whose unrooted tree is binary, which
  generalize lean4-astral's [`Astral.unique_max`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Theorem2.lean#L265) and [`Astral.gene_tree_eq`](https://github.com/formal-phylogenetics/lean4-astral/blob/679562c6e88b2831eb649d66f9e80d13d834a812/Astral/Approach/Theorem2.lean#L284) and belong in lean4-astral
  (lean4-phylogenetics, docs/CONVENTIONS.md, Section 4); a formalization of ASTRAL-III, which builds
  on ASTRAL-II, could require this repository for Algorithm 1, the heuristics and Section 3.3.
- The extension of Algorithm 1 to gene trees with polytomies, an algorithm on rooted trees with any
  number of children, would turn the cost of Section 3.3 from a count of Eq. (3)'s terms into the count
  of an algorithm's steps.
- The bound of Kane and Tao on the number of tripartitions would improve Theorem 2's `|X|²` to
  `|X|^1.726`.
