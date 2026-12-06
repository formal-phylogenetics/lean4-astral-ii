# Mirarab et al. 2014: ASTRAL

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30(17) (2014) i541-i548,
[doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462), with its
Supplementary Material.

ASTRAL-II is a new version of ASTRAL, and its Section 2 recalls ASTRAL-I. The paper's proofs use
ASTRAL-I's results below. The repository
[lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) formalizes ASTRAL-I, and this
repository requires it (commit `c111153`). Each statement here is in ASTRAL-I's terms, with the
definitions of lean4-astral and lean4-phylogenetics, and is proved by the corresponding theorem of
lean4-astral; its docstring carries the label of that theorem's row in lean4-astral's routes file,
prefixed with `astral:`.

| Statement | ASTRAL-I | Proved by | Used for |
| --- | --- | --- | --- |
| `lemma1` | Supplement, Lemma 1: a quartet tree induced by an unrooted tree maps to exactly two of its nodes | [`Astral.lemma1`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Tripartitions.lean#L167) | the score from the nodes (`wq-half`) |
| `node_count`, `two_mul_F` | Section 2 and Supplement: the quartet trees of a node number `F(a, b, c) = abc(a + b + c - 3)/2` | [`Astral.node_count`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Tripartitions.lean#L456), [`Astral.two_mul_F`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Tripartitions.lean#L310) | `F`, `node-quartets` |
| `qi_eq_card`, `qi_ne_card_anchoredAt_both` | Supplement: what `QI` counts, and that it is not the number of quartet trees mapped to both nodes | [`Astral.qi_eq_card`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Weights.lean#L600), [`Astral.qi_ne_card_anchoredAt_both`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Weights.lean#L638) | Eq. (1) (`eq1:count`, `eq1:shared`) |
| `supp_W` | Supplement: the weight of a tripartition from the nodes of binary gene trees | [`Astral.supp_W`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Weights.lean#L749) | Eq. (2) (`eq2`) |
| `astralValue_eq_sup_nodeCount` | Section 2: what the recursion computes | [`Astral.astralValue_eq_sup_nodeCount`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Recursion.lean#L655) | `dp` |
| `final_score` | Section 2: the total support of a rooted binary tree is twice its score | [`Astral.final_score`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Recursion.lean#L730) | stated for reference |
| [`AstralII.theorem1`](../../Background/Theorem1.lean#L57) | Theorem 1: ASTRAL solves MQSST | [`Astral.theorem1`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem1.lean#L38) | Theorem 1 of ASTRAL-II |
| `supp_theorem1`, `theorem1_time` | Supplement, Theorem 1, and Theorem 1's running time | [`Astral.supp_theorem1`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/RunningTime.lean#L158), [`Astral.theorem1_time`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/RunningTime.lean#L277) | the running times (`astral1:w-time`, `abs:time`) |
| `unique_max`, `gene_tree_eq`, `theorem2_default` | Theorem 2, its two steps and the default mode | [`Astral.unique_max`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem2.lean#L297), [`Astral.gene_tree_eq`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem2.lean#L316), [`Astral.theorem2_default`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem2.lean#L356) | Theorem 1 of ASTRAL-II |

ASTRAL-II's Theorem 1 reruns the proof of ASTRAL-I's Theorem 2 with a larger set of bipartitions,
which is why it uses the two steps of that proof rather than its statement.
