module

public import Astral.Approach.Theorem2
public import Astral.Approach.RunningTime

/-!
# Mirarab et al. 2014: the recursion, Theorems 1 and 2

The results of ASTRAL (Mirarab et al., Bioinformatics 30(17) 2014, i541-i548, Section 2 and
Supplement, Section 1) on its dynamic program, its running time and its statistical consistency
that ASTRAL-II's proofs use, in that paper's terms, proved from lean4-astral's theorems. Each carries
the label of that theorem's row in lean4-astral's routes file, prefixed with `astral:`.

* `astralValue_eq_sup_nodeCount`: what the recursion computes (`astral:C-meaning`).
* `final_score`: the total support of a rooted binary tree is twice its score
  (`astral:final-score`).
* `theorem1`: ASTRAL solves MQSST (`astral:thm1`).
* `supp_theorem1`, `theorem1_time`: ASTRAL's operation counts (`astral:supp:thm1`,
  `astral:thm1:time`).
* `unique_max`, `gene_tree_eq`, `theorem2_default`: the steps of Theorem 2 and Theorem 2 in default
  mode (`astral:thm2:unique`, `astral:thm2:gene-tree`, `astral:thm2`).
-/

@[expose] public noncomputable section

namespace External.Mirarab2014

open Finset Phylogenetics Astral MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **What the recursion computes** (`astral:C-meaning`, Mirarab et al. 2014, Section 2). If `A`
has a rooted binary tree with clusters in `X*`, then `C(A)` is the largest total support
`∑_q m(q, T_A) · weight(q)` of such a tree, and a tree that backtracking produces attains it. -/
theorem astralValue_eq_sup_nodeCount (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X))
    {A : Finset X} (h : ∃ R, IsBinaryClusterTree 𝒞 A R) :
    (∃ R, IsBinaryClusterTree 𝒞 A R ∧
        astralValue w 𝒞 A = ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ)) ∧
      ∀ R, IsBinaryClusterTree 𝒞 A R →
        ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 A :=
  Astral.astralValue_eq_sup_nodeCount w 𝒞 h

/-- **The final score** (`astral:final-score`, Mirarab et al. 2014, Section 2). A rooted binary
tree on all the species has total support twice its score, and the value `C(S)` of the recursion is
twice the score of a tree that backtracking produces. -/
theorem final_score (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) :
    (∀ R, IsBinaryClusterTree 𝒞 univ R →
      ∑ s, (nodeCount R s : ℝ) * w s = 2 * quartetSupport w (unroot R)) ∧
    ∀ R, IsTraceback w 𝒞 univ R →
      astralValue w 𝒞 univ = ((2 * quartetSupport w (unroot R) : ℝ) : WithBot ℝ) :=
  Astral.final_score w 𝒞

/-- **Theorem 1** (`astral:thm1`, Mirarab et al. 2014, Section 2). If some binary tree draws its
bipartitions from `𝒳`, ASTRAL returns a tree, and every tree it can return is an optimal solution of
MQSST. -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) (hfeas : ∃ T, IsBinaryTree T ∧ DrawsFrom T 𝒳) :
    (∃ T, IsAstralOutput 𝒯 𝒳 T) ∧ ∀ T, IsAstralOutput 𝒯 𝒳 T → IsMQSSTOptimal 𝒯 𝒳 T :=
  Astral.theorem1 𝒯 h𝒳 hfeas

/-- **Theorem 1 of the supplement** (`astral:supp:thm1`, Mirarab et al. 2014, Supplement,
Section 1). With `x` bipartitions in `𝒳`, `k ≥ 1` binary gene trees and `n` species: step 1 takes
at most `6nx²` operations and yields at most `6x²` allowed tripartitions, the gene trees have at most
`kn` nodes, step 3 takes at most `6x²` operations, and the total is at most `18 n² k x²`. -/
theorem supp_theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    tripartitionOperations (sides 𝒳) ≤ 6 * Fintype.card X * #𝒳 ^ 2 ∧
      #(allowedTripartitions (sides 𝒳)) ≤ 6 * #𝒳 ^ 2 ∧
      ∑ i, #(vertices (𝒯 i)) ≤ k * Fintype.card X ∧
      recursionOperations (sides 𝒳) ≤ 6 * #𝒳 ^ 2 ∧
      astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * k * #𝒳 ^ 2 :=
  Astral.supp_theorem1 𝒯 h𝒯 hk h𝒳

/-- **Theorem 1, its running time** (`astral:thm1:time`, Mirarab et al. 2014, Section 2). ASTRAL
runs in `O(n²x²k)` time: at most `18 n² x² k` operations, for `k ≥ 1` binary gene trees. -/
theorem theorem1_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * #𝒳 ^ 2 * k :=
  Astral.theorem1_time 𝒯 h𝒯 hk h𝒳

/-- **The unique maximum** (`astral:thm2:unique`, Mirarab et al. 2014, proof of Theorem 2). With
probability tending to one (almost surely, for all large `k`), the unrooted species tree has a larger
score than every other binary tree. -/
theorem unique_max {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    (∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
      score (geneTrees G k ω) T < score (geneTrees G k ω) (unroot σ.clusters)) ∧
    Tendsto (fun k => P {ω | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
      score (geneTrees G k ω) T < score (geneTrees G k ω) (unroot σ.clusters)}) atTop (𝓝 1) :=
  Astral.unique_max hσ hG

/-- **A gene tree with the topology of the species tree** (`astral:thm2:gene-tree`, Mirarab et al.
2014, proof of Theorem 2). Almost surely, for all large `k`, one of the first `k` gene trees has the
unrooted topology of the species tree, so that the bipartitions of the gene trees hold all of its
bipartitions. -/
theorem gene_tree_eq {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    (∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ i < k, unroot (G i ω) = unroot σ.clusters) ∧
    Tendsto (fun k => P {ω | ∃ i < k, unroot (G i ω) = unroot σ.clusters}) atTop (𝓝 1) ∧
      ∀ k ω, (∃ i < k, unroot (G i ω) = unroot σ.clusters) →
        DrawsFrom (unroot σ.clusters) (defaultBipartitions (geneTrees G k ω)) :=
  Astral.gene_tree_eq hσ hG

/-- **Theorem 2, the default mode** (`astral:thm2`, Mirarab et al. 2014, Section 2). ASTRAL run with
the bipartitions of the input gene trees is a statistically consistent estimator of the unrooted
species tree topology under the multispecies coalescent. -/
theorem theorem2_default {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (defaultBipartitions (geneTrees G k ω))
      (unroot σ.clusters)}) atTop (𝓝 1) :=
  Astral.theorem2_default hσ hG

end External.Mirarab2014
