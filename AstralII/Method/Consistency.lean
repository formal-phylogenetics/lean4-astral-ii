module

public import AstralII.Background.Theorem1
public import AstralII.Method.Additions
public import AstralII.Method.Polytomies

/-!
# Section 3.4: Theorem 3, the statistical consistency of ASTRAL-II

Mirarab, Warnow 2015, Section 3.4, Theorem 3: "ASTRAL-II is statistically consistent under the
multi-species coalescent model." Proof: "The changes made to ASTRAL-I to develop ASTRAL-II affect the
running time, enlarge the search space and allow it to analyze gene trees with polytomies. Under the
multi-species coalescent model, all gene trees are binary. As shown in Theorem 1, as long as the set
`X` contains all the bipartitions in the input gene trees, ASTRAL is statistically consistent."

## Main results

* `msc_binary`: under the multispecies coalescent, all gene trees are binary, almost surely
  (`msc:binary`).
* `theorem3`: ASTRAL-II is statistically consistent, whatever its heuristics add to `X` (`thm3`).
* `poly_astral`: with gene trees that have polytomies, ASTRAL-II still solves MQSST (`poly:astral`).
* `search_space`: ASTRAL-II searches every tree that ASTRAL-I searches (`search-space`).

## Conventions

* ASTRAL-II returns what ASTRAL returns on its set `X` (`Astral.Returns`): its weights are those of
  the tripartitions, which Algorithm 1 and Eq. (3) compute (`AstralII.alg1_sum`,
  `AstralII.poly_intact`), so its changes to the running time do not change its output.
* Its set `X` is any set that it can search (`AstralII.IsSearchSpace`), for each number of genes and
  each outcome, with any similarity matrix: the heuristics are random.
* The unrooted species tree is binary, as in Theorem 1 (`AstralII.theorem1`, whose conventions say
  why the hypothesis cannot be weakened).
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Binary gene trees** (`msc:binary`, Section 3.4: "Under the multi-species coalescent model, all
gene trees are binary"). Almost surely, all the gene trees are binary rooted trees on the taxa, so
their unrooted trees are binary. -/
theorem msc_binary {σ : SpeciesTree X} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)} (hG : IsMSCSample σ P G) :
    ∀ᵐ ω ∂P, ∀ i, IsBinaryHierarchy (G i ω) ∧ IsBinaryTree (unroot (G i ω)) := by
  filter_upwards [ae_isBinaryHierarchy hG] with ω hω i
  exact ⟨hω i, isBinaryTree_iff.2 ⟨_, hω i, rfl⟩⟩

/-- **Theorem 3** (`thm3`, Section 3.4). Under the multispecies coalescent on a species tree whose
unrooted tree is binary, ASTRAL-II is statistically consistent: whatever sets of bipartitions its
heuristics add, with any similarity matrices, the probability that it returns the unrooted species
tree tends to one as the number of gene trees grows. -/
theorem theorem3 {σ : SpeciesTree X} (hσ : IsBinaryTree (unroot σ.clusters)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) (S : ℕ → Ω → X → X → ℝ) (𝒳 : ℕ → Ω → Finset (Finset (Finset X)))
    (h𝒳 : ∀ k ω, IsSearchSpace (geneTrees G k ω) (S k ω) (𝒳 k ω)) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (𝒳 k ω) (unroot σ.clusters)}) atTop
      (𝓝 1) := by
  -- the set `X` of ASTRAL-II contains the bipartitions of the gene trees and, since the gene trees
  -- are trees (binary ones, under the coalescent), consists of bipartitions: Theorem 1 applies
  refine theorem1 hσ hG 𝒳 ?_ fun k ω => (h𝒳 k ω).1
  filter_upwards [msc_binary hG] with ω hω k
  exact isBipartition_of_isSearchSpace (fun i => (hω i).2.isUnrootedTree) (h𝒳 k ω)

/-- **ASTRAL-II on gene trees with polytomies** (`poly:astral`, Section 3.3: "all the algorithmic
assumptions of ASTRAL remain intact, as long as for each degree `d` node in an input gene tree, we
treat it as a collection of `C(d, 3)` tripartitions"). For unrooted gene trees, binary or not: Eq. (3)
at their nodes gives the weights of the tripartitions (`AstralII.poly_intact`); and ASTRAL's dynamic
program, with these weights, solves MQSST: if some binary tree draws its bipartitions from `X`, it
returns a tree, and every tree it can return is a binary tree drawing its bipartitions from `X` whose
quartet trees are induced by the most gene trees, the unresolved quartets of the gene trees counting
for nothing (`External.Mirarab2014.theorem1`). In the formalization the dynamic program takes the
weights of the tripartitions from their definition, so the two parts are proved independently; the
first says that ASTRAL-II's computation gives those weights. -/
theorem poly_astral {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b)
    (hfeas : ∃ T, IsBinaryTree T ∧ DrawsFrom T 𝒳) :
    (∀ A₁ A₂ A₃ : Finset X, Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ →
      tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ =
        ∑ i, ∑ P ∈ vertices (𝒯 i), (qiNode A₁ A₂ A₃ P : ℝ)) ∧
    (∃ T, IsAstralOutput 𝒯 𝒳 T) ∧ ∀ T, IsAstralOutput 𝒯 𝒳 T → IsMQSSTOptimal 𝒯 𝒳 T :=
  ⟨fun _ _ _ h₁₂ h₁₃ h₂₃ => poly_intact 𝒯 h𝒯 h₁₂ h₁₃ h₂₃,
    External.Mirarab2014.theorem1 𝒯 h𝒳 hfeas⟩

/-- **A larger search space** (`search-space`, Section 5.1.2: "Note that ASTRAL-II searches a
larger tree space than ASTRAL-I"). Every tree that draws its bipartitions from those of the gene
trees, ASTRAL-I's set `X`, draws them from every set that ASTRAL-II can search. -/
theorem search_space {k : ℕ} {𝒯 : Fin k → Finset (Finset X)} {S : X → X → ℝ}
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : IsSearchSpace 𝒯 S 𝒳) {T : Finset (Finset X)}
    (hT : DrawsFrom T (defaultBipartitions 𝒯)) : DrawsFrom T 𝒳 :=
  fun A hA => h𝒳.1 (hT A hA)

end AstralII
