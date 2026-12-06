module

public import AstralII.Background.Theorem1
public import AstralII.Method.Additions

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
* `search_space`: ASTRAL-II searches every tree that ASTRAL-I searches (`search-space`).

## Conventions

* ASTRAL-II returns what ASTRAL returns on its set `X` (`Astral.Returns`): its weights are those of
  the tripartitions, which Algorithm 1 and Eq. (3) compute (`AstralII.alg1_sum`,
  `AstralII.poly_intact`), so its changes to the running time do not change its output.
* Its set `X` is any set that it can search (`AstralII.IsSearchSpace`), for each number of genes and
  each outcome, with any similarity matrix: the heuristics are random.
* The rooted species tree is binary, as in Theorem 1 (`AstralII.theorem1`, whose conventions say
  why, and which cases this leaves out).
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

/-- **Theorem 3** (`thm3`, Section 3.4). Under the multispecies coalescent on a binary species tree,
ASTRAL-II is statistically consistent: whatever sets of bipartitions its heuristics add, with any
similarity matrices, the probability that it returns the unrooted species tree tends to one as the
number of gene trees grows. -/
theorem theorem3 {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) (S : ℕ → Ω → X → X → ℝ) (𝒳 : ℕ → Ω → Finset (Finset (Finset X)))
    (h𝒳 : ∀ k ω, IsSearchSpace (geneTrees G k ω) (S k ω) (𝒳 k ω)) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (𝒳 k ω) (unroot σ.clusters)}) atTop
      (𝓝 1) := by
  -- the set `X` of ASTRAL-II contains the bipartitions of the gene trees, and, since the gene trees
  -- are binary, consists of bipartitions: Theorem 1 applies
  refine theorem1 hσ hG 𝒳 ?_ fun k ω => (h𝒳 k ω).1
  filter_upwards [msc_binary hG] with ω hω k
  exact isBipartition_of_isSearchSpace (fun i => (hω i).2.isUnrootedTree) (h𝒳 k ω)

/-- **A larger search space** (`search-space`, Section 5.1.2: "Note that ASTRAL-II searches a
larger tree space than ASTRAL-I"). Every tree that draws its bipartitions from those of the gene
trees, ASTRAL-I's set `X`, draws them from every set that ASTRAL-II can search. -/
theorem search_space {k : ℕ} {𝒯 : Fin k → Finset (Finset X)} {S : X → X → ℝ}
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : IsSearchSpace 𝒯 S 𝒳) {T : Finset (Finset X)}
    (hT : DrawsFrom T (defaultBipartitions 𝒯)) : DrawsFrom T 𝒳 :=
  fun A hA => h𝒳.1 (hT A hA)

end AstralII
