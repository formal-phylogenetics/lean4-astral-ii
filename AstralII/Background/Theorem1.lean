module

public import AstralII.Background.Score

/-!
# Theorem 1: consistency with any set `X` that contains the bipartitions of the gene trees

Mirarab, Warnow 2015, Section 2, Theorem 1: "Let `X₀` denote the set of bipartitions found in the
input gene trees. If `X₀ ⊆ X`, then using ASTRAL with the set `X` is statistically consistent under
the multi-species coalescent model." The paper's argument: Mirarab et al. (2014a) proved ASTRAL
consistent with `X = X₀`, and "the proof relies only on the fact that the set `X` contain all the
bipartitions in the input gene trees". The formal proof is that proof, with `X` in place of `X₀`:
with probability tending to one the unrooted species tree has the largest score among binary trees
(`External.Mirarab2014.unique_max`), one of the gene trees has its topology, so that `X₀ ⊆ X`
holds its bipartitions (`External.Mirarab2014.gene_tree_eq`), and ASTRAL with `X` returns an
optimal solution of MQSST (`External.Mirarab2014.theorem1`).

## Conventions

* The set `X` may depend on the gene trees and on any other randomness: it is a family
  `𝒳 k ω` of sets, one for each number `k` of genes and each outcome `ω`, with `X₀ ⊆ 𝒳 k ω` for
  the first `k` gene trees of `ω`, which consists of bipartitions almost surely. (The bipartitions
  `X₀` of the gene trees are bipartitions when the gene trees are trees, which holds almost
  surely.)
* Statistical consistency is as in ASTRAL-I (`Astral.theorem2_default`): the probability that ASTRAL
  returns the unrooted species tree, whatever its rule for breaking ties, tends to one.
* The rooted species tree is binary, as in lean4-astral's formalization of ASTRAL-I's Theorem 2,
  whose steps the proof uses. Some hypothesis of this kind is needed: ASTRAL returns binary trees,
  so it cannot return a species tree whose unrooted tree is not binary. The hypothesis is stronger
  than that: it also excludes a rooted species tree whose root has three children and whose unrooted
  tree is binary, for which consistency also holds but is not proved here.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **ASTRAL returns binary trees** (`thm1:binary`). Every tree that ASTRAL can return is binary: a
species tree whose unrooted tree is not binary is never returned, so Theorems 1 and 3 need a binary
species tree. -/
theorem returns_isBinaryTree {k : ℕ} {𝒯 : Fin k → Finset (Finset X)}
    {𝒳 : Finset (Finset (Finset X))} {T : Finset (Finset X)} (h : Returns 𝒯 𝒳 T) :
    IsBinaryTree T := by
  obtain ⟨⟨T', R, hR, rfl⟩, hall⟩ := h
  rw [← hall _ ⟨R, hR, rfl⟩]
  exact hR.spec.1.isBinaryTree_unroot

/-- **Theorem 1** (`thm1`, Section 2). Under the multispecies coalescent on a binary species tree,
ASTRAL run with any sets of bipartitions `X` that contain the bipartitions `X₀` of the input gene
trees is statistically consistent: the probability that it returns the unrooted species tree tends
to one as the number of gene trees grows. -/
theorem theorem1 {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) (𝒳 : ℕ → Ω → Finset (Finset (Finset X)))
    (h𝒳 : ∀ᵐ ω ∂P, ∀ k, ∀ b ∈ 𝒳 k ω, IsBipartition b)
    (h₀ : ∀ k ω, defaultBipartitions (geneTrees G k ω) ⊆ 𝒳 k ω) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (𝒳 k ω) (unroot σ.clusters)}) atTop
      (𝓝 1) := by
  have hTs : IsBinaryTree (unroot σ.clusters) :=
    isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩
  have hgene := External.Mirarab2014.gene_tree_eq hσ hG
  refine tendsto_measure_of_ae_eventually ?_
  filter_upwards [(External.Mirarab2014.unique_max hσ hG).1, hgene.1, h𝒳] with ω hω hω' h𝒳ω
  filter_upwards [hω, hω'] with k hk hk'
  -- one gene tree has the species tree's topology, so `X₀ ⊆ X` holds all its bipartitions
  have hdraw : DrawsFrom (unroot σ.clusters) (𝒳 k ω) := fun A hA =>
    h₀ k ω (hgene.2.2 k ω hk' A hA)
  -- ASTRAL with `X` returns an optimal solution of MQSST, and the species tree is the only one
  obtain ⟨hex, hopt⟩ := External.Mirarab2014.theorem1 (geneTrees G k ω) (h𝒳ω k) ⟨_, hTs, hdraw⟩
  refine ⟨hex, fun T hT => ?_⟩
  by_contra hne
  have hO := hopt T hT
  have hlt := hk T hO.isBinaryTree hne
  have hle := hO.le _ hTs hdraw
  linarith

end AstralII
