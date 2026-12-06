module

public import AstralII.Trees

/-!
# UPGMA (Supplementary Table S3)

Mirarab, Warnow 2015, Sections 3.2.1-3.2.3, Algorithm 3 and Supplementary Table S3: "`upgma(S, C)`:
Runs the UPGMA algorithm using similarity matrix `S` on `n` taxa. By default, starts from `n`
singleton clusters, one per taxa, and in each step, combines the two clusters with highest
similarity. The similarity of two clusters is the average similarity between all pairs of leaves
chosen each from one of the two clusters. When `C` is given, instead of starting with `n` singleton
clusters, UPGMA starts by groups defined in `C`." ASTRAL-II adds all the bipartitions of the UPGMA
tree to `X`.

## Main results

* `exists_isUpgmaTree`: UPGMA runs to completion from any partition of the taxa into groups.
* `upgma`: its tree is a rooted tree on the taxa that has the starting groups as clusters, and in
  which every cluster it builds has exactly two children; from the singletons, a binary rooted tree
  (`upgma`).

## Conventions

* A run is a relation (`UpgmaRun`): ties for the highest similarity may be broken in any way. Its
  tree is the set of all the clusters that appear in it, the starting groups included, with the
  singletons.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The similarity of two clusters: the average similarity of the pairs of taxa, one from each. -/
def avgSimilarity (S : X → X → ℝ) (A B : Finset X) : ℝ :=
  (∑ a ∈ A, ∑ b ∈ B, S a b) / (#A * #B)

/-- A run of UPGMA from the clusters `C` that remain to be combined: `UpgmaRun S C H` when the run
ends with the clusters `H`, all the clusters that it builds and those of `C`. While two clusters
remain, it combines two of highest similarity. -/
inductive UpgmaRun (S : X → X → ℝ) : Finset (Finset X) → Finset (Finset X) → Prop
  | done {C : Finset (Finset X)} (hC : #C ≤ 1) : UpgmaRun S C C
  | merge {C H : Finset (Finset X)} {A B : Finset X} (hA : A ∈ C) (hB : B ∈ C) (hAB : A ≠ B)
      (hmax : ∀ A' ∈ C, ∀ B' ∈ C, A' ≠ B' → avgSimilarity S A' B' ≤ avgSimilarity S A B)
      (h : UpgmaRun S (insert (A ∪ B) ((C.erase A).erase B)) H) :
      UpgmaRun S C (insert A (insert B H))

/-- **`upgma(S, C)`** (Table S3): a tree that UPGMA builds from the groups `C`, given by its
clusters: those of a run, with the singletons. -/
def IsUpgmaTree (S : X → X → ℝ) (C : Finset (Finset X)) (H : Finset (Finset X)) : Prop :=
  ∃ H₀, UpgmaRun S C H₀ ∧ H = H₀ ∪ univ.image fun x => ({x} : Finset X)

/-- The groups `C` partition the taxa: they are nonempty, pairwise disjoint, and cover the taxa. -/
structure IsGroups (C : Finset (Finset X)) : Prop where
  nonempty : ∀ A ∈ C, A.Nonempty
  disjoint : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B
  cover : C.sup id = univ

/-- UPGMA runs to completion from any groups. -/
theorem exists_isUpgmaTree (S : X → X → ℝ) (C : Finset (Finset X)) : ∃ H, IsUpgmaTree S C H := by
  sorry

/-- **The UPGMA tree** (`upgma`, Table S3). From groups that partition the (nonempty) taxa, the tree
that UPGMA builds is a rooted tree on the taxa, the groups are among its clusters, and every cluster
that it builds by combining two clusters has exactly two children. From the singletons, it is a
binary rooted tree. -/
theorem upgma (S : X → X → ℝ) [Nonempty X] {C H : Finset (Finset X)} (hC : IsGroups C)
    (hH : IsUpgmaTree S C H) :
    IsHierarchy H ∧ C ⊆ H ∧ ∀ K ∈ H, K ∉ C → 2 ≤ #K → #(childClusters H K) = 2 := by
  sorry

/-- From the singletons, UPGMA builds a binary rooted tree. -/
theorem upgma_singletons (S : X → X → ℝ) [Nonempty X] {H : Finset (Finset X)}
    (hH : IsUpgmaTree S (univ.image fun x => ({x} : Finset X)) H) : IsBinaryHierarchy H := by
  sorry

end AstralII
