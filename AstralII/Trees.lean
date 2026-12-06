module

public import Astral.Approach.Recursion
public import Phylogenetics.Tree.GeneTree.Basic

/-!
# Trees: rooted gene trees, the nodes of a binary tree, the star tree

Facts about trees that the paper uses without stating them, proved here for its proofs.

* `GeneTree.isBinaryHierarchy_clusters`, `GeneTree.isBinaryTree_unroot`: a rooted gene tree whose
  leaves are the taxa, each once, is a binary hierarchy, and its unrooted tree is binary.
* `vertices_unroot_eq_image`: the nodes of the unrooted tree of a binary hierarchy are its clusters
  other than the root with at least two taxa, each with its children and its complement, distinct
  clusters giving distinct nodes; `card_vertices_of_isBinaryTree`: a binary tree on `n ≥ 2` taxa has
  `n - 2` nodes.
* `starTree`, `isUnrootedTree_starTree`, `vertices_starTree`: the star tree, and its only node.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Rooted gene trees -/

/-- The clusters of a rooted gene tree whose leaves are the taxa, each once, form a binary
hierarchy. -/
theorem GeneTree.isBinaryHierarchy_clusters {g : GeneTree X} (hnd : g.leaves.Nodup)
    (hcov : g.leafSet = univ) : IsBinaryHierarchy g.clusters := by
  sorry

/-- The unrooted tree of a rooted gene tree whose leaves are the taxa, each once, is binary. -/
theorem GeneTree.isBinaryTree_unroot {g : GeneTree X} (hnd : g.leaves.Nodup)
    (hcov : g.leafSet = univ) : IsBinaryTree (unroot g.clusters) :=
  isBinaryTree_iff.2 ⟨_, GeneTree.isBinaryHierarchy_clusters hnd hcov, rfl⟩

/-! ### The nodes of a binary tree -/

/-- The nodes of the unrooted tree of a binary hierarchy are its clusters `K` other than the root
with at least two taxa, each with the partition formed by its children and its complement. -/
theorem vertices_unroot_eq_image {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ #A → #(childClusters H A) = 2) :
    vertices (unroot H) =
      (H.filter fun K => K ≠ univ ∧ 2 ≤ #K).image fun K => insert Kᶜ (childClusters H K) := by
  sorry

/-- Distinct clusters of a hierarchy, other than the root, give distinct nodes. -/
theorem injOn_insert_compl {H : Finset (Finset X)} (hH : IsHierarchy H) :
    Set.InjOn (fun K => insert Kᶜ (childClusters H K))
      ((H.filter fun K => K ≠ univ ∧ 2 ≤ #K : Finset (Finset X)) : Set (Finset X)) := by
  sorry

/-- A binary tree on `n ≥ 2` taxa has `n - 2` nodes. -/
theorem card_vertices_of_isBinaryTree {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hn : 2 ≤ Fintype.card X) : #(vertices T) = Fintype.card X - 2 := by
  sorry

/-! ### The star tree -/

/-- The star tree: the pendant edges only, a single polytomy. -/
def starTree : Finset (Finset X) :=
  univ.image (fun x => ({x} : Finset X)) ∪ univ.image (fun x => ({x} : Finset X)ᶜ)

/-- With at least two taxa, the star tree is an unrooted tree. (With one taxon it holds the empty
set.) -/
theorem isUnrootedTree_starTree (hn : 2 ≤ Fintype.card X) :
    IsUnrootedTree (starTree : Finset (Finset X)) := by
  sorry

/-- With at least three taxa, the star tree has one node, which divides the taxa into
singletons. -/
theorem vertices_starTree (hn : 3 ≤ Fintype.card X) :
    vertices (starTree : Finset (Finset X)) = {univ.image fun x => ({x} : Finset X)} := by
  sorry

end AstralII
