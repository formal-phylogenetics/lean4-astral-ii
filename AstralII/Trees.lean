module

public import Astral.Approach.Recursion
public import Phylogenetics.Tree.GeneTree.Basic
public import Phylogenetics.Tree.GeneTree.Quartets
public import Phylogenetics.Tree.Star
public import Phylogenetics.Hierarchy.Counts

/-!
# Trees: rooted gene trees, the nodes of a binary tree, the star tree

Facts about trees that the paper uses without stating them.

* A rooted gene tree whose leaves are the taxa, each once, is a binary hierarchy, and its unrooted
  tree is binary: lean4-phylogenetics's `Phylogenetics.GeneTree.isBinaryHierarchy_clusters` and
  `Phylogenetics.GeneTree.isBinaryTree_unroot_clusters`. The names `GeneTree.*` of this file are
  deprecated aliases of the root's lemmas on gene trees.
* `vertices_unroot_eq_image`: the nodes of the unrooted tree of a binary hierarchy are its clusters
  other than the root with at least two taxa, each with its children and its complement, distinct
  clusters giving distinct nodes; `card_vertices_of_isBinaryTree`: a binary tree on `n ≥ 2` taxa has
  `n - 2` nodes.
* `starTree`, `isUnrootedTree_starTree`, `vertices_starTree`: the star tree, and its only node;
  `starTree_eq`: on at least two taxa it is lean4-phylogenetics's `Phylogenetics.starTree`.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Rooted gene trees -/

omit [Fintype X] in
/-- Each leaf of a gene tree gives a singleton cluster. -/
@[deprecated "use `Phylogenetics.GeneTree.singleton_mem_clusters` with `GeneTree.mem_leafSet`"
  (since := "2026-12-14")]
theorem GeneTree.singleton_mem_clusters {t : GeneTree X} {x : X} (hx : x ∈ t.leaves) :
    {x} ∈ t.clusters :=
  Phylogenetics.GeneTree.singleton_mem_clusters (GeneTree.mem_leafSet.2 hx)

@[deprecated (since := "2026-12-14")] alias GeneTree.nonempty_of_mem_clusters :=
  Phylogenetics.GeneTree.nonempty_of_mem_clusters

@[deprecated (since := "2026-12-14")] alias GeneTree.disjoint_leafSet :=
  Phylogenetics.GeneTree.disjoint_leafSet

@[deprecated (since := "2026-12-14")] alias GeneTree.laminar :=
  Phylogenetics.GeneTree.clusters_laminar

@[deprecated (since := "2026-12-14")] alias GeneTree.isBinaryHierarchy_clusters :=
  Phylogenetics.GeneTree.isBinaryHierarchy_clusters

@[deprecated (since := "2026-12-14")] alias GeneTree.isBinaryTree_unroot :=
  Phylogenetics.GeneTree.isBinaryTree_unroot_clusters

/-! ### The nodes of a binary tree -/

/-- The nodes of the unrooted tree of a binary hierarchy are its clusters `K` other than the root
with at least two taxa, each with the partition formed by its children and its complement. -/
theorem vertices_unroot_eq_image {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ #A → #(childClusters H A) = 2) :
    vertices (unroot H) =
      (H.filter fun K => K ≠ univ ∧ 2 ≤ #K).image fun K => insert Kᶜ (childClusters H K) := by
  ext P
  simp only [vertices, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hP
    obtain ⟨K, hK, hKu, hK2, rfl⟩ := exists_eq_insert_compl hH hbin hP
    exact ⟨K, ⟨hK, hKu, hK2⟩, rfl⟩
  · rintro ⟨K, ⟨hK, hKu, hK2⟩, rfl⟩
    exact hH.isVertexPartition_insert_compl hK hKu hK2

/-- Distinct clusters of a hierarchy, other than the root, give distinct nodes. -/
theorem injOn_insert_compl {H : Finset (Finset X)} (hH : IsHierarchy H) :
    Set.InjOn (fun K => insert Kᶜ (childClusters H K))
      ((H.filter fun K => K ≠ univ ∧ 2 ≤ #K : Finset (Finset X)) : Set (Finset X)) := by
  intro K hK K' hK' h
  simp only [coe_filter, Set.mem_ofPred_eq] at hK hK'
  obtain ⟨hK, hKu, -⟩ := hK
  obtain ⟨hK', hK'u, -⟩ := hK'
  simp only at h
  have h1 : Kᶜ ∈ insert K'ᶜ (childClusters H K') := h ▸ mem_insert_self _ _
  have h2 : K'ᶜ ∈ insert Kᶜ (childClusters H K) := h.symm ▸ mem_insert_self _ _
  by_contra hne
  have hc : Kᶜ ≠ K'ᶜ := fun e => hne (compl_injective e)
  rcases mem_insert.1 h1 with e | h1
  · exact hc e
  rcases mem_insert.1 h2 with e | h2
  · exact hc e.symm
  -- `Kᶜ ⊂ K'` and `K'ᶜ ⊂ K`
  have a1 := (mem_childClusters.1 h1).2.1
  have a2 := (mem_childClusters.1 h2).2.1
  rcases hH.2.2.2 K hK K' hK' with hs | hs | hd
  · refine hK'u (eq_univ_of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · exact hs hx
    · exact a1.subset (mem_compl.2 hx)
  · refine hKu (eq_univ_of_forall fun x => ?_)
    by_cases hx : x ∈ K'
    · exact hs hx
    · exact a2.subset (mem_compl.2 hx)
  · have : K ⊆ K'ᶜ := fun x hx => mem_compl.2 (disjoint_left.1 hd hx)
    exact ssubset_irrefl K (Finset.ssubset_of_subset_of_ssubset this a2)

/-- A binary tree on `n ≥ 2` taxa has `n - 2` nodes. -/
theorem card_vertices_of_isBinaryTree {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hn : 2 ≤ Fintype.card X) : #(vertices T) = Fintype.card X - 2 := by
  obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
  have hb := isBinaryHierarchy_iff_card_childClusters.1 hH
  rw [vertices_unroot_eq_image hb.1 hb.2, card_image_of_injOn (injOn_insert_compl hb.1)]
  have htot := counts_card_eq hH
  -- the clusters with at most one taxon are the singletons
  have hsing : H.filter (fun K => ¬ 2 ≤ #K) = univ.image fun x => ({x} : Finset X) := by
    ext K
    simp only [mem_filter, mem_image, mem_univ, true_and, not_le]
    constructor
    · rintro ⟨hK, h1⟩
      obtain ⟨x, hx⟩ := hb.1.2.2.1 K hK
      exact ⟨x, (eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy =>
        card_le_one.1 (by omega) y hy x hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨hb.1.2.1 x, by simp⟩
  have hcs : #(H.filter fun K => ¬ 2 ≤ #K) = Fintype.card X := by
    rw [hsing, card_image_of_injective _ singleton_injective, card_univ]
  have hsplit := card_filter_add_card_filter_not (s := H) (fun K => 2 ≤ #K)
  have huniv : univ ∈ H.filter fun K => 2 ≤ #K := mem_filter.2 ⟨hb.1.1, by rwa [card_univ]⟩
  have herase : H.filter (fun K => K ≠ univ ∧ 2 ≤ #K) = (H.filter fun K => 2 ≤ #K).erase univ := by
    ext K
    simp only [mem_filter, mem_erase]
    tauto
  rw [herase, card_erase_of_mem huniv]
  omega

/-! ### The star tree -/

/-- The star tree: the pendant edges only, a single polytomy. -/
def starTree : Finset (Finset X) :=
  univ.image (fun x => ({x} : Finset X)) ∪ univ.image (fun x => ({x} : Finset X)ᶜ)

/-- With at least two taxa, the star tree is lean4-phylogenetics's star tree
`Phylogenetics.starTree`, whose sides are those of the singletons and their complements that are
nonempty and proper. -/
theorem starTree_eq (hn : 2 ≤ Fintype.card X) :
    (starTree : Finset (Finset X)) = Phylogenetics.starTree X :=
  (starTree_eq_of_two_le hn).symm

/-- With at least two taxa, the star tree is an unrooted tree. (With one taxon it holds the empty
set.) -/
theorem isUnrootedTree_starTree (hn : 2 ≤ Fintype.card X) :
    IsUnrootedTree (starTree : Finset (Finset X)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  rw [starTree_eq hn]
  exact Phylogenetics.isUnrootedTree_starTree

/-- With at least three taxa, the star tree has one node, which divides the taxa into
singletons. -/
theorem vertices_starTree (hn : 3 ≤ Fintype.card X) :
    vertices (starTree : Finset (Finset X)) = {univ.image fun x => ({x} : Finset X)} := by
  have hmem : ∀ {A}, A ∈ (starTree : Finset (Finset X)) ↔ (∃ x, A = {x}) ∨ ∃ x, A = {x}ᶜ := by
    intro A
    simp only [starTree, mem_union, mem_image, mem_univ, true_and]
    constructor <;> rintro (⟨x, h⟩ | ⟨x, h⟩) <;> first
      | exact Or.inl ⟨x, h.symm⟩ | exact Or.inr ⟨x, h.symm⟩
  ext P
  simp only [vertices, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hP
    -- no block is the complement of a singleton: the other blocks would lie in one taxon
    have hU := isUnrootedTree_starTree (X := X) (by omega)
    have hno : ∀ B ∈ P, ∀ x, B ≠ {x}ᶜ := by
      rintro B hB x rfl
      obtain ⟨D, hD, hDB, -⟩ := TreeMetric.exists_block_ne hP {x}ᶜ {x}ᶜ
      obtain ⟨E, hE, hEB, hED⟩ := TreeMetric.exists_block_ne hP {x}ᶜ D
      have hx : ∀ {F}, F ∈ P → F ≠ {x}ᶜ → x ∈ F := fun {F} hF hFB => by
        obtain ⟨y, hy⟩ := hU.nonempty_of_mem (hP.mem F hF)
        have h := disjoint_left.1 (hP.pairwiseDisjoint _ hF _ hB hFB) hy
        rw [mem_compl, not_not, mem_singleton] at h
        exact h ▸ hy
      exact hED (TreeMetric.eq_of_mem_block hP hE hD (hx hE hEB) (hx hD hDB))
    ext B
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hB
      rcases hmem.1 (hP.mem B hB) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨x, rfl⟩
      · exact absurd rfl (hno _ hB x)
    · rintro ⟨x, rfl⟩
      obtain ⟨B, hB, hxB⟩ := hP.exists_mem_block x
      rcases hmem.1 (hP.mem B hB) with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rwa [← mem_singleton.1 hxB] at hB
      · exact absurd rfl (hno _ hB y)
  · rintro rfl
    refine ⟨fun B hB => ?_, fun B hB C hC hBC => ?_, ?_, ?_, fun C hC => ?_⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hB
      exact hmem.2 (Or.inl ⟨x, rfl⟩)
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hB
      obtain ⟨y, -, rfl⟩ := mem_image.1 hC
      exact disjoint_singleton.2 fun e => hBC (by rw [e])
    · ext x
      simp only [mem_sup, mem_image, mem_univ, true_and, id, iff_true]
      exact ⟨{x}, ⟨x, rfl⟩, mem_singleton_self x⟩
    · rw [card_image_of_injective _ singleton_injective, card_univ]
      exact hn
    · rcases hmem.1 hC with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨{x}, mem_image_of_mem _ (mem_univ x), Subset.rfl⟩
      · exact Or.inr ⟨{x}, mem_image_of_mem _ (mem_univ x), by rw [compl_compl]⟩

end AstralII
