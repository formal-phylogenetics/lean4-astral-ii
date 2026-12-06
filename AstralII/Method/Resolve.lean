module

public import AstralII.Method.Weight

/-!
# Resolving a polytomy, and pectinate trees (Supplementary Table S3)

Mirarab, Warnow 2015, Section 3.2.2, Algorithm 3 and Supplementary Table S3.

* "`randSample(p)`: Selects a random taxon from each partition defined by the node `p`."
* "`resolve(p, r)`: The input `p` is a node in an unrooted tree with leaf set `L`, and `r` is an
  unrooted tree on `L₀ ⊂ L` such that `L₀` contains exactly one leaf from each partition defined by
  `p`. Note that the tree `r` will be compatible with the tree that includes `p`. Every bipartition
  in `r` defines a further resolution of `p`. This function resolves `p` according to `r` and returns
  the results."
* "`pectinate(O)`: `O` is an ordered list of taxa. This function returns a pectinate unrooted tree
  based on `O`. For example, for `O = (a, d, e, c, b)`, the results is `(a, (d, (e, (c, b))))`."
* "`sortBy(S, s, sample)`: Sorts a list of taxa `s` based on their decreasing similarity to
  `sample` and according to the similarity matrix `S`", with the roles of `s` and `sample`
  exchanged: Algorithm 3's caption reads "sortBy sorts a list of taxa based on their decreasing
  similarity to a given taxon", and Section 3.2.2 "for each subsampled taxon `x`, we resolve the
  polytomy as a pectinate tree by sorting the remaining taxa according to their similarity with `x`
  (in decreasing order)". The list holds the taxa of the sample, those other than `s` by decreasing
  similarity to `s`; the paper does not say where `s` itself stands, and it may stand anywhere.

## Main results

* `resolve_compatible`: the tree `T` restricted to a sample of its node `P` has only trivial splits,
  so every tree on the sample is compatible with it (`resolve:compatible`).
* `resolveNode_isResolutionOf`: resolving `P` according to a tree on the sample gives an unrooted
  tree that contains `T` (`resolve`).
* `resolveNode_restrict`: that tree induces `r` on the sample, and its sides not in `T` are unions
  of parts of `P` (`resolve:according`).
* `pectinate_example`, `pectinate_isBinaryTree`: the example of Table S3, and the pectinate tree of
  a list of distinct taxa is a binary tree (`pectinate`).

## Conventions

* A sample of the node `P` is a set `L₀` of taxa meeting each part of `P` in exactly one taxon. A
  tree on the sample is a tree on the subtype `L₀`.
* `resolveNode T P r` adds to `T`, for each side `S` of `r`, the union of the parts of `P` whose sampled
  taxon is in `S`.
* `pectinate x xs` is the pectinate rooted tree on the list `x :: xs`; its unrooted tree is
  `unroot (pectinate x xs).clusters`.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `randSample(p)`: the set `L₀` meets each part of the node `P` in exactly one taxon. -/
def IsSample (P : Finset (Finset X)) (L₀ : Finset X) : Prop :=
  ∀ B ∈ P, #(B ∩ L₀) = 1

/-- The side of `resolve(p, r)` for a side `S` of `r`: the union of the parts of `P` whose sampled
taxon is in `S`. -/
def liftSide (P : Finset (Finset X)) {L₀ : Finset X} (S : Finset L₀) : Finset X :=
  (P.filter fun B => ∃ x ∈ S, (x : X) ∈ B).sup id

/-- **`resolve(p, r)`** (Table S3): the tree `T` with its node `P` resolved according to the tree
`r` on a sample of `P`. -/
def resolveNode (T P : Finset (Finset X)) {L₀ : Finset X} (r : Finset (Finset L₀)) :
    Finset (Finset X) :=
  T ∪ r.image (liftSide P)

/-- **The tree `r` is compatible with the tree of `p`** (`resolve:compatible`, Table S3: "Note that
the tree `r` will be compatible with the tree that includes `p`"). Every split of an unrooted tree
`T` meets a sample of its node `P` in at most one taxon on one of its sides: `T` restricted to the
sample is the star tree, which every tree on the sample refines. -/
theorem resolve_compatible {T P : Finset (Finset X)} (hP : P ∈ vertices T) {L₀ : Finset X}
    (hL₀ : IsSample P L₀) : ∀ A ∈ T, #(A ∩ L₀) ≤ 1 ∨ #(Aᶜ ∩ L₀) ≤ 1 := by
  have hV : IsVertexPartition T P := (mem_filter.1 hP).2
  intro A hA
  rcases hV.edge_in_block A hA with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
  · exact Or.inl ((card_le_card (inter_subset_inter_right hAB)).trans (hL₀ B hB).le)
  · exact Or.inr ((card_le_card (inter_subset_inter_right hAB)).trans (hL₀ B hB).le)

/-- Two blocks of a vertex partition that share a taxon are equal. -/
theorem eq_of_mem_block {T P : Finset (Finset X)} (hP : IsVertexPartition T P)
    {B B' : Finset X} (hB : B ∈ P) (hB' : B' ∈ P) {z : X} (hz : z ∈ B) (hz' : z ∈ B') :
    B = B' := by
  by_contra h
  exact disjoint_left.1 (hP.pairwiseDisjoint B hB B' hB' h) hz hz'

/-- Lifting a side of a tree on a sample of the node `P` takes its preimage under the map `f` that
sends each taxon to the sampled taxon of its block: `f` fixes the sample and is constant on each
block. -/
theorem exists_liftSide_eq_filter {T P : Finset (Finset X)} (hP : IsVertexPartition T P)
    {L₀ : Finset X} (hL₀ : IsSample P L₀) :
    ∃ f : X → L₀, (∀ y : L₀, f y = y) ∧ (∀ B ∈ P, ∀ z ∈ B, ∀ z' ∈ B, f z = f z') ∧
      ∀ S : Finset L₀, liftSide P S = univ.filter fun z => f z ∈ S := by
  have hex : ∀ z : X, ∃ y : L₀, ∃ B ∈ P, z ∈ B ∧ (y : X) ∈ B := by
    intro z
    obtain ⟨B, hB, hzB⟩ := hP.exists_mem_block z
    obtain ⟨y, hy⟩ := card_eq_one.1 (hL₀ B hB)
    have hyB : y ∈ B ∩ L₀ := hy ▸ mem_singleton_self y
    exact ⟨⟨y, (mem_inter.1 hyB).2⟩, B, hB, hzB, (mem_inter.1 hyB).1⟩
  choose f B hB hzB hfB using hex
  have huniq : ∀ C ∈ P, ∀ y y' : L₀, (y : X) ∈ C → (y' : X) ∈ C → y = y' := fun C hC y y' hy hy' =>
    Subtype.ext (card_le_one.1 (hL₀ C hC).le _ (mem_inter.2 ⟨hy, y.2⟩) _ (mem_inter.2 ⟨hy', y'.2⟩))
  have hblock : ∀ C ∈ P, ∀ z ∈ C, (f z : X) ∈ C := by
    intro C hC z hz
    rw [eq_of_mem_block hP hC (hB z) hz (hzB z)]
    exact hfB z
  refine ⟨f, fun y => huniq (B y) (hB y) _ _ (hfB y) (hzB y),
    fun C hC z hz z' hz' => huniq C hC _ _ (hblock C hC z hz) (hblock C hC z' hz'), fun S => ?_⟩
  ext z
  simp only [liftSide, mem_sup, mem_filter, id, mem_univ, true_and]
  constructor
  · rintro ⟨C, ⟨hC, x, hxS, hxC⟩, hzC⟩
    rw [huniq C hC _ _ (hblock C hC z hzC) hxC]
    exact hxS
  · exact fun h => ⟨B z, ⟨hB z, f z, h, hfB z⟩, hzB z⟩

/-- **Resolving a polytomy** (`resolve`, Table S3: "Every bipartition in `r` defines a further
resolution of `p`. This function resolves `p` according to `r`"). For a node `P` of an unrooted tree
`T`, a sample `L₀` of `P` and an unrooted tree `r` on the sample, `resolve(p, r)` is an unrooted tree
that contains `T`: a resolution of `T`. It resolves `P` according to `r`: it induces `r` on the
sample, and its new sides are unions of parts of `P` (`resolveNode_restrict`). -/
theorem resolveNode_isResolutionOf {T P : Finset (Finset X)} (hT : IsUnrootedTree T) (hP : P ∈ vertices T)
    {L₀ : Finset X} (hL₀ : IsSample P L₀) {r : Finset (Finset L₀)} (hr : IsUnrootedTree r) :
    IsResolutionOf (resolveNode T P r) T := by
  have hV : IsVertexPartition T P := (mem_filter.1 hP).2
  refine ⟨?_, subset_union_left⟩
  obtain ⟨f, hfid, hfB, hlift⟩ := exists_liftSide_eq_filter hV hL₀
  have hX : 2 ≤ Fintype.card X := by
    obtain ⟨B, hB⟩ : P.Nonempty := card_pos.1 (by have := hV.three_le; omega)
    exact hT.two_le_card_of_mem (hV.mem B hB)
  have hSF := hT.isSplitFamily hX
  rw [isUnrootedTree_iff hX]
  have hLc : ∀ S : Finset L₀,
      (univ.filter fun z => f z ∈ S)ᶜ = univ.filter fun z => f z ∈ Sᶜ := by
    intro S
    ext z
    simp
  have hLne : ∀ S : Finset L₀, S.Nonempty → (univ.filter fun z => f z ∈ S).Nonempty := by
    rintro S ⟨y, hy⟩
    exact ⟨y, by simp [hfid, hy]⟩
  have hcompT : ∀ A ∈ T, ∀ S : Finset L₀, A ⊆ (univ.filter fun z => f z ∈ S) ∨
      (univ.filter fun z => f z ∈ S) ⊆ A ∨ Disjoint A (univ.filter fun z => f z ∈ S) ∨
      A ∪ (univ.filter fun z => f z ∈ S) = univ := by
    intro A hA S
    have hblk : ∀ B ∈ P, B ⊆ (univ.filter fun z => f z ∈ S) ∨
        Disjoint B (univ.filter fun z => f z ∈ S) := by
      intro B hB
      obtain ⟨b, hb⟩ := hSF.nonempty B (hV.mem B hB)
      by_cases hbS : f b ∈ S
      · left
        intro z hz
        simp [hfB B hB z hz b hb, hbS]
      · right
        rw [disjoint_left]
        intro z hz hzD
        simp only [mem_filter, mem_univ, true_and, hfB B hB z hz b hb] at hzD
        exact hbS hzD
    rcases hV.edge_in_block A hA with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩ <;> rcases hblk B hB with h | h
    · exact Or.inl (hAB.trans h)
    · exact Or.inr (Or.inr (Or.inl (disjoint_of_subset_left hAB h)))
    · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun z => ?_)))
      by_cases hz : z ∈ A
      · exact mem_union_left _ hz
      · exact mem_union_right _ (h (hAB (mem_compl.2 hz)))
    · refine Or.inr (Or.inl fun z hz => ?_)
      by_contra hzA
      exact disjoint_left.1 h (hAB (mem_compl.2 hzA)) hz
  have hmem : ∀ {A}, A ∈ resolveNode T P r →
      A ∈ T ∨ ∃ S ∈ r, A = univ.filter fun z => f z ∈ S := by
    intro A hA
    rcases mem_union.1 hA with h | h
    · exact Or.inl h
    · obtain ⟨S, hS, rfl⟩ := mem_image.1 h
      exact Or.inr ⟨S, hS, hlift S⟩
  have hmemL : ∀ S ∈ r, (univ.filter fun z => f z ∈ S) ∈ resolveNode T P r := fun S hS =>
    mem_union_right _ (mem_image.2 ⟨S, hS, hlift S⟩)
  refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA => ?_,
    fun x => mem_union_left _ (hSF.singleton_mem x), fun A hA B hB => ?_⟩
  · rcases hmem hA with h | ⟨S, hS, rfl⟩
    · exact hSF.nonempty A h
    · exact hLne S (hr.nonempty_of_mem hS)
  · rcases hmem hA with h | ⟨S, hS, rfl⟩
    · exact hSF.compl_nonempty A h
    · rw [hLc]
      exact hLne _ (hr.nonempty_of_mem (hr.compl_mem hS))
  · rcases hmem hA with h | ⟨S, hS, rfl⟩
    · exact mem_union_left _ (hSF.compl_mem A h)
    · rw [hLc]
      exact hmemL _ (hr.compl_mem hS)
  · rcases hmem hA with h | ⟨S, hS, rfl⟩ <;> rcases hmem hB with h' | ⟨S', hS', rfl⟩
    · exact hSF.compatible A h B h'
    · exact hcompT A h S'
    · exact compatible_symm (hcompT B h' S)
    · rcases hr.compatible hS hS' with h | h | h | h
      · exact Or.inl fun z hz => by simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact h hz
      · exact Or.inr (Or.inl fun z hz => by
          simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact h hz)
      · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 fun z hz hz' => ?_)))
        simp only [mem_filter, mem_univ, true_and] at hz hz'
        exact disjoint_left.1 h hz hz'
      · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun z => ?_)))
        have := h ▸ mem_univ (f z)
        simpa using this

/-- **Resolving `p` according to `r`** (`resolve:according`, Table S3: "This function resolves `p`
according to `r`"). For a node `P` of a tree `T`, a sample `L₀` of `P` and an unrooted tree `r` on
the sample, `resolve(p, r)` induces `r` on the sample, and each of its sides that is not a side of
`T` is a union of parts of `P`. -/
theorem resolveNode_restrict {T P : Finset (Finset X)} (hP : P ∈ vertices T) {L₀ : Finset X}
    (hL₀ : IsSample P L₀) {r : Finset (Finset L₀)} (hr : IsUnrootedTree r) :
    restrictSplits L₀ (resolveNode T P r) = r ∧
      ∀ A ∈ resolveNode T P r, A ∉ T → ∃ Q ⊆ P, A = Q.sup id := by
  have hV : IsVertexPartition T P := (mem_filter.1 hP).2
  obtain ⟨f, hfid, -, hlift⟩ := exists_liftSide_eq_filter hV hL₀
  refine ⟨?_, fun A hA hAT => ?_⟩
  swap
  · rcases mem_union.1 hA with h | h
    · exact absurd h hAT
    · obtain ⟨S, -, rfl⟩ := mem_image.1 h
      exact ⟨_, filter_subset _ _, rfl⟩
  have hL2 : 2 ≤ Fintype.card L₀ := by
    rw [Fintype.card_coe]
    obtain ⟨B₁, hB₁, B₂, hB₂, h12⟩ := one_lt_card.1 (by have := hV.three_le; omega : 1 < #P)
    obtain ⟨y₁, hy₁⟩ := card_eq_one.1 (hL₀ B₁ hB₁)
    obtain ⟨y₂, hy₂⟩ := card_eq_one.1 (hL₀ B₂ hB₂)
    have h1 : y₁ ∈ B₁ ∩ L₀ := hy₁ ▸ mem_singleton_self _
    have h2 : y₂ ∈ B₂ ∩ L₀ := hy₂ ▸ mem_singleton_self _
    refine one_lt_card.2 ⟨y₁, (mem_inter.1 h1).2, y₂, (mem_inter.1 h2).2, fun h => ?_⟩
    exact disjoint_left.1 (hV.pairwiseDisjoint B₁ hB₁ B₂ hB₂ h12) (mem_inter.1 h1).1
      (h ▸ (mem_inter.1 h2).1)
  have hrSF := hr.isSplitFamily hL2
  have htrace : ∀ S : Finset L₀, (liftSide P S).subtype (· ∈ L₀) = S := by
    intro S
    ext y
    simp [mem_subtype, hlift, hfid]
  have hone : ∀ B : Finset X, #(B ∩ L₀) ≤ 1 → (B ∩ L₀).Nonempty →
      ∃ y : L₀, B.subtype (· ∈ L₀) = {y} := by
    intro B h1 hne
    obtain ⟨y, hy⟩ := card_eq_one.1 (le_antisymm h1 (card_pos.2 hne))
    have hyB : y ∈ B ∩ L₀ := hy ▸ mem_singleton_self y
    refine ⟨⟨y, (mem_inter.1 hyB).2⟩, ?_⟩
    ext ⟨z, hz⟩
    rw [mem_subtype, mem_singleton, Subtype.mk.injEq]
    constructor
    · intro hzB
      have hz' : z ∈ B ∩ L₀ := mem_inter.2 ⟨hzB, hz⟩
      rw [hy] at hz'
      exact mem_singleton.1 hz'
    · rintro rfl
      exact (mem_inter.1 hyB).1
  ext C
  rw [mem_restrictSplits]
  constructor
  · rintro ⟨A, hA, hAS, hAcS, rfl⟩
    rcases mem_union.1 hA with hAT | hAr
    · rcases resolve_compatible hP hL₀ A hAT with h1 | h1
      · obtain ⟨y, hy⟩ := hone A h1 hAS
        rw [hy]
        exact hrSF.singleton_mem y
      · obtain ⟨y, hy⟩ := hone Aᶜ h1 hAcS
        rw [subtype_compl] at hy
        rw [← compl_compl (A.subtype (· ∈ L₀)), hy]
        exact hrSF.compl_mem _ (hrSF.singleton_mem y)
    · obtain ⟨S, hS, rfl⟩ := mem_image.1 hAr
      rw [htrace]
      exact hS
  · intro hC
    refine ⟨liftSide P C, mem_union_right _ (mem_image_of_mem _ hC), ?_, ?_, htrace C⟩
    · rw [← subtype_nonempty_iff, htrace]
      exact hr.nonempty_of_mem hC
    · rw [← subtype_nonempty_iff, subtype_compl, htrace]
      exact hr.nonempty_of_mem (hr.compl_mem hC)

/-- `pectinate(O)` for the list `O = x :: xs`: the rooted tree `(x, (x₁, (x₂, …)))`. -/
def pectinate {Y : Type*} (x : Y) : List Y → GeneTree Y
  | [] => .leaf x
  | y :: ys => .node (.leaf x) (pectinate y ys)

/-- **The example of Table S3** (`pectinate`): for `O = (a, d, e, c, b)`, the result is
`(a, (d, (e, (c, b))))`. -/
theorem pectinate_example {Y : Type*} (a b c d e : Y) :
    pectinate a [d, e, c, b] =
      .node (.leaf a) (.node (.leaf d) (.node (.leaf e) (.node (.leaf c) (.leaf b)))) :=
  rfl

/-- The leaves of the pectinate tree of `x :: xs` are, from left to right, `x :: xs`. -/
theorem leaves_pectinate {Y : Type*} (x : Y) (xs : List Y) : (pectinate x xs).leaves = x :: xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [pectinate, GeneTree.leaves, ih]

/-- The pectinate tree of a list of all the taxa, each once, is a binary unrooted tree. -/
theorem pectinate_isBinaryTree {x : X} {xs : List X} (hnd : (x :: xs).Nodup)
    (hcov : ∀ y, y ∈ x :: xs) : IsBinaryTree (unroot (pectinate x xs).clusters) := by
  refine isBinaryTree_iff.2 ⟨_, GeneTree.isBinaryHierarchy_clusters ?_ ?_, rfl⟩
  · rw [leaves_pectinate]
    exact hnd
  · rw [GeneTree.leafSet, leaves_pectinate]
    exact eq_univ_iff_forall.2 fun y => List.mem_toFinset.2 (hcov y)

/-- `sortBy(S, x, sample)`: the list `O` lists the taxa of the sample, each once, the taxa other
than `x` by decreasing similarity to `x`; `x` itself may stand anywhere (the paper does not place
it). -/
def IsSortedBy {Y : Type*} [DecidableEq Y] (S : Y → Y → ℝ) (x : Y) (O : List Y) (sample : Finset Y) :
    Prop :=
  O.Nodup ∧ O.toFinset = sample ∧ (O.filter (· ≠ x)).Pairwise fun a b => S x b ≤ S x a

end AstralII
