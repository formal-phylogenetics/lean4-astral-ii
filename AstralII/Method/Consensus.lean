module

public import AstralII.Trees

/-!
# Section 3.2.2: the greedy consensus

Mirarab, Warnow 2015, Section 3.2.2 and Supplementary Table S3. "The greedy consensus of a set of
trees is obtained by starting from a star tree and adding bipartitions from input trees in the
decreasing order of their frequency if they do not conflict with previous bipartitions. This process
ends when no remaining bipartition has frequency above a given threshold or when the tree is fully
resolved." Table S3, `greedy(G, t, b)`: it "sorts bipartitions by the descending order of frequency
(with arbitrary tiebreakers) and discards those with frequency below `t`", adds them one at a time,
ignoring those that conflict with the tree, and "if `b` is true, any remaining polytomies in the tree
are randomly resolved".

## Main results

* `greedy`: the greedy consensus is an unrooted tree, its splits other than the pendant edges are
  splits of the gene trees with frequency at least `t`, and every bipartition of the order is in it or
  conflicts with it (`greedy`).
* `greedy_resolved`: a fully resolved tree takes no further bipartition, so the process may stop
  there (`greedy:resolved`).
* `exists_isGreedyOrder`: a greedy order exists for every threshold.

## Conventions

* The frequency of a bipartition is the number of gene trees that have it; "frequency at least `t`",
  for the fractions `t` of Algorithm 3, is at least `t · k` gene trees. The text's "frequency above a
  given threshold" is Table S3's "discards those with frequency below `t`" and Algorithm 3's
  "frequency `≥ t`".
* The order of the bipartitions is any list of the nontrivial bipartitions of the gene trees with
  frequency at least `t`, one side for each, sorted by decreasing frequency: the tie-breakers are
  arbitrary. Random resolution is any binary tree containing the consensus.
* Two sides `A`, `B` conflict unless one contains the other, they are disjoint, or they cover the
  taxa (`Phylogenetics.IsSplitFamily`).
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The frequency of the bipartition with side `A` among the gene trees: the number that have it. -/
def bipartitionFreq {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (A : Finset X) : ℕ :=
  #(univ.filter fun i => A ∈ 𝒯 i)

/-- The bipartition with side `A` conflicts with no split of `T`. -/
def CompatibleWith (T : Finset (Finset X)) (A : Finset X) : Prop :=
  ∀ B ∈ T, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ

/-- Add the bipartition with side `A` to `T`, unless it conflicts with `T`. -/
def addIfCompatible (T : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  if CompatibleWith T A then insert A (insert Aᶜ T) else T

/-- An order for the greedy consensus with threshold `t`: the nontrivial bipartitions of the gene
trees with frequency at least `t`, one side for each, sorted by decreasing frequency. -/
structure IsGreedyOrder {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (t : ℝ) (L : List (Finset X)) :
    Prop where
  nodup : (L.map bipartition).Nodup
  mem : ∀ A ∈ L, (∃ i, A ∈ 𝒯 i) ∧ 2 ≤ #A ∧ 2 ≤ #Aᶜ ∧ t * k ≤ bipartitionFreq 𝒯 A
  complete : ∀ i, ∀ A ∈ 𝒯 i, 2 ≤ #A → 2 ≤ #Aᶜ → t * k ≤ bipartitionFreq 𝒯 A → A ∈ L ∨ Aᶜ ∈ L
  sorted : L.Pairwise fun A B => bipartitionFreq 𝒯 B ≤ bipartitionFreq 𝒯 A

/-- The tree built from the star tree by adding the bipartitions of the list in order, each unless it
conflicts with the tree so far. -/
def greedyFold (L : List (Finset X)) : Finset (Finset X) :=
  L.foldl addIfCompatible starTree

/-- **`greedy(G, t, b)`** (Table S3): a greedy consensus of the gene trees with threshold `t`, for
some order of the bipartitions; if `b` is true, with its polytomies resolved: any binary tree that
contains it. -/
def IsGreedyConsensus {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (t : ℝ) (b : Bool)
    (gc : Finset (Finset X)) : Prop :=
  ∃ L, IsGreedyOrder 𝒯 t L ∧ if b then IsBinaryTree gc ∧ greedyFold L ⊆ gc else gc = greedyFold L

/-- Two sides stay compatible when the first is replaced by its complement. -/
theorem compatible_compl_left {A B : Finset X}
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ) :
    Aᶜ ⊆ B ∨ B ⊆ Aᶜ ∨ Disjoint Aᶜ B ∨ Aᶜ ∪ B = univ := by
  rcases h with h | h | h | h
  · refine Or.inr (Or.inr (Or.inr (eq_univ_iff_forall.2 fun x => ?_)))
    by_cases hx : x ∈ A
    · exact mem_union_right _ (h hx)
    · exact mem_union_left _ (mem_compl.2 hx)
  · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hxA hxB => mem_compl.1 hxA (h hxB))))
  · exact Or.inr (Or.inl fun x hxB => mem_compl.2 fun hxA => disjoint_left.1 h hxA hxB)
  · refine Or.inl fun x hx => ?_
    have : x ∈ A ∪ B := h ▸ mem_univ x
    exact (mem_union.1 this).resolve_left (mem_compl.1 hx)

/-- Adding to a split family a bipartition with two nonempty sides that conflicts with none of its
splits gives a split family. -/
theorem isSplitFamily_insert_compl {T : Finset (Finset X)} (hT : IsSplitFamily T) {A : Finset X}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (h : CompatibleWith T A) :
    IsSplitFamily (insert A (insert Aᶜ T)) := by
  have hc : ∀ B ∈ T, Aᶜ ⊆ B ∨ B ⊆ Aᶜ ∨ Disjoint Aᶜ B ∨ Aᶜ ∪ B = univ := fun B hB =>
    compatible_compl_left (h B hB)
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun B hB => ?_,
    fun x => mem_insert_of_mem (mem_insert_of_mem (hT.singleton_mem x)), fun B hB C hC => ?_⟩
  · rcases mem_insert.1 hB with rfl | hB
    · exact hA
    rcases mem_insert.1 hB with rfl | hB
    · exact hAc
    exact hT.nonempty B hB
  · rcases mem_insert.1 hB with rfl | hB
    · exact hAc
    rcases mem_insert.1 hB with rfl | hB
    · rwa [compl_compl]
    exact hT.compl_nonempty B hB
  · rcases mem_insert.1 hB with rfl | hB
    · exact mem_insert_of_mem (mem_insert_self _ _)
    rcases mem_insert.1 hB with rfl | hB
    · rw [compl_compl]
      exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_insert_of_mem (hT.compl_mem B hB))
  · rcases mem_insert.1 hB with rfl | hB₁ <;> rcases mem_insert.1 hC with rfl | hC₁
    · exact Or.inl (Subset.refl _)
    · rcases mem_insert.1 hC₁ with rfl | hC₂
      · exact Or.inr (Or.inr (Or.inl disjoint_compl_right))
      · exact h C hC₂
    · rcases mem_insert.1 hB₁ with rfl | hB₂
      · exact Or.inr (Or.inr (Or.inl disjoint_compl_left))
      · exact compatible_symm (h B hB₂)
    · rcases mem_insert.1 hB₁ with rfl | hB₂ <;> rcases mem_insert.1 hC₁ with rfl | hC₂
      · exact Or.inl (Subset.refl _)
      · exact hc C hC₂
      · exact compatible_symm (hc B hB₂)
      · exact hT.compatible B hB₂ C hC₂

/-- A bipartition has the same frequency through either side, among unrooted gene trees. -/
theorem bipartitionFreq_compl {k : ℕ} {𝒯 : Fin k → Finset (Finset X)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (A : Finset X) :
    bipartitionFreq 𝒯 Aᶜ = bipartitionFreq 𝒯 A := by
  unfold bipartitionFreq
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => by simpa using (h𝒯 i).compl_mem h, fun h => (h𝒯 i).compl_mem h⟩

/-- Adding a bipartition unless it conflicts only adds splits. -/
theorem subset_addIfCompatible (T : Finset (Finset X)) (A : Finset X) :
    T ⊆ addIfCompatible T A := by
  unfold addIfCompatible
  split_ifs
  · exact (subset_insert _ _).trans (subset_insert _ _)
  · exact Subset.refl _

/-- The greedy fold only adds splits. -/
theorem subset_foldl_addIfCompatible (L : List (Finset X)) (T : Finset (Finset X)) :
    T ⊆ L.foldl addIfCompatible T := by
  induction L generalizing T with
  | nil => exact Subset.refl _
  | cons A L ih => exact (subset_addIfCompatible T A).trans (ih _)

/-- A bipartition compatible with a family is compatible with its subfamilies. -/
theorem CompatibleWith.mono {T T' : Finset (Finset X)} (h : T ⊆ T') {A : Finset X}
    (hA : CompatibleWith T' A) : CompatibleWith T A := fun B hB => hA B (h hB)

/-- Every bipartition of the list is in the result of the greedy fold or conflicts with it. -/
theorem mem_or_not_compatibleWith_foldl (L : List (Finset X)) (T : Finset (Finset X)) :
    ∀ A ∈ L, A ∈ L.foldl addIfCompatible T ∨ ¬ CompatibleWith (L.foldl addIfCompatible T) A := by
  induction L generalizing T with
  | nil => intro A hA; simp at hA
  | cons A L ih =>
    intro B hB
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hB with rfl | hB
    · by_cases hc : CompatibleWith T B
      · left
        apply subset_foldl_addIfCompatible
        simp [addIfCompatible, hc]
      · right
        intro h
        exact hc (h.mono ((subset_addIfCompatible T B).trans (subset_foldl_addIfCompatible L _)))
    · exact ih _ B hB

/-- A property of families kept by each addition of a bipartition of the list holds for the result
of the greedy fold. -/
theorem foldl_addIfCompatible_induction (p : Finset (Finset X) → Prop) {L : List (Finset X)}
    {T : Finset (Finset X)} (hT : p T)
    (hstep : ∀ T, p T → ∀ A ∈ L, CompatibleWith T A → p (insert A (insert Aᶜ T))) :
    p (L.foldl addIfCompatible T) := by
  induction L generalizing T with
  | nil => exact hT
  | cons A L ih =>
    rw [List.foldl_cons]
    refine ih ?_ fun T' hT' B hB hc => hstep T' hT' B (List.mem_cons_of_mem _ hB) hc
    unfold addIfCompatible
    split_ifs with hc
    · exact hstep T hT A List.mem_cons_self hc
    · exact hT

/-- **The greedy consensus** (`greedy`, Section 3.2.2; Table S3). For unrooted gene trees on at least
two taxa and an order with threshold `t`, the greedy consensus is an unrooted tree; each of its splits
other than the pendant edges is a split of a gene tree with frequency at least `t`; and each
bipartition of the order is in the tree or conflicts with it. -/
theorem greedy {k : ℕ} {𝒯 : Fin k → Finset (Finset X)} (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 2 ≤ Fintype.card X) {t : ℝ} {L : List (Finset X)} (hL : IsGreedyOrder 𝒯 t L) :
    IsUnrootedTree (greedyFold L) ∧
      (∀ A ∈ greedyFold L, 2 ≤ #A → 2 ≤ #Aᶜ → (∃ i, A ∈ 𝒯 i) ∧ t * k ≤ bipartitionFreq 𝒯 A) ∧
      ∀ A ∈ L, A ∈ greedyFold L ∨ ¬ CompatibleWith (greedyFold L) A := by
  have hstar : IsSplitFamily (starTree : Finset (Finset X)) :=
    (isUnrootedTree_starTree hn).isSplitFamily hn
  have hinv := foldl_addIfCompatible_induction (L := L) (T := starTree)
    (fun T => IsSplitFamily T ∧
      ∀ A ∈ T, 2 ≤ #A → 2 ≤ #Aᶜ → (∃ i, A ∈ 𝒯 i) ∧ t * k ≤ bipartitionFreq 𝒯 A) ⟨hstar, ?_⟩ ?_
  · exact ⟨(isUnrootedTree_iff hn _).2 hinv.1, hinv.2, mem_or_not_compatibleWith_foldl L starTree⟩
  · intro A hA h2 h2c
    rcases mem_union.1 hA with h | h <;> obtain ⟨x, -, rfl⟩ := mem_image.1 h
    · simp at h2
    · simp at h2c
  · rintro T ⟨hSF, hQ⟩ A hA hc
    obtain ⟨⟨i, hi⟩, h2A, h2Ac, hft⟩ := hL.mem A hA
    refine ⟨isSplitFamily_insert_compl hSF (card_pos.1 (by omega)) (card_pos.1 (by omega)) hc,
      fun B hB _ _ => ?_⟩
    rcases mem_insert.1 hB with rfl | hB
    · exact ⟨⟨i, hi⟩, hft⟩
    rcases mem_insert.1 hB with rfl | hB
    · exact ⟨⟨i, (h𝒯 i).compl_mem hi⟩, by rw [bipartitionFreq_compl h𝒯]; exact hft⟩
    exact hQ B hB ‹_› ‹_›

/-- **A fully resolved tree is final** (`greedy:resolved`, Section 3.2.2: "This process ends ... when
the tree is fully resolved"). A bipartition that conflicts with no split of a binary tree is already
in it: once the tree is binary, adding the remaining bipartitions changes nothing. -/
theorem greedy_resolved {T : Finset (Finset X)} (hT : IsBinaryTree T) {A : Finset X}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (h : CompatibleWith T A) : A ∈ T := by
  have hU := hT.isUnrootedTree
  have hX : 2 ≤ Fintype.card X := by
    have h1 := card_pos.2 hA
    have h2 := card_pos.2 hAc
    rw [card_compl] at h2
    omega
  have hSF := hU.isSplitFamily hX
  by_cases h1 : #A ≤ 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm h1 (card_pos.2 hA))
    exact hSF.singleton_mem x
  by_cases h2 : #Aᶜ ≤ 1
  · obtain ⟨x, hx⟩ := card_eq_one.1 (le_antisymm h2 (card_pos.2 hAc))
    have : A = {x}ᶜ := by rw [← hx, compl_compl]
    rw [this]
    exact hSF.compl_mem _ (hSF.singleton_mem x)
  have hT' : IsUnrootedTree (insert A (insert Aᶜ T)) :=
    (isUnrootedTree_iff hX _).2 (isSplitFamily_insert_compl hSF hA hAc h)
  refine mem_of_forall_displays hU (by omega) (by omega) fun s hs => ?_
  have hsA : Displays (insert A (insert Aᶜ T)) s := ⟨A, mem_insert_self _ _, (mem_filter.1 hs).2⟩
  obtain ⟨s', hs', hds'⟩ := hT.exists_displays s.card_taxa
  have hss' : s = s' := hT'.displays_unique hsA
    (hds'.mono ((subset_insert _ _).trans (subset_insert _ _))) (mem_treesOn.1 hs').symm
  rw [hss']
  exact hds'

/-- A greedy order exists for every threshold: sort the bipartitions by decreasing frequency. -/
theorem exists_isGreedyOrder {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (t : ℝ) : ∃ L, IsGreedyOrder 𝒯 t L := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨[], ⟨List.nodup_nil, by simp, fun i A _ h2 => ?_, List.Pairwise.nil⟩⟩
    have := card_le_univ A
    rw [Fintype.card_eq_zero] at this
    omega
  set F : Finset (Finset X) := (univ.biUnion 𝒯).filter fun A =>
    2 ≤ #A ∧ 2 ≤ #Aᶜ ∧ t * k ≤ bipartitionFreq 𝒯 A ∧ x₀ ∉ A with hF
  let le : Finset X → Finset X → Bool := fun A B =>
    decide (bipartitionFreq 𝒯 B ≤ bipartitionFreq 𝒯 A)
  have hmemF : ∀ A, A ∈ F.toList.mergeSort le ↔ A ∈ F := fun A => by
    rw [List.mem_mergeSort, mem_toList]
  refine ⟨F.toList.mergeSort le, ⟨?_, fun A hA => ?_, fun i A hA h2 h2c hft => ?_, ?_⟩⟩
  · refine List.Nodup.map_on (fun A hA B hB hAB => ?_) (List.nodup_mergeSort.2 (nodup_toList F))
    have hxA := (mem_filter.1 ((hmemF A).1 hA)).2.2.2.2
    have hxB := (mem_filter.1 ((hmemF B).1 hB)).2.2.2.2
    have : A ∈ bipartition B := hAB ▸ (by simp [bipartition])
    rcases mem_insert.1 this with h | h
    · exact h
    · rw [mem_singleton] at h
      exact absurd (h ▸ mem_compl.2 hxB) hxA
  · obtain ⟨hAU, h2, h2c, hft, -⟩ := mem_filter.1 ((hmemF A).1 hA)
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hAU
    exact ⟨⟨i, hi⟩, h2, h2c, hft⟩
  · by_cases hx : x₀ ∈ A
    · right
      refine (hmemF _).2 (mem_filter.2 ⟨mem_biUnion.2 ⟨i, mem_univ _, (h𝒯 i).compl_mem hA⟩,
        h2c, by rwa [compl_compl], by rwa [bipartitionFreq_compl h𝒯], ?_⟩)
      simpa using hx
    · exact Or.inl ((hmemF _).2
        (mem_filter.2 ⟨mem_biUnion.2 ⟨i, mem_univ _, hA⟩, h2, h2c, hft, hx⟩))
  · have hs := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢
        exact hbc.trans hab)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) F.toList
    exact hs.imp fun h => by simpa [le] using h

end AstralII
