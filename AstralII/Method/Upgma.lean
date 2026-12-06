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

omit [Fintype X] in
/-- A run of UPGMA exists from any clusters: while two clusters remain, two of highest similarity
can be combined, which leaves fewer clusters. -/
theorem exists_upgmaRun (S : X → X → ℝ) (C : Finset (Finset X)) : ∃ H, UpgmaRun S C H := by
  suffices h : ∀ n, ∀ C : Finset (Finset X), #C = n → ∃ H, UpgmaRun S C H from h _ C rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hCn
  by_cases hC : #C ≤ 1
  · exact ⟨C, UpgmaRun.done hC⟩
  have hne : ((C ×ˢ C).filter fun p : Finset X × Finset X => p.1 ≠ p.2).Nonempty := by
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 (by omega : 1 < #C)
    exact ⟨(A, B), mem_filter.2 ⟨mem_product.2 ⟨hA, hB⟩, hAB⟩⟩
  obtain ⟨⟨A, B⟩, hp, hmax⟩ :=
    exists_max_image _ (fun p : Finset X × Finset X => avgSimilarity S p.1 p.2) hne
  obtain ⟨hAB', hAB⟩ := mem_filter.1 hp
  obtain ⟨hA, hB⟩ := mem_product.1 hAB'
  have hcard : #(insert (A ∪ B) ((C.erase A).erase B)) < n := by
    calc #(insert (A ∪ B) ((C.erase A).erase B)) ≤ #((C.erase A).erase B) + 1 :=
          card_insert_le _ _
      _ < #(C.erase A) + 1 :=
          Nat.add_lt_add_right (card_erase_lt_of_mem (mem_erase.2 ⟨Ne.symm hAB, hB⟩)) 1
      _ ≤ #C := Nat.succ_le_of_lt (card_erase_lt_of_mem hA)
      _ = n := hCn
  obtain ⟨H, hH⟩ := ih _ hcard _ rfl
  exact ⟨_, UpgmaRun.merge hA hB hAB (fun A' hA' B' hB' hne =>
    hmax (A', B') (mem_filter.2 ⟨mem_product.2 ⟨hA', hB'⟩, hne⟩)) hH⟩

/-- UPGMA runs to completion from any groups. -/
theorem exists_isUpgmaTree (S : X → X → ℝ) (C : Finset (Finset X)) : ∃ H, IsUpgmaTree S C H := by
  obtain ⟨H₀, h⟩ := exists_upgmaRun S C
  exact ⟨_, H₀, h, rfl⟩

/-- Combining two groups gives groups. -/
theorem IsGroups.merge {C : Finset (Finset X)} (hC : IsGroups C) {A B : Finset X} (hA : A ∈ C)
    (hB : B ∈ C) (hAB : A ≠ B) : IsGroups (insert (A ∪ B) ((C.erase A).erase B)) := by
  have hR : ∀ {E}, E ∈ (C.erase A).erase B → E ≠ A ∧ E ≠ B ∧ E ∈ C := fun hE =>
    ⟨(mem_erase.1 (mem_erase.1 hE).2).1, (mem_erase.1 hE).1, (mem_erase.1 (mem_erase.1 hE).2).2⟩
  refine ⟨fun E hE => ?_, fun E hE E' hE' hEE' => ?_, ?_⟩
  · rcases mem_insert.1 hE with rfl | hE
    · exact (hC.nonempty A hA).mono subset_union_left
    · exact hC.nonempty E (hR hE).2.2
  · have hu : ∀ F ∈ (C.erase A).erase B, Disjoint (A ∪ B) F := fun F hF =>
      disjoint_union_left.2 ⟨hC.disjoint A hA F (hR hF).2.2 (hR hF).1.symm,
        hC.disjoint B hB F (hR hF).2.2 (hR hF).2.1.symm⟩
    rcases mem_insert.1 hE with rfl | hE <;> rcases mem_insert.1 hE' with rfl | hE'
    · exact absurd rfl hEE'
    · exact hu E' hE'
    · exact (hu E hE).symm
    · exact hC.disjoint E (hR hE).2.2 E' (hR hE').2.2 hEE'
  · have h := hC.cover
    rw [← insert_erase hA, ← insert_erase (mem_erase.2 ⟨Ne.symm hAB, hB⟩), sup_insert,
      sup_insert] at h
    rw [sup_insert, ← h]
    exact sup_assoc A B _

/-- Along a run of UPGMA from groups that partition the (nonempty) taxa, the clusters of the run
contain the starting groups and the root; they are nonempty; each is a union of starting groups; any
two are nested or disjoint; and each one other than the starting groups is the union of two disjoint
clusters of the run. -/
theorem UpgmaRun.invariant [Nonempty X] {S : X → X → ℝ} {C H : Finset (Finset X)}
    (h : UpgmaRun S C H) (hC : IsGroups C) :
    C ⊆ H ∧ univ ∈ H ∧ (∀ K ∈ H, K.Nonempty) ∧ (∀ K ∈ H, ∀ E ∈ C, E ⊆ K ∨ Disjoint E K) ∧
      (∀ K ∈ H, ∀ K' ∈ H, K ⊆ K' ∨ K' ⊆ K ∨ Disjoint K K') ∧
      ∀ K ∈ H, K ∉ C → ∃ A ∈ H, ∃ B ∈ H, Disjoint A B ∧ A ∪ B = K := by
  induction h with
  | @done C hC1 =>
    have hdl : ∀ K ∈ C, ∀ E ∈ C, E ⊆ K ∨ Disjoint E K := fun K hK E hE => by
      by_cases hEK : E = K
      · exact Or.inl hEK.le
      · exact Or.inr (hC.disjoint E hE K hK hEK)
    refine ⟨Subset.refl _, ?_, hC.nonempty, hdl, fun K hK K' hK' => ?_,
      fun K hK hKC => absurd hK hKC⟩
    · obtain ⟨x⟩ := ‹Nonempty X›
      have hx : x ∈ C.sup id := hC.cover ▸ mem_univ x
      obtain ⟨E, hE, -⟩ := mem_sup.1 hx
      have hEu : E = univ := eq_univ_iff_forall.2 fun y => by
        have hy : y ∈ C.sup id := hC.cover ▸ mem_univ y
        obtain ⟨E', hE', hyE'⟩ := mem_sup.1 hy
        rwa [card_le_one.1 hC1 E' hE' E hE] at hyE'
      exact hEu ▸ hE
    · rcases hdl K' hK' K hK with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  | @merge C H A B hA hB hAB _ _ ih =>
    obtain ⟨hCH, huniv, hne, hunion, hlam, hbuilt⟩ := ih (hC.merge hA hB hAB)
    have hR : ∀ {E}, E ∈ (C.erase A).erase B → E ≠ A ∧ E ≠ B ∧ E ∈ C := fun hE =>
      ⟨(mem_erase.1 (mem_erase.1 hE).2).1, (mem_erase.1 hE).1, (mem_erase.1 (mem_erase.1 hE).2).2⟩
    have hRH : ∀ {E}, E ∈ C → E ≠ A → E ≠ B → E ∈ H := fun hE hEA hEB =>
      hCH (mem_insert_of_mem (mem_erase.2 ⟨hEB, mem_erase.2 ⟨hEA, hE⟩⟩))
    have hABH : A ∪ B ∈ H := hCH (mem_insert_self _ _)
    have hsplit : ∀ K ∈ insert A (insert B H), ∀ E ∈ C, E ⊆ K ∨ Disjoint E K := by
      intro K hK E hE
      have hgrp : ∀ F ∈ C, E ⊆ F ∨ Disjoint E F := fun F hF => by
        by_cases hEF : E = F
        · exact Or.inl hEF.le
        · exact Or.inr (hC.disjoint E hE F hF hEF)
      rcases mem_insert.1 hK with rfl | hK₁
      · exact hgrp K hA
      rcases mem_insert.1 hK₁ with rfl | hK₂
      · exact hgrp K hB
      have hABK := hunion K hK₂ _ (mem_insert_self _ _)
      by_cases hEA : E = A
      · rw [hEA]
        rcases hABK with h | h
        · exact Or.inl (subset_union_left.trans h)
        · exact Or.inr (disjoint_of_subset_left subset_union_left h)
      by_cases hEB : E = B
      · rw [hEB]
        rcases hABK with h | h
        · exact Or.inl (subset_union_right.trans h)
        · exact Or.inr (disjoint_of_subset_left subset_union_right h)
      exact hunion K hK₂ E (mem_insert_of_mem (mem_erase.2 ⟨hEB, mem_erase.2 ⟨hEA, hE⟩⟩))
    refine ⟨fun E hE => ?_, mem_insert_of_mem (mem_insert_of_mem huniv), fun K hK => ?_, hsplit,
      fun K hK K' hK' => ?_, fun K hK hKC => ?_⟩
    · by_cases hEA : E = A
      · exact hEA ▸ mem_insert_self _ _
      by_cases hEB : E = B
      · exact hEB ▸ mem_insert_of_mem (mem_insert_self _ _)
      exact mem_insert_of_mem (mem_insert_of_mem (hRH hE hEA hEB))
    · rcases mem_insert.1 hK with rfl | hK
      · exact hC.nonempty _ hA
      rcases mem_insert.1 hK with rfl | hK
      · exact hC.nonempty _ hB
      exact hne K hK
    · have hsm : ∀ {E}, E = A ∨ E = B → E ∈ C := by
        rintro E (rfl | rfl)
        · exact hA
        · exact hB
      by_cases hKs : K = A ∨ K = B
      · rcases hsplit K' hK' K (hsm hKs) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      by_cases hKs' : K' = A ∨ K' = B
      · rcases hsplit K hK K' (hsm hKs') with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h.symm)
      push Not at hKs hKs'
      have h1 : K ∈ H := by
        rcases mem_insert.1 hK with h | h
        · exact absurd h hKs.1
        rcases mem_insert.1 h with h | h
        · exact absurd h hKs.2
        exact h
      have h2 : K' ∈ H := by
        rcases mem_insert.1 hK' with h | h
        · exact absurd h hKs'.1
        rcases mem_insert.1 h with h | h
        · exact absurd h hKs'.2
        exact h
      exact hlam K h1 K' h2
    · have hKH : K ∈ H := by
        rcases mem_insert.1 hK with rfl | h
        · exact absurd hA hKC
        rcases mem_insert.1 h with rfl | h
        · exact absurd hB hKC
        exact h
      by_cases hKC' : K ∈ insert (A ∪ B) ((C.erase A).erase B)
      · rcases mem_insert.1 hKC' with rfl | h
        · exact ⟨A, mem_insert_self _ _, B, mem_insert_of_mem (mem_insert_self _ _),
            hC.disjoint A hA B hB hAB, rfl⟩
        · exact absurd (hR h).2.2 hKC
      obtain ⟨A', hA', B', hB', hd, hu⟩ := hbuilt K hKH hKC'
      exact ⟨A', mem_insert_of_mem (mem_insert_of_mem hA'), B',
        mem_insert_of_mem (mem_insert_of_mem hB'), hd, hu⟩

/-- **The UPGMA tree** (`upgma`, Table S3). From groups that partition the (nonempty) taxa, the tree
that UPGMA builds is a rooted tree on the taxa, the groups are among its clusters, and every cluster
that it builds by combining two clusters has exactly two children. From the singletons, it is a
binary rooted tree. -/
theorem upgma (S : X → X → ℝ) [Nonempty X] {C H : Finset (Finset X)} (hC : IsGroups C)
    (hH : IsUpgmaTree S C H) :
    IsHierarchy H ∧ C ⊆ H ∧ ∀ K ∈ H, K ∉ C → 2 ≤ #K → #(childClusters H K) = 2 := by
  obtain ⟨H₀, hrun, rfl⟩ := hH
  obtain ⟨hCH, huniv, hne, -, hlam, hbuilt⟩ := hrun.invariant hC
  have hsing : ∀ x : X, ∀ K : Finset X, {x} ⊆ K ∨ Disjoint {x} K := fun x K => by
    by_cases hx : x ∈ K
    · exact Or.inl (singleton_subset_iff.2 hx)
    · exact Or.inr (disjoint_singleton_left.2 hx)
  have hHier : IsHierarchy (H₀ ∪ univ.image fun x => ({x} : Finset X)) := by
    refine ⟨mem_union_left _ huniv, fun x => mem_union_right _ (mem_image_of_mem _ (mem_univ x)),
      fun K hK => ?_, fun K hK K' hK' => ?_⟩
    · rcases mem_union.1 hK with h | h
      · exact hne K h
      · obtain ⟨x, -, rfl⟩ := mem_image.1 h
        exact singleton_nonempty x
    · rcases mem_union.1 hK with h | h
      · rcases mem_union.1 hK' with h' | h'
        · exact hlam K h K' h'
        · obtain ⟨x, -, rfl⟩ := mem_image.1 h'
          rcases hsing x K with h1 | h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1.symm)
      · obtain ⟨x, -, rfl⟩ := mem_image.1 h
        rcases hsing x K' with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
  refine ⟨hHier, hCH.trans subset_union_left, fun K hK hKC hK2 => ?_⟩
  have hKH : K ∈ H₀ := by
    rcases mem_union.1 hK with h | h
    · exact h
    · obtain ⟨x, -, rfl⟩ := mem_image.1 h
      simp at hK2
  obtain ⟨A, hA, B, hB, hAB, hABK⟩ := hbuilt K hKH hKC
  rw [hHier.childClusters_eq_pair (mem_union_left _ hA) (mem_union_left _ hB) hAB hABK]
  apply card_pair
  rintro rfl
  obtain ⟨a, ha⟩ := hne A hA
  exact disjoint_left.1 hAB ha ha

/-- From the singletons, UPGMA builds a binary rooted tree. -/
theorem upgma_singletons (S : X → X → ℝ) [Nonempty X] {H : Finset (Finset X)}
    (hH : IsUpgmaTree S (univ.image fun x => ({x} : Finset X)) H) : IsBinaryHierarchy H := by
  have hG : IsGroups (univ.image fun x => ({x} : Finset X)) := by
    refine ⟨fun A hA => ?_, fun A hA B hB hAB => ?_, ?_⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hA
      exact singleton_nonempty x
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hA
      obtain ⟨y, -, rfl⟩ := mem_image.1 hB
      exact disjoint_singleton.2 fun h => hAB (h ▸ rfl)
    · exact eq_univ_iff_forall.2 fun x =>
        mem_sup.2 ⟨{x}, mem_image_of_mem _ (mem_univ x), mem_singleton_self x⟩
  obtain ⟨hHier, -, hbin⟩ := upgma S hG hH
  refine isBinaryHierarchy_iff_card_childClusters.2 ⟨hHier, fun K hK hK2 => hbin K hK ?_ hK2⟩
  intro hKC
  obtain ⟨x, -, rfl⟩ := mem_image.1 hKC
  simp at hK2

end AstralII
