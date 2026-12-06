module

public import AstralII.Method.Consensus
public import AstralII.Method.Upgma
public import AstralII.Method.Resolve

/-!
# Section 3.2: the additions to `X`, and the search space of ASTRAL-II

Mirarab, Warnow 2015, Section 3.2, Algorithm 3 and Supplementary Table S3. ASTRAL-II searches the
bipartitions of the gene trees and those of trees that three heuristics build:

* 3.2.1: the UPGMA tree of the similarity matrix ("We use the similarity matrix to calculate a
  UPGMA tree and add all its bipartitions to `X`");
* 3.2.2, Algorithm 3 (`ADDBYGREEDY`): for each threshold `t ∈ THS` and each polytomy `p` of the
  greedy consensus `gc` with threshold `t`, the UPGMA tree started from the clusters of `p`; and for
  random samples of one taxon from each cluster of `p`, the resolutions of `p` by the greedy
  consensus of the gene trees restricted to the sample (threshold `0`, polytomies resolved at
  random), by the UPGMA tree of the similarity restricted to the sample, and, for `t ≤ LTH` and the
  first `MIT` samples, by the pectinate trees of the sample sorted by similarity to each of its taxa;
* 3.2.3: for each polytomy of a gene tree, its resolution by the greedy consensus of the gene trees
  with threshold `0`, its polytomies resolved.

## Main results

* `addedTree_isUnrootedTree`: every tree that the heuristics build is an unrooted tree on the taxa
  (`additions`).
* `isBipartition_of_isSearchSpace`: so the search space of ASTRAL-II consists of bipartitions.

## Conventions

* The heuristics are random and break ties arbitrarily: `AddedTree 𝒯 S T` says that some run can
  build the tree `T` and add its bipartitions. Algorithm 3's loop decides how many samples a run
  draws (at least `MIT`, `RWD` more each time a new bipartition has frequency at least `FRQ`), not
  which trees can be built: a run adds the bipartitions of finitely many trees of the family, and a
  set `X` that ASTRAL-II can search (`IsSearchSpace`) holds the bipartitions of the gene trees and
  otherwise bipartitions of such trees.
* The similarity matrix `S` is any matrix: Algorithm 2's (`AstralII.getSimilarity`), normalized or
  not.
* Section 3.2.3 says only "we use the two resolved greedy consensus trees to infer a resolution of the
  polytomy": the resolution here is `resolve(p, r)` with `r` the resolved consensus restricted to a
  sample of the polytomy, and "resolve them using UPGMA" is any binary tree containing the consensus,
  which covers UPGMA's.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The thresholds `THS = {0, 1/100, 1/50, 1/20, 1/10, 1/4, 1/3}` of Algorithm 3. -/
def THS : Finset ℝ := {0, 1 / 100, 1 / 50, 1 / 20, 1 / 10, 1 / 4, 1 / 3}

/-- The constants of Algorithm 3: `MIT = 10` samples at least, `RWD = 2` more each time a new
bipartition has frequency at least `FRQ = 1/100`, and the pectinate trees for thresholds at most
`LTH = 1/100`. -/
def MIT : ℕ := 10

@[inherit_doc MIT] def RWD : ℕ := 2

@[inherit_doc MIT] def FRQ : ℝ := 1 / 100

@[inherit_doc MIT] def LTH : ℝ := 1 / 100

/-- The trees whose bipartitions `ADDBYGREEDY(G, S)` (Algorithm 3) adds to `X`, for the unrooted gene
trees `𝒯` and the similarity matrix `S`. -/
inductive Alg3Tree {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (S : X → X → ℝ) :
    Finset (Finset X) → Prop
  /-- `updateX(upgma(S, start = clusters(p)))`. -/
  | upgma {t : ℝ} {gc P H : Finset (Finset X)} (ht : t ∈ THS) (hgc : IsGreedyConsensus 𝒯 t false gc)
      (hP : P ∈ multifurcations gc) (hH : IsUpgmaTree S P H) : Alg3Tree 𝒯 S (unroot H)
  /-- `updateX(resolve(p, r))` with `r ← greedy(G↾sample, 0, True)`. -/
  | greedySample {t : ℝ} {gc P : Finset (Finset X)} {L₀ : Finset X} {r : Finset (Finset L₀)}
      (ht : t ∈ THS) (hgc : IsGreedyConsensus 𝒯 t false gc) (hP : P ∈ multifurcations gc)
      (hL₀ : IsSample P L₀) (hr : IsGreedyConsensus (fun i => restrictSplits L₀ (𝒯 i)) 0 true r) :
      Alg3Tree 𝒯 S (resolveNode gc P r)
  /-- `updateX(resolve(p, upgma(S↾sample)))`. -/
  | upgmaSample {t : ℝ} {gc P : Finset (Finset X)} {L₀ : Finset X} {H : Finset (Finset L₀)}
      (ht : t ∈ THS) (hgc : IsGreedyConsensus 𝒯 t false gc) (hP : P ∈ multifurcations gc)
      (hL₀ : IsSample P L₀) (hH : IsUpgmaTree (fun a b : L₀ => S a b) (univ.image fun x => {x}) H) :
      Alg3Tree 𝒯 S (resolveNode gc P (unroot H))
  /-- `updateX(resolve(p, pectinate(sortBy(S, s, sample))))`, for `t ≤ LTH`. -/
  | pectinate {t : ℝ} {gc P : Finset (Finset X)} {L₀ : Finset X} {x : L₀} {O : List L₀}
      (ht : t ∈ THS) (hgc : IsGreedyConsensus 𝒯 t false gc) (hP : P ∈ multifurcations gc)
      (hL₀ : IsSample P L₀) (hlt : t ≤ LTH) (hO : IsSortedBy (fun a b : L₀ => S a b) x O univ) :
      Alg3Tree 𝒯 S (resolveNode gc P (unroot (pectinate x O.tail).clusters))

/-- The trees whose bipartitions ASTRAL-II adds to `X` (Section 3.2). -/
inductive AddedTree {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (S : X → X → ℝ) :
    Finset (Finset X) → Prop
  /-- Section 3.2.1: the UPGMA tree of the similarity matrix. -/
  | similarity {H : Finset (Finset X)} (hH : IsUpgmaTree S (univ.image fun x => {x}) H) :
      AddedTree 𝒯 S (unroot H)
  /-- Section 3.2.2: the trees of Algorithm 3. -/
  | greedy {T : Finset (Finset X)} (h : Alg3Tree 𝒯 S T) : AddedTree 𝒯 S T
  /-- Section 3.2.3: a polytomy `P` of a gene tree resolved by the resolved greedy consensus with
  threshold `0`, restricted to a sample of `P`. -/
  | genePolytomy {i : Fin k} {rgc P : Finset (Finset X)} {L₀ : Finset X}
      (hrgc : IsGreedyConsensus 𝒯 0 true rgc) (hP : P ∈ multifurcations (𝒯 i))
      (hL₀ : IsSample P L₀) : AddedTree 𝒯 S (resolveNode (𝒯 i) P (restrictSplits L₀ rgc))

/-- A set `X` of bipartitions that ASTRAL-II can search on the gene trees `𝒯` with the similarity
`S`: it contains the bipartitions of the gene trees, and its other bipartitions are bipartitions of
trees that the heuristics add. -/
def IsSearchSpace {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (S : X → X → ℝ)
    (𝒳 : Finset (Finset (Finset X))) : Prop :=
  defaultBipartitions 𝒯 ⊆ 𝒳 ∧
    ∀ b ∈ 𝒳, b ∉ defaultBipartitions 𝒯 → ∃ T, AddedTree 𝒯 S T ∧ ∃ A ∈ T, b = bipartition A

omit [DecidableEq X] in
/-- A family of at least four sets of taxa needs at least two taxa. -/
theorem two_le_card_of_four_le_card {P : Finset (Finset X)} (hP : 4 ≤ #P) :
    2 ≤ Fintype.card X := by
  have h := card_le_univ P
  rw [Fintype.card_finset] at h
  by_contra hlt
  have : 2 ^ Fintype.card X ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- A greedy consensus of unrooted gene trees on at least two taxa is an unrooted tree. -/
theorem IsGreedyConsensus.isUnrootedTree {k : ℕ} {𝒯 : Fin k → Finset (Finset X)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hn : 2 ≤ Fintype.card X) {t : ℝ} {b : Bool}
    {gc : Finset (Finset X)} (h : IsGreedyConsensus 𝒯 t b gc) : IsUnrootedTree gc := by
  obtain ⟨L, hL, hgc⟩ := h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hgc
    rw [hgc]
    exact (greedy h𝒯 hn hL).1
  | true =>
    simp only [↓reduceIte] at hgc
    exact hgc.1.isUnrootedTree

/-- A greedy consensus with its polytomies resolved is a binary tree. -/
theorem IsGreedyConsensus.isBinaryTree {k : ℕ} {𝒯 : Fin k → Finset (Finset X)} {t : ℝ}
    {gc : Finset (Finset X)} (h : IsGreedyConsensus 𝒯 t true gc) : IsBinaryTree gc := by
  obtain ⟨L, -, hgc⟩ := h
  simp only [↓reduceIte] at hgc
  exact hgc.1

/-- A sample of a multifurcation is nonempty. -/
theorem IsSample.nonempty {T P : Finset (Finset X)} (hP : P ∈ multifurcations T) {L₀ : Finset X}
    (hL₀ : IsSample P L₀) : L₀.Nonempty := by
  obtain ⟨B, hB⟩ : P.Nonempty := card_pos.1 (by have := (mem_multifurcations.1 hP).2; omega)
  obtain ⟨x, hx⟩ := card_pos.1 (by rw [hL₀ B hB]; norm_num : 0 < #(B ∩ L₀))
  exact ⟨x, (mem_inter.1 hx).2⟩

/-- A multifurcation of a tree is one of its nodes. -/
theorem mem_vertices_of_mem_multifurcations {T P : Finset (Finset X)}
    (hP : P ∈ multifurcations T) : P ∈ vertices T :=
  mem_filter.2 ⟨mem_univ _, (mem_multifurcations.1 hP).1⟩

/-- The tree that an unrooted tree induces on a nonempty set of its taxa is an unrooted tree. -/
theorem isUnrootedTree_restrictSplits {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    {L₀ : Finset X} (hL₀ : L₀.Nonempty) : IsUnrootedTree (restrictSplits L₀ T) := by
  obtain ⟨H, hH, rfl⟩ := hT
  exact ⟨_, hH.restrict L₀ hL₀, unroot_restrictClusters H L₀⟩

/-- The blocks of a node of an unrooted tree are groups that partition the taxa. -/
theorem isGroups_of_mem_vertices {T P : Finset (Finset X)} (hT : IsUnrootedTree T)
    (hP : P ∈ vertices T) : IsGroups P := by
  have hV : IsVertexPartition T P := (mem_filter.1 hP).2
  exact ⟨fun B hB => hT.nonempty_of_mem (hV.mem B hB), hV.pairwiseDisjoint, hV.cover⟩

/-- A list that starts with `x` is `x` followed by its tail. -/
theorem cons_tail_eq_of_head? {Y : Type*} {x : Y} {O : List Y} (h : O.head? = some x) :
    x :: O.tail = O := by
  cases O with
  | nil => simp at h
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at h
    simp [h]

/-- **The heuristics build trees** (`additions`, Section 3.2). For unrooted gene trees on a nonempty
set of taxa, every tree whose bipartitions ASTRAL-II adds to `X` is an unrooted tree on the taxa.
(With no taxa there is no unrooted tree.) -/
theorem addedTree_isUnrootedTree [Nonempty X] {k : ℕ} {𝒯 : Fin k → Finset (Finset X)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {S : X → X → ℝ} {T : Finset (Finset X)}
    (hT : AddedTree 𝒯 S T) : IsUnrootedTree T := by
  cases hT with
  | similarity hH => exact ⟨_, (upgma_singletons S hH).1, rfl⟩
  | greedy h =>
    have hgcU : ∀ {t : ℝ} {gc P : Finset (Finset X)}, IsGreedyConsensus 𝒯 t false gc →
        P ∈ multifurcations gc → IsUnrootedTree gc := fun hgc hP =>
      hgc.isUnrootedTree h𝒯 (two_le_card_of_four_le_card (mem_multifurcations.1 hP).2)
    cases h with
    | @upgma t gc P H ht hgc hP hH =>
      have hG := isGroups_of_mem_vertices (hgcU hgc hP) (mem_vertices_of_mem_multifurcations hP)
      exact ⟨_, (upgma S hG hH).1, rfl⟩
    | @greedySample t gc P L₀ r ht hgc hP hL₀ hr =>
      exact (resolveNode_isResolutionOf (hgcU hgc hP) (mem_vertices_of_mem_multifurcations hP)
        hL₀ hr.isBinaryTree.isUnrootedTree).1
    | @upgmaSample t gc P L₀ H ht hgc hP hL₀ hH =>
      have : Nonempty L₀ := (hL₀.nonempty hP).to_subtype
      exact (resolveNode_isResolutionOf (hgcU hgc hP) (mem_vertices_of_mem_multifurcations hP)
        hL₀ ⟨_, (upgma_singletons _ hH).1, rfl⟩).1
    | @pectinate t gc P L₀ x O ht hgc hP hL₀ hlt hO =>
      obtain ⟨hnd, hcov, hhead, -⟩ := hO
      have hO' := cons_tail_eq_of_head? hhead
      have hbin := pectinate_isBinaryTree (x := x) (xs := O.tail) (by rw [hO']; exact hnd)
        fun y => by
          rw [hO']
          exact List.mem_toFinset.1 (hcov.symm ▸ mem_univ y)
      exact (resolveNode_isResolutionOf (hgcU hgc hP) (mem_vertices_of_mem_multifurcations hP)
        hL₀ hbin.isUnrootedTree).1
  | @genePolytomy i rgc P L₀ hrgc hP hL₀ =>
    exact (resolveNode_isResolutionOf (h𝒯 i) (mem_vertices_of_mem_multifurcations hP) hL₀
      (isUnrootedTree_restrictSplits hrgc.isBinaryTree.isUnrootedTree (hL₀.nonempty hP))).1

/-- The bipartitions that ASTRAL-II searches are bipartitions: those of the unrooted gene trees and
those of the trees that its heuristics add. -/
theorem isBipartition_of_isSearchSpace {k : ℕ} {𝒯 : Fin k → Finset (Finset X)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {S : X → X → ℝ} {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : IsSearchSpace 𝒯 S 𝒳) : ∀ b ∈ 𝒳, IsBipartition b := by
  intro b hb
  by_cases hdef : b ∈ defaultBipartitions 𝒯
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 hdef
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hA
    exact ⟨A, (h𝒯 i).nonempty_of_mem hi, (h𝒯 i).nonempty_of_mem ((h𝒯 i).compl_mem hi), rfl⟩
  obtain ⟨T, hT, A, hA, rfl⟩ := h𝒳.2 b hb hdef
  rcases isEmpty_or_nonempty X with hX | hX
  · exfalso
    have hcard : Fintype.card X = 0 := Fintype.card_eq_zero
    have hmf : ∀ {T' P : Finset (Finset X)}, P ∈ multifurcations T' → False := fun hP => by
      have := two_le_card_of_four_le_card (mem_multifurcations.1 hP).2
      omega
    cases hT with
    | similarity hH =>
      have hu : ∀ B : Finset X, B = univ := fun B => eq_univ_iff_forall.2 fun x => isEmptyElim x
      rcases mem_unroot.1 hA with ⟨-, h⟩ | ⟨-, h⟩
      · exact h (hu _)
      · exact h (hu _)
    | greedy h => cases h <;> exact hmf ‹_›
    | genePolytomy _ hP _ => exact hmf hP
  · have hU := addedTree_isUnrootedTree h𝒯 hT
    exact ⟨A, hU.nonempty_of_mem hA, hU.nonempty_of_mem (hU.compl_mem hA), rfl⟩

end AstralII
