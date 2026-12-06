module

public import AstralII.Background.Tripartitions
public import AstralII.Trees
public import Mathlib.Tactic.FinCases

/-!
# Section 3.1: Algorithm 1, the weight of a tripartition in one traversal

Mirarab, Warnow 2015, Section 3.1 and Algorithm 1. ASTRAL-II computes `w(X|Y|Z)` of Eq. (2) by a
post-order traversal of each gene tree, rooted arbitrarily, with a stack: at a leaf `u` it pushes
`(X[u], Y[u], Z[u])`, the indicators of the leaf's taxon in the three parts; at an internal node it
pulls the counts `(C₁₁, C₁₂, C₁₃)` and `(C₂₁, C₂₂, C₂₃)` of its two children, pushes their sum
`(x, y, z)`, sets `(C₃₁, C₃₂, C₃₃) = (|X| - x, |Y| - y, |Z| - z)` and adds `QI(C)` to `w`. "This
algorithm, for each traversal node `u`, computes the number of taxa under `u` that are shared with
each side of the tripartition being scored", in `O(1)` per node, so that "calculating `w` for each
tripartition requires `O(nk)` running time".

## Main results

* `foldl_weightStep_postOrder`: the stack invariant, after the traversal of a subtree its counts are
  on top of the stack (`alg1:counts`).
* `alg1`: for a gene tree whose leaves are the taxa, each once, WEIGHT is `∑_{T' ∈ N(g)} QI(T, T')`,
  the gene tree's term of Eq. (2) (`alg1`).
* `alg1_sum`, `alg1_sum_weight`: summed over the gene trees, WEIGHT gives `w` of Eq. (2) (`alg1:w`),
  the weight of the tripartition.
* `length_postOrder`: a gene tree on `n` taxa has `2n - 1` nodes, each one step of the traversal
  (`alg1:time`).

## Conventions

* A rooted gene tree is a `Phylogenetics.GeneTree`, a rooted binary tree with leaves labelled by
  taxa; its unrooted tree is `unroot g.clusters`. Rooting the unrooted gene tree "arbitrarily"
  means any gene tree with that unrooted tree: the statements hold for each.
* The parts `X|Y|Z` of the tripartition are `A₁ A₂ A₃`; Algorithm 1 represents them as bitsets,
  here sets.
* The stack is a list, its head the top. The first count pulled is the right child's, the
  second the left child's; `QI` does not depend on the order of the rows.
* The matrix `C` of Algorithm 1 has the gene tree's parts as rows and `X, Y, Z` as columns, the
  transpose of Eq. (1)'s `C`; `QI` is the same for both (`QI1_transpose`).
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `postOrder(g)`: the nodes of a gene tree in post-order, each given by its subtree, the root
last. -/
def postOrder : GeneTree X → List (GeneTree X)
  | .leaf x => [.leaf x]
  | .node l r => postOrder l ++ postOrder r ++ [.node l r]

/-- `(X[u], Y[u], Z[u])` at a leaf with taxon `x`: whether `x` lies in each part. -/
def leafCounts (A₁ A₂ A₃ : Finset X) (x : X) : ℕ × ℕ × ℕ :=
  (if x ∈ A₁ then 1 else 0, if x ∈ A₂ then 1 else 0, if x ∈ A₃ then 1 else 0)

/-- The sum of two counts. -/
def addCounts (c₁ c₂ : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (c₁.1 + c₂.1, c₁.2.1 + c₂.2.1, c₁.2.2 + c₂.2.2)

/-- The matrix `C` of Algorithm 1 at an internal node, from the counts `c₁` and `c₂` pulled from the
stack: the rows `c₁`, `c₂` and `(|X| - x, |Y| - y, |Z| - z)` with `(x, y, z) = c₁ + c₂`. -/
def alg1Matrix (A₁ A₂ A₃ : Finset X) (c₁ c₂ : ℕ × ℕ × ℕ) : Fin 3 → Fin 3 → ℕ :=
  ![![c₁.1, c₁.2.1, c₁.2.2], ![c₂.1, c₂.2.1, c₂.2.2],
    ![#A₁ - (addCounts c₁ c₂).1, #A₂ - (addCounts c₁ c₂).2.1, #A₃ - (addCounts c₁ c₂).2.2]]

/-- One iteration of the loop of WEIGHT (Algorithm 1) at the node `u`, on the running sum `w` and the
stack `S`: at a leaf, push its counts; at an internal node, pull two counts, push their sum and add
`QI(C)` to `w`. (With fewer than two counts on the stack, which a post-order traversal never
meets, nothing changes.) -/
def weightStep (A₁ A₂ A₃ : Finset X) (st : ℕ × List (ℕ × ℕ × ℕ)) :
    GeneTree X → ℕ × List (ℕ × ℕ × ℕ)
  | .leaf x => (st.1, leafCounts A₁ A₂ A₃ x :: st.2)
  | .node _ _ =>
    match st.2 with
    | c₁ :: c₂ :: S => (st.1 + QI1 (alg1Matrix A₁ A₂ A₃ c₁ c₂), addCounts c₁ c₂ :: S)
    | S => (st.1, S)

/-- **WEIGHT(g, X|Y|Z)** (Algorithm 1): the value of `w` after the loop over the post-order
traversal of `g`, from `w = 0` and an empty stack. -/
def weight (g : GeneTree X) (A₁ A₂ A₃ : Finset X) : ℕ :=
  ((postOrder g).foldl (weightStep A₁ A₂ A₃) (0, [])).1

/-- The numbers of the leaves of a subtree in the three parts. -/
def subtreeCounts (A₁ A₂ A₃ : Finset X) (t : GeneTree X) : ℕ × ℕ × ℕ :=
  (t.leaves.countP (· ∈ A₁), t.leaves.countP (· ∈ A₂), t.leaves.countP (· ∈ A₃))

omit [Fintype X] in
/-- The counts of a leaf. -/
theorem subtreeCounts_leaf (A₁ A₂ A₃ : Finset X) (x : X) :
    subtreeCounts A₁ A₂ A₃ (.leaf x) = leafCounts A₁ A₂ A₃ x := by
  simp only [subtreeCounts, leafCounts, GeneTree.leaves, List.countP_cons, List.countP_nil,
    zero_add, decide_eq_true_eq]

omit [Fintype X] in
/-- The counts of a node are the sums of those of its children. -/
theorem subtreeCounts_node (A₁ A₂ A₃ : Finset X) (l r : GeneTree X) :
    subtreeCounts A₁ A₂ A₃ (.node l r) =
      addCounts (subtreeCounts A₁ A₂ A₃ r) (subtreeCounts A₁ A₂ A₃ l) := by
  simp only [subtreeCounts, addCounts, GeneTree.leaves, List.countP_append, Prod.mk.injEq]
  omega

omit [Fintype X] in
/-- **The counts of Algorithm 1** (`alg1:counts`, Section 3.1: "This algorithm, for each traversal
node `u`, computes the number of taxa under `u` that are shared with each side of the tripartition
being scored. This is done using a `O(1)` calculation that sums the same quantities already
calculated for the children of `u`"). The traversal of a subtree pushes the numbers of its leaves in
the three parts on the stack, and adds `QI(C)` for each of its internal nodes, with `C` from the
counts of its children. -/
theorem foldl_weightStep_postOrder (A₁ A₂ A₃ : Finset X) (t : GeneTree X) (w : ℕ)
    (S : List (ℕ × ℕ × ℕ)) :
    (postOrder t).foldl (weightStep A₁ A₂ A₃) (w, S) =
      (w + (t.internalNodes.map fun v =>
          QI1 (alg1Matrix A₁ A₂ A₃ (subtreeCounts A₁ A₂ A₃ v.2) (subtreeCounts A₁ A₂ A₃ v.1))).sum,
        subtreeCounts A₁ A₂ A₃ t :: S) := by
  induction t generalizing w S with
  | leaf x =>
    simp [postOrder, weightStep, GeneTree.internalNodes, subtreeCounts_leaf]
  | node l r ihl ihr =>
    rw [postOrder, List.foldl_append, List.foldl_append, ihl, ihr]
    simp only [List.foldl_cons, List.foldl_nil, weightStep, GeneTree.internalNodes,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      subtreeCounts_node]
    refine Prod.ext ?_ rfl
    simp only
    ring

/-! ### From the traversal to the nodes of the unrooted gene tree -/

omit [Fintype X] in
/-- With distinct leaf labels, the number of leaves in a part is the size of its intersection with
the taxa at the leaves. -/
theorem countP_mem_eq_card {l : List X} (hl : l.Nodup) (A : Finset X) :
    l.countP (· ∈ A) = #(A ∩ l.toFinset) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1
  ext x
  simp [and_comm]

/-- In a family of nested or disjoint nonempty sets, the children of the union of two disjoint
members are those two members. -/
theorem childClusters_union {H : Finset (Finset X)} (hne : ∀ A ∈ H, A.Nonempty)
    (hlam : ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) {B C : Finset X} (hB : B ∈ H)
    (hC : C ∈ H) (hBC : Disjoint B C) : childClusters H (B ∪ C) = {B, C} := by
  obtain ⟨b, hb⟩ := hne B hB
  obtain ⟨c, hc⟩ := hne C hC
  have hBu : B ⊂ B ∪ C := (ssubset_iff_of_subset subset_union_left).2
    ⟨c, mem_union_right _ hc, fun h => disjoint_left.1 hBC h hc⟩
  have hCu : C ⊂ B ∪ C := (ssubset_iff_of_subset subset_union_right).2
    ⟨b, mem_union_left _ hb, fun h => disjoint_left.1 hBC hb h⟩
  -- a member strictly between `B` (or `C`) and `B ∪ C` does not exist
  have between : ∀ {D E}, D ∈ H → E ∈ H → Disjoint D E → D ∪ E = B ∪ C → D ⊂ B ∪ C →
      ∀ F ∈ H, D ⊂ F → ¬ F ⊂ B ∪ C := by
    intro D E hD hE hDE hDEu _ F hF hDF hFu
    obtain ⟨e, he⟩ := hne E hE
    obtain ⟨d, hd⟩ := hne D hD
    rcases hlam F hF E hE with h | h | h
    · exact disjoint_left.1 hDE hd (h (hDF.subset hd))
    · exact not_subset_of_ssubset hFu (by rw [← hDEu]; exact union_subset hDF.subset h)
    · refine not_subset_of_ssubset hDF fun x hx => ?_
      have : x ∈ D ∪ E := hDEu ▸ hFu.subset hx
      rcases mem_union.1 this with h' | h'
      · exact h'
      · exact absurd h' (disjoint_left.1 h hx)
  ext D
  simp only [mem_childClusters, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hD, hDu, hmax⟩
    rcases hlam D hD B hB with h | h | h
    · rcases h.lt_or_eq with h | h
      · exact absurd hBu (hmax B hB h)
      · exact Or.inl h
    · rcases hlam D hD C hC with h' | h' | h'
      · obtain ⟨x, hx⟩ := hne B hB
        exact absurd (h' (h hx)) (disjoint_left.1 hBC hx)
      · exact absurd (union_subset h h') (not_subset_of_ssubset hDu)
      · refine Or.inl (Subset.antisymm (fun x hx => ?_) h)
        rcases mem_union.1 (hDu.subset hx) with h'' | h''
        · exact h''
        · exact absurd h'' (disjoint_left.1 h' hx)
    · refine Or.inr (Subset.antisymm (fun x hx => ?_) ?_)
      · rcases mem_union.1 (hDu.subset hx) with h'' | h''
        · exact absurd h'' (disjoint_left.1 h hx)
        · exact h''
      · rcases hlam D hD C hC with h' | h' | h'
        · rcases h'.lt_or_eq with h'' | h''
          · exact absurd hCu (hmax C hC h'')
          · exact h''.ge
        · exact h'
        · obtain ⟨d, hd⟩ := hne D hD
          rcases mem_union.1 (hDu.subset hd) with h'' | h''
          · exact absurd h'' (disjoint_left.1 h hd)
          · exact absurd h'' (disjoint_left.1 h' hd)
  · rintro (rfl | rfl)
    · exact ⟨hB, hBu, between hB hC hBC rfl hBu⟩
    · exact ⟨hC, hCu, between hC hB hBC.symm (union_comm _ _) hCu⟩

omit [Fintype X] in
/-- The subtrees below an internal node have their taxa among the clusters of the gene tree. -/
theorem leafSet_mem_clusters_of_mem_internalNodes {t : GeneTree X}
    {v : GeneTree X × GeneTree X} (hv : v ∈ t.internalNodes) :
    v.1.leafSet ∈ t.clusters ∧ v.2.leafSet ∈ t.clusters := by
  induction t with
  | leaf x => simp [GeneTree.internalNodes] at hv
  | node l r ihl ihr =>
    simp only [GeneTree.internalNodes, List.mem_append, List.mem_singleton] at hv
    simp only [GeneTree.clusters, mem_insert, mem_union]
    rcases hv with (hv | hv) | rfl
    · exact ⟨Or.inr (Or.inl (ihl hv).1), Or.inr (Or.inl (ihl hv).2)⟩
    · exact ⟨Or.inr (Or.inr (ihr hv).1), Or.inr (Or.inr (ihr hv).2)⟩
    · exact ⟨Or.inr (Or.inl l.leafSet_mem_clusters), Or.inr (Or.inr r.leafSet_mem_clusters)⟩

omit [Fintype X] in
/-- The clusters of the internal nodes of a gene tree with distinct leaf labels are its clusters with
at least two taxa. -/
theorem mem_map_internalNodes {t : GeneTree X} (hnd : t.leaves.Nodup) {K : Finset X} :
    K ∈ t.internalNodes.map (fun v => v.1.leafSet ∪ v.2.leafSet) ↔
      K ∈ t.clusters ∧ 2 ≤ #K := by
  induction t with
  | leaf x =>
    simp only [GeneTree.internalNodes, List.map_nil, List.not_mem_nil, GeneTree.clusters,
      mem_singleton, false_iff, not_and]
    rintro rfl
    simp
  | node l r ihl ihr =>
    have hdis := GeneTree.disjoint_leafSet hnd
    simp only [GeneTree.leaves, List.nodup_append] at hnd
    simp only [GeneTree.internalNodes, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_singleton, GeneTree.clusters, mem_insert, mem_union,
      ihl hnd.1, ihr hnd.2.1]
    have h2 : 2 ≤ #(l.leafSet ∪ r.leafSet) := by
      rw [card_union_of_disjoint hdis]
      have := card_pos.2 (GeneTree.nonempty_of_mem_clusters l.leafSet_mem_clusters)
      have := card_pos.2 (GeneTree.nonempty_of_mem_clusters r.leafSet_mem_clusters)
      omega
    constructor
    · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | rfl)
      · exact ⟨Or.inr (Or.inl h), h'⟩
      · exact ⟨Or.inr (Or.inr h), h'⟩
      · exact ⟨Or.inl rfl, h2⟩
    · rintro ⟨rfl | h | h, h'⟩
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inl (Or.inr ⟨h, h'⟩)

omit [Fintype X] in
/-- In a gene tree with distinct leaf labels, distinct internal nodes have distinct clusters. -/
theorem nodup_map_internalNodes {t : GeneTree X} (hnd : t.leaves.Nodup) :
    (t.internalNodes.map fun v => v.1.leafSet ∪ v.2.leafSet).Nodup := by
  induction t with
  | leaf x => simp [GeneTree.internalNodes]
  | node l r ihl ihr =>
    have hdis := GeneTree.disjoint_leafSet hnd
    have hnd' := hnd
    simp only [GeneTree.leaves, List.nodup_append] at hnd'
    simp only [GeneTree.internalNodes, List.map_append, List.map_cons, List.map_nil]
    have hsubl : ∀ K ∈ l.internalNodes.map (fun v => v.1.leafSet ∪ v.2.leafSet),
        K ⊆ l.leafSet ∧ K.Nonempty := fun K hK => by
      have := (mem_map_internalNodes hnd'.1).1 hK
      exact ⟨GeneTree.subset_leafSet_of_mem_clusters this.1,
        GeneTree.nonempty_of_mem_clusters this.1⟩
    have hsubr : ∀ K ∈ r.internalNodes.map (fun v => v.1.leafSet ∪ v.2.leafSet),
        K ⊆ r.leafSet ∧ K.Nonempty := fun K hK => by
      have := (mem_map_internalNodes hnd'.2.1).1 hK
      exact ⟨GeneTree.subset_leafSet_of_mem_clusters this.1,
        GeneTree.nonempty_of_mem_clusters this.1⟩
    obtain ⟨a, ha⟩ := GeneTree.nonempty_of_mem_clusters l.leafSet_mem_clusters
    obtain ⟨b, hb⟩ := GeneTree.nonempty_of_mem_clusters r.leafSet_mem_clusters
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨ihl hnd'.1, ihr hnd'.2.1, fun K hK K' hK' e => ?_⟩, List.nodup_singleton _,
      fun K hK K' hK' e => ?_⟩
    · obtain ⟨x, hx⟩ := (hsubl K hK).2
      exact disjoint_left.1 hdis ((hsubl K hK).1 hx) ((hsubr K' hK').1 (e ▸ hx))
    · rw [List.mem_singleton] at hK'
      subst hK'
      rcases List.mem_append.1 hK with hK | hK
      · exact disjoint_left.1 hdis ((hsubl K hK).1 (e ▸ mem_union_right _ hb)) hb
      · exact disjoint_left.1 hdis ha ((hsubr K hK).1 (e ▸ mem_union_left _ ha))

/-- **Algorithm 1 computes the gene tree's term of Eq. (2)** (`alg1`, Section 3.1). For a rooted
gene tree `g` whose leaves are the taxa, each once, WEIGHT(g, X|Y|Z) is
`∑_{T' ∈ N(g)} QI(X|Y|Z, T')` over the nodes of the unrooted gene tree, however it is rooted. The
internal nodes of the rooted tree other than the root are the nodes of the unrooted tree, each with
its two children and its complement as parts; at the root the third row of `C` is `0`, and `QI` with
it. -/
theorem alg1 {g : GeneTree X} (hnd : g.leaves.Nodup) (hcov : g.leafSet = univ)
    (A₁ A₂ A₃ : Finset X) :
    weight g A₁ A₂ A₃ = ∑ P ∈ vertices (unroot g.clusters), qiNode A₁ A₂ A₃ P := by
  have hH := GeneTree.isBinaryHierarchy_clusters hnd hcov
  have hb := isBinaryHierarchy_iff_card_childClusters.1 hH
  set H := g.clusters with hH_def
  -- the term of a cluster: `QI` at its node, `0` at the root
  let θ : Finset X → ℕ := fun K =>
    if K = univ then 0 else qiNode A₁ A₂ A₃ (insert Kᶜ (childClusters H K))
  -- the term of each internal node of the traversal is that of its cluster
  have hterm : ∀ v ∈ g.internalNodes,
      QI1 (alg1Matrix A₁ A₂ A₃ (subtreeCounts A₁ A₂ A₃ v.2) (subtreeCounts A₁ A₂ A₃ v.1)) =
        θ (v.1.leafSet ∪ v.2.leafSet) := by
    rintro ⟨l, r⟩ hv
    have hinf := GeneTree.leaves_infix_of_mem_internalNodes hv
    have hndlr : (l.leaves ++ r.leaves).Nodup := hnd.sublist hinf.sublist
    have hdis : Disjoint l.leafSet r.leafSet := GeneTree.disjoint_leafSet (l := l) (r := r) hndlr
    obtain ⟨hndl, hndr, -⟩ := List.nodup_append.1 hndlr
    obtain ⟨hlH, hrH⟩ := leafSet_mem_clusters_of_mem_internalNodes hv
    have hch : childClusters H (l.leafSet ∪ r.leafSet) = {l.leafSet, r.leafSet} :=
      childClusters_union hH.1.2.2.1 hH.1.2.2.2 hlH hrH hdis
    set K := l.leafSet ∪ r.leafSet with hK
    have cnt : ∀ (t : GeneTree X), t.leaves.Nodup → subtreeCounts A₁ A₂ A₃ t =
        (#(A₁ ∩ t.leafSet), #(A₂ ∩ t.leafSet), #(A₃ ∩ t.leafSet)) := fun t ht => by
      simp only [subtreeCounts, countP_mem_eq_card ht, GeneTree.leafSet]
    -- the third row: the taxa of each part outside `K`
    have row3 : ∀ A : Finset X, #A - (#(A ∩ r.leafSet) + #(A ∩ l.leafSet)) = #(A ∩ Kᶜ) := by
      intro A
      have h1 : #(A ∩ K) = #(A ∩ r.leafSet) + #(A ∩ l.leafSet) := by
        rw [hK, inter_union_distrib_left, card_union_of_disjoint
          (hdis.mono inter_subset_right inter_subset_right), add_comm]
      have h2 := card_inter_add_card_sdiff A K
      rw [sdiff_eq_inter_compl] at h2
      omega
    have hmat : alg1Matrix A₁ A₂ A₃ (subtreeCounts A₁ A₂ A₃ r) (subtreeCounts A₁ A₂ A₃ l) =
        fun i j => interMatrix ![A₁, A₂, A₃] ![r.leafSet, l.leafSet, Kᶜ] j i := by
      rw [cnt r hndr, cnt l hndl]
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [alg1Matrix, interMatrix, addCounts, row3]
    simp only
    rw [hmat, QI1_transpose]
    by_cases hKu : K = univ
    · -- at the root the third part is empty, and every term of `QI` vanishes
      simp only [θ, hKu, ite_true, compl_univ]
      rw [QI1_eq]
      simp [interMatrix, F]
    · simp only [θ, hKu, ite_false, hch]
      obtain ⟨a, ha⟩ := GeneTree.nonempty_of_mem_clusters hlH
      obtain ⟨b, hb'⟩ := GeneTree.nonempty_of_mem_clusters hrH
      have hrl : r.leafSet ≠ l.leafSet := fun e => disjoint_left.1 hdis (e ▸ hb') hb'
      have hrK : r.leafSet ≠ Kᶜ := fun e => mem_compl.1 (e ▸ hb') (mem_union_right _ hb')
      have hlK : l.leafSet ≠ Kᶜ := fun e => mem_compl.1 (e ▸ ha) (mem_union_left _ ha)
      rw [← qiNode_eq_QI1 A₁ A₂ A₃ hrl hrK hlK]
      congr 1
      ext B
      simp only [mem_insert, mem_singleton]
      tauto
  unfold weight
  have hmap : g.internalNodes.map (fun v => θ (v.1.leafSet ∪ v.2.leafSet)) =
      (g.internalNodes.map fun v => v.1.leafSet ∪ v.2.leafSet).map θ := by
    rw [List.map_map]
    rfl
  rw [foldl_weightStep_postOrder, zero_add, List.map_congr_left hterm, hmap,
    ← List.sum_toFinset θ (nodup_map_internalNodes hnd)]
  have hfin : (g.internalNodes.map fun v => v.1.leafSet ∪ v.2.leafSet).toFinset =
      H.filter fun K => 2 ≤ #K := by
    ext K
    rw [List.mem_toFinset, mem_map_internalNodes hnd, mem_filter]
  rw [hfin, vertices_unroot_eq_image hb.1 hb.2, sum_image (injOn_insert_compl hb.1), sum_filter,
    sum_filter]
  refine sum_congr rfl fun K _ => ?_
  by_cases hK : K = univ <;> simp [hK]

/-- **WEIGHT summed over the gene trees is `w`** (`alg1:w`, Algorithm 1: "Function WEIGHT is called
for all `g ∈ G` and results are summed to compute `w` defined in Eq. (2)"). For rooted gene trees
whose leaves are the taxa, each once, the sum of WEIGHT is `w(X|Y|Z)` of Eq. (2), for any three sets of
taxa. -/
theorem alg1_sum {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) (A₁ A₂ A₃ : Finset X) :
    ∑ i, weight (G i) A₁ A₂ A₃ = w2 (fun i => unroot (G i).clusters) A₁ A₂ A₃ :=
  sum_congr rfl fun i _ => alg1 (hG i).1 (hG i).2 A₁ A₂ A₃

/-- WEIGHT summed over the gene trees is the weight of the tripartition, for pairwise disjoint parts:
the total weight of the quartet trees associated with it, each counted as many times as the gene trees
induce it (`alg1_sum` and Eq. (2), `eq2`). -/
theorem alg1_sum_weight {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ)
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    (∑ i, weight (G i) A₁ A₂ A₃ : ℝ) =
      tripartitionWeight (geneWeight fun i => unroot (G i).clusters) A₁ A₂ A₃ := by
  have hbin : ∀ i, IsBinaryTree (unroot (G i).clusters) := fun i =>
    AstralII.GeneTree.isBinaryTree_unroot (hG i).1 (hG i).2
  rw [eq2 (fun i => unroot (G i).clusters) hbin h₁₂ h₁₃ h₂₃, ← alg1_sum G hG]
  push_cast
  rfl

omit [Fintype X] [DecidableEq X] in
/-- **The traversal has `2n - 1` steps** (`alg1:time`, Section 3.1: "calculating `w` for each
tripartition requires `O(nk)` running time"). A rooted binary gene tree with `n` leaves has `2n - 1`
nodes, and each step of the loop of Algorithm 1 is charged one operation (the paper: "a `O(1)`
calculation that sums the same quantities already calculated for the children"); `k` gene trees give
at most `2nk`. -/
theorem length_postOrder (g : GeneTree X) : (postOrder g).length = 2 * g.leaves.length - 1 := by
  induction g with
  | leaf x => simp [postOrder, GeneTree.leaves]
  | node l r ihl ihr =>
    have hl := l.one_le_length_leaves
    have hr := r.one_le_length_leaves
    simp only [postOrder, List.length_append, List.length_singleton, GeneTree.leaves, ihl, ihr]
    omega

end AstralII
