module

public import AstralII.Method.RunningTime
public import AstralII.Trees

/-!
# Section 3.3: multifurcating input gene trees

Mirarab, Warnow 2015, Section 3.3 and Supplementary Fig. S14b. When a gene tree has polytomies,
each node of degree `d` divides the taxa into `d` parts. "Every resolved quartet tree induced by a
gene tree maps to two nodes in the gene tree regardless of whether the gene tree is binary or not",
and "induced quartet trees that map to only one node of the gene tree are unresolved". "Any
selection of two taxa from one part of this tripartition and one taxon from each of the remaining
two parts induces a resolved quartet tree", so "all the algorithmic assumptions of ASTRAL remain
intact, as long as for each degree `d` node in an input gene tree, we treat it as a collection of
`C(d, 3)` tripartitions", which Eq. (3) sums. The cost of a polytomy is cubic in its degree, and the
running time becomes `O(n³k|X|²)`.

## Main results

* `poly_two_nodes`, `poly_one_node`, `resolved_iff_two_nodes`, `unresolved_iff_one_node`: a set of
  four taxa maps to exactly two nodes when the gene tree resolves it, and to exactly one when it
  does not, a polytomy at which the four taxa lie in four distinct parts (`poly:two-nodes`,
  `poly:one-node`, `supp:S14b:resolved`).
* `poly_selection`: three parts of a node, two taxa from one and one from each of the others, induce
  a resolved quartet tree (`poly:selection`).
* `eq3`, `qiNode_eq_sum_powersetCard`: Eq. (3), and the same as the sum of Eq. (1) over the
  `C(d, 3)` tripartitions of the node (`eq3`, `poly:collection`).
* `poly_intact`: for every gene tree, binary or not, Eq. (3) at its nodes gives the weight of a
  tripartition (`poly:intact`).
* `supp_S14b`, `supp_S14b_unresolved`: the resolved quartet trees are counted and the unresolved
  ones left out (`supp:S14b`).
* `card_orderings`, `poly_time`, `poly_worst`, `poly_worst_strict`: the cost of a node of degree `d`
  is `d(d - 1)(d - 2)`; the running time is `O(n³k|X|²)`; a polytomy of degree `n/2` costs order
  `n³`, and the star tree, with its polytomy of degree `n`, is the worst case and the only one
  (`poly:time`, `poly:worst`).

## Conventions

* A set `q` of four taxa maps to a node `P` (`MapsTo P q`) when its taxa lie in at least three parts
  of `P`: the nodes of degree at least three of the subtree that joins them. For a resolved quartet
  tree this is ASTRAL-I's "maps" (`Astral.IsAnchoredAtVertex`, `poly_two_nodes`).
* Eq. (3) for a multipartition `M = M₁|…|M_d` given as an injective family `Fin d → Finset X`
  (`QI3`), and for a node given by its set of parts (`Astral.qiNode`).
* The operations of Eq. (3) at a node with `d` parts: one for each of its ordered triples of distinct
  parts, `d(d - 1)(d - 2)` (`Astral.orderings`).
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Nodes of a set of four taxa -/

/-- The set of taxa `q` maps to the node `P`: its taxa lie in at least three parts of `P`. -/
def MapsTo (P : Finset (Finset X)) (q : Finset X) : Prop :=
  3 ≤ #(P.filter fun B => (B ∩ q).Nonempty)

/-- The nodes of `T` to which `q` maps. -/
def mappedNodes (T : Finset (Finset X)) (q : Finset X) : Finset (Finset (Finset X)) :=
  (vertices T).filter fun P => MapsTo P q

/-- Three elements whose set has at least three members are distinct. -/
theorem ne_of_three_le_card {α : Type*} [DecidableEq α] {a b c : α}
    (h : 3 ≤ #({a, b, c} : Finset α)) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e
  · rw [insert_idem] at h
    have := card_le_two (a := a) (b := c)
    omega
  · rw [insert_eq_of_mem (s := ({b, a} : Finset α)) (by simp)] at h
    have := card_le_two (a := b) (b := a)
    omega
  · rw [insert_eq_of_mem (s := ({b} : Finset α)) (mem_singleton_self b)] at h
    have := card_le_two (a := a) (b := b)
    omega

/-- A quartet tree that a tree displays has a cherry inside a block of each node of the tree: the
side that displays it, or its complement, lies inside a block. -/
theorem exists_cherry_subset_block {T P : Finset (Finset X)} (hV : IsVertexPartition T P)
    {s : QuartetTree X} (hs : Displays T s) : ∃ Q ∈ s.val, ∃ B ∈ P, Q ⊆ B := by
  obtain ⟨A, hA, hAs⟩ := hs
  rcases hV.edge_in_block A hA with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
  · exact ⟨_, hAs, B, hB, inter_subset_left.trans hAB⟩
  · refine ⟨s.taxa \ (A ∩ s.taxa), s.sdiff_mem hAs, B, hB, fun x hx => hAB (mem_compl.2 ?_)⟩
    exact fun hxA => (mem_sdiff.1 hx).2 (mem_inter.2 ⟨hxA, (mem_sdiff.1 hx).1⟩)

/-- At a node of a tree, the taxa of a quartet tree that the tree displays map to the node exactly
when the quartet tree is associated with the node. -/
theorem mapsTo_iff_isAnchoredAtVertex {T P : Finset (Finset X)} (hV : IsVertexPartition T P)
    {s : QuartetTree X} (hs : Displays T s) : MapsTo P s.taxa ↔ IsAnchoredAtVertex P s := by
  constructor
  · intro hm
    obtain ⟨Q, hQ, B₀, hB₀, hQB⟩ := exists_cherry_subset_block hV hs
    obtain ⟨c, d, -, hR⟩ := card_eq_two.1 (s.card_of_mem (s.sdiff_mem hQ))
    have hcd : ({c, d} : Finset X) ∈ s.val := hR ▸ s.sdiff_mem hQ
    have hQ' : s.taxa \ {c, d} = Q := by
      rw [← hR, sdiff_sdiff_right_self, inter_eq_right.2 (s.subset_taxa hQ)]
    obtain ⟨Bc, hBc, hcB⟩ := hV.exists_mem_block c
    obtain ⟨Bd, hBd, hdB⟩ := hV.exists_mem_block d
    -- the blocks meeting the taxa are `B₀`, the block of `c` and the block of `d`
    have hsub : P.filter (fun B => (B ∩ s.taxa).Nonempty) ⊆ {B₀, Bc, Bd} := by
      intro B hB
      obtain ⟨hBP, x, hx⟩ := mem_filter.1 hB
      obtain ⟨hxB, hxt⟩ := mem_inter.1 hx
      by_cases hxQ : x ∈ Q
      · rw [TreeMetric.eq_of_mem_block hV hBP hB₀ hxB (hQB hxQ)]
        simp
      · have : x ∈ ({c, d} : Finset X) := hR ▸ mem_sdiff.2 ⟨hxt, hxQ⟩
        rcases mem_insert.1 this with rfl | h
        · rw [TreeMetric.eq_of_mem_block hV hBP hBc hxB hcB]
          simp
        · rw [mem_singleton.1 h] at hxB
          rw [TreeMetric.eq_of_mem_block hV hBP hBd hxB hdB]
          simp
    obtain ⟨h0c, h0d, hcd'⟩ := ne_of_three_le_card (hm.trans (card_le_card hsub))
    exact ⟨Bc, hBc, Bd, hBd, B₀, hB₀, hcd', Ne.symm h0c, Ne.symm h0d,
      Or.inl ⟨c, hcB, d, hdB, hcd, hQ' ▸ hQB⟩⟩
  · rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC, ha⟩
    obtain ⟨-, ⟨a, ha'⟩, ⟨b, hb'⟩, ⟨c, hc'⟩, -⟩ := (isAnchoredAt_iff (hV.pairwiseDisjoint A hA B hB
      hAB) (hV.pairwiseDisjoint A hA C hC hAC) (hV.pairwiseDisjoint B hB C hC hBC) s).1 ha
    have hsub : ({A, B, C} : Finset (Finset X)) ⊆ P.filter fun B => (B ∩ s.taxa).Nonempty := by
      intro D hD
      simp only [mem_insert, mem_singleton] at hD
      rcases hD with rfl | rfl | rfl
      · exact mem_filter.2 ⟨hA, a, by rw [inter_comm]; exact ha'⟩
      · exact mem_filter.2 ⟨hB, b, by rw [inter_comm]; exact hb'⟩
      · exact mem_filter.2 ⟨hC, c, by rw [inter_comm]; exact hc'⟩
    unfold MapsTo
    rw [← card_eq_three.2 ⟨A, B, C, hAB, hAC, hBC, rfl⟩]
    exact card_le_card hsub

/-- **Resolved quartet trees map to two nodes** (`poly:two-nodes`, Section 3.3: "every resolved
quartet tree induced by a gene tree maps to two nodes in the gene tree regardless of whether the
gene tree is binary or not"). For an unrooted tree, binary or not, and a quartet tree that it
induces, the nodes to which its taxa map are the nodes where the quartet tree maps in the sense of
ASTRAL-I, and there are exactly two. -/
theorem poly_two_nodes {T : Finset (Finset X)} (hT : IsUnrootedTree T) {s : QuartetTree X}
    (hs : Displays T s) :
    mappedNodes T s.taxa = (vertices T).filter (fun P => IsAnchoredAtVertex P s) ∧
      #(mappedNodes T s.taxa) = 2 := by
  have heq : mappedNodes T s.taxa = (vertices T).filter (fun P => IsAnchoredAtVertex P s) :=
    filter_congr fun P hP => mapsTo_iff_isAnchoredAtVertex (mem_filter.1 hP).2 hs
  refine ⟨heq, ?_⟩
  obtain ⟨B, C, hval, hB, hC, hBC, -⟩ := s.exists_eq_pair
  obtain ⟨x₁, x₂, -, rfl⟩ := card_eq_two.1 hB
  obtain ⟨y₁, y₂, -, rfl⟩ := card_eq_two.1 hC
  have hne : ({x₁, x₂} : Finset X) ≠ {y₁, y₂} := fun e =>
    disjoint_left.1 hBC (mem_insert_self x₁ _) (e ▸ mem_insert_self x₁ _)
  obtain ⟨u, v, huv, hf, -⟩ :=
    External.Mirarab2014.lemma1 hT hs (by rw [hval]; simp) (by rw [hval]; simp) hne
  rw [heq, hf, card_pair huv]

/-- The blocks of a node meeting a set of taxa meet it in as many taxa as it has. -/
theorem sum_card_inter_filter {T P : Finset (Finset X)} (hV : IsVertexPartition T P)
    (q : Finset X) : ∑ B ∈ P.filter (fun B => (B ∩ q).Nonempty), #(B ∩ q) = #q := by
  rw [sum_filter_of_ne fun B _ h => card_pos.1 (Nat.pos_of_ne_zero h), ← card_biUnion]
  · congr 1
    ext x
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨B, -, -, hx⟩
      exact hx
    · intro hx
      obtain ⟨B, hB, hxB⟩ := hV.exists_mem_block x
      exact ⟨B, hB, hxB, hx⟩
  · intro B hB C hC hBC
    exact (hV.pairwiseDisjoint B hB C hC hBC).mono inter_subset_left inter_subset_left

/-- **Unresolved quartets map to one node** (`poly:one-node`, Section 3.3: "induced quartet trees
that map to only one node of the gene tree are unresolved"; Supplementary Fig. S14b: "A quartet
mapped to only one node ... is an unresolved quartet"). Four taxa that an unrooted tree does not
resolve map to exactly one of its nodes, a polytomy at which they lie in four distinct parts. -/
theorem poly_one_node {T : Finset (Finset X)} (hT : IsUnrootedTree T) {q : Finset X}
    (hq : #q = 4) (hun : ∀ s ∈ treesOn q, ¬ Displays T s) :
    ∃ P, mappedNodes T q = {P} ∧ InDistinctBlocks P q ∧ 4 ≤ #P := by
  obtain ⟨P₀, ⟨hP₀, hd₀⟩, huniq⟩ := existsUnique_center hT hq hun
  have hV₀ := (mem_multifurcations.1 hP₀).1
  refine ⟨P₀, ?_, hd₀, (mem_multifurcations.1 hP₀).2⟩
  ext P
  simp only [mappedNodes, vertices, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hV, hm⟩
    by_cases hd : InDistinctBlocks P q
    · exact huniq P ⟨mem_multifurcations.2 ⟨hV, hq ▸ card_le_of_inDistinctBlocks hV.cover hd⟩, hd⟩
    · -- a block with two of the taxa would display a quartet tree on them
      exfalso
      simp only [InDistinctBlocks, not_forall, not_le] at hd
      obtain ⟨B, hB, h2⟩ := hd
      have hsum := sum_card_inter_filter hV q
      have hBf : B ∈ P.filter fun B => (B ∩ q).Nonempty :=
        mem_filter.2 ⟨hB, card_pos.1 (by omega)⟩
      rw [← add_sum_erase _ _ hBf] at hsum
      have hle : #((P.filter fun B => (B ∩ q).Nonempty).erase B) ≤
          ∑ C ∈ (P.filter fun B => (B ∩ q).Nonempty).erase B, #(C ∩ q) := by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun C hC => card_pos.2 (mem_filter.1 (mem_of_mem_erase hC)).2
      have hce := card_erase_of_mem hBf
      unfold MapsTo at hm
      have h2' : #(B ∩ q) = 2 := by omega
      exact hun _ (mem_treesOn.2 (quartetOfCherry_taxa q (B ∩ q) hq inter_subset_right h2'))
        (displays_quartetOfCherry (hV.mem B hB) hq h2')
  · rintro rfl
    refine ⟨hV₀, ?_⟩
    -- the four taxa lie in four blocks
    have hsum := sum_card_inter_filter hV₀ q
    have hle : ∑ B ∈ P.filter (fun B => (B ∩ q).Nonempty), #(B ∩ q) ≤
        #(P.filter fun B => (B ∩ q).Nonempty) := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun B hB => hd₀ B (mem_filter.1 hB).1
    unfold MapsTo
    omega

/-- A set of four taxa is resolved by an unrooted tree exactly when it maps to two of its nodes
(`supp:S14b:resolved`, Supplementary Fig. S14b: "A quartet mapped to two nodes ... is a resolved
quartet topology"). -/
theorem resolved_iff_two_nodes {T : Finset (Finset X)} (hT : IsUnrootedTree T) {q : Finset X}
    (hq : #q = 4) : (∃ s ∈ treesOn q, Displays T s) ↔ #(mappedNodes T q) = 2 := by
  constructor
  · rintro ⟨s, hs, hd⟩
    rw [← mem_treesOn.1 hs]
    exact (poly_two_nodes hT hd).2
  · intro h
    by_contra hn
    simp only [not_exists, not_and] at hn
    obtain ⟨P, hP, -⟩ := poly_one_node hT hq hn
    rw [hP, card_singleton] at h
    omega

/-- A set of four taxa is unresolved by an unrooted tree exactly when it maps to one of its
nodes. -/
theorem unresolved_iff_one_node {T : Finset (Finset X)} (hT : IsUnrootedTree T) {q : Finset X}
    (hq : #q = 4) : (∀ s ∈ treesOn q, ¬ Displays T s) ↔ #(mappedNodes T q) = 1 := by
  refine ⟨fun hun => ?_, fun h s hs hd => ?_⟩
  · obtain ⟨P, hP, -⟩ := poly_one_node hT hq hun
    rw [hP, card_singleton]
  rw [← mem_treesOn.1 hs, (poly_two_nodes hT hd).2] at h
  omega

/-- **Three parts of a polytomy** (`poly:selection`, Section 3.3: "Any selection of three parts
around the polytomy defines a tripartition. Any selection of two taxa from one part of this
tripartition and one taxon from each of the remaining two parts induces a resolved quartet tree").
Three distinct parts `B₁, B₂, B₃` of a node of an unrooted tree are pairwise disjoint, and for
`x ≠ y` in `B₁`, `z ∈ B₂` and `w ∈ B₃` the tree induces the quartet tree `xy|zw`, which is
associated with `(B₁|B₂|B₃)`. -/
theorem poly_selection {T P : Finset (Finset X)} (hP : P ∈ vertices T) {B₁ B₂ B₃ : Finset X}
    (h₁ : B₁ ∈ P) (h₂ : B₂ ∈ P) (h₃ : B₃ ∈ P) (h₁₂ : B₁ ≠ B₂) (h₁₃ : B₁ ≠ B₃) (h₂₃ : B₂ ≠ B₃)
    {x y z w : X} (hxy : x ≠ y) (hx : x ∈ B₁) (hy : y ∈ B₁) (hz : z ∈ B₂) (hw : w ∈ B₃) :
    Disjoint B₁ B₂ ∧ Disjoint B₁ B₃ ∧ Disjoint B₂ B₃ ∧
      ∃ s : QuartetTree X, s.val = {{x, y}, {z, w}} ∧ Displays T s ∧ IsAnchoredAt B₁ B₂ B₃ s := by
  have hV : IsVertexPartition T P := (mem_filter.1 hP).2
  have d₁₂ := hV.pairwiseDisjoint _ h₁ _ h₂ h₁₂
  have d₁₃ := hV.pairwiseDisjoint _ h₁ _ h₃ h₁₃
  have d₂₃ := hV.pairwiseDisjoint _ h₂ _ h₃ h₂₃
  refine ⟨d₁₂, d₁₃, d₂₃, ?_⟩
  have hzw : z ≠ w := fun e => disjoint_left.1 d₂₃ hz (e ▸ hw)
  have hout : ∀ {u}, u ∈ B₁ → u ∉ ({z, w} : Finset X) := fun hu => by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => disjoint_left.1 d₁₂ hu (e ▸ hz), fun e => disjoint_left.1 d₁₃ hu (e ▸ hw)⟩
  let s : QuartetTree X := ⟨{{x, y}, {z, w}}, isQuartetTree_pair hxy (card_pair hzw) (hout hx)
    (hout hy)⟩
  have ht : s.taxa = {x, y} ∪ {z, w} := by simp [QuartetTree.taxa, s]
  have hsplit : IsSplitBy B₂ B₃ B₁ s := by
    refine ⟨z, hz, w, hw, by simp [s], fun u hu => ?_⟩
    obtain ⟨hut, huzw⟩ := mem_sdiff.1 hu
    rw [ht, mem_union] at hut
    rcases hut with hu' | hu'
    · simp only [mem_insert, mem_singleton] at hu'
      rcases hu' with rfl | rfl
      · exact hx
      · exact hy
    · exact absurd hu' huzw
  exact ⟨s, rfl, IsAnchoredAtVertex.displays hV
    ⟨B₁, h₁, B₂, h₂, B₃, h₃, h₁₂, h₁₃, h₂₃, Or.inr (Or.inl hsplit)⟩, Or.inr (Or.inl hsplit)⟩

/-- A quartet tree with a cherry split between two blocks of a node and its other cherry inside a
third block is induced by the tree: it is the quartet tree of `poly_selection`. -/
theorem displays_of_isSplitBy {T P : Finset (Finset X)} (hP : P ∈ vertices T)
    {D₁ D₂ D₃ : Finset X} (h₁ : D₁ ∈ P) (h₂ : D₂ ∈ P) (h₃ : D₃ ∈ P) (h₁₂ : D₁ ≠ D₂)
    (h₁₃ : D₁ ≠ D₃) (h₂₃ : D₂ ≠ D₃) {s : QuartetTree X} (h : IsSplitBy D₁ D₂ D₃ s) :
    Displays T s := by
  obtain ⟨a, ha, b, hb, hab, hsub⟩ := h
  obtain ⟨x, y, hxy, hR⟩ := card_eq_two.1 (s.card_of_mem (s.sdiff_mem hab))
  obtain ⟨-, -, -, s', hs', hd, -⟩ := poly_selection hP h₃ h₁ h₂ (Ne.symm h₁₃) (Ne.symm h₂₃) h₁₂
    hxy (hsub (by rw [hR]; simp)) (hsub (by rw [hR]; simp)) ha hb
  have : s = s' := Subtype.ext (by rw [hs', s.eq_pair_of_mem hab, hR, pair_comm])
  exact this ▸ hd

/-- A quartet tree associated with a node of a tree is induced by the tree (`poly_selection`). -/
theorem displays_of_isAnchoredAtVertex {T P : Finset (Finset X)} (hP : P ∈ vertices T)
    {s : QuartetTree X} (h : IsAnchoredAtVertex P s) : Displays T s := by
  obtain ⟨D₁, h₁, D₂, h₂, D₃, h₃, h₁₂, h₁₃, h₂₃, h | h | h⟩ := h
  · exact displays_of_isSplitBy hP h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ h
  · exact displays_of_isSplitBy hP h₂ h₃ h₁ h₂₃ (Ne.symm h₁₂) (Ne.symm h₁₃) h
  · exact displays_of_isSplitBy hP h₃ h₁ h₂ (Ne.symm h₁₃) (Ne.symm h₂₃) h₁₂ h

/-! ### Equation (3) -/

/-- `QI(T, M)` of Eq. (3) for `T = A₁|A₂|A₃` and a multipartition `M = M₁|…|M_d`:
`∑_{(a,b,c) ∈ P₃} F(C_{1a}, C_{2b}, C_{3c})` over the ordered triples of distinct indices, with
`C_ij = |A_i ∩ M_j|`. -/
def QI3 {d : ℕ} (A₁ A₂ A₃ : Finset X) (M : Fin d → Finset X) : ℕ :=
  ∑ t ∈ (univ : Finset (Fin d × Fin d × Fin d)).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
    F #(A₁ ∩ M t.1) #(A₂ ∩ M t.2.1) #(A₃ ∩ M t.2.2)

omit [Fintype X] in
/-- **Equation (3)** (`eq3`, Section 3.3). For a multipartition with distinct parts, Eq. (3) is the
sum over the numberings of the parts of the node (`Astral.qiNode`); with three parts it is
Eq. (1). -/
theorem eq3 {d : ℕ} (A₁ A₂ A₃ : Finset X) {M : Fin d → Finset X} (hM : Function.Injective M) :
    QI3 A₁ A₂ A₃ M = qiNode A₁ A₂ A₃ (univ.image M) ∧
      ∀ B₁ B₂ B₃ : Finset X, QI3 A₁ A₂ A₃ ![B₁, B₂, B₃] =
        QI1 (interMatrix ![A₁, A₂, A₃] ![B₁, B₂, B₃]) := by
  refine ⟨?_, fun B₁ B₂ B₃ => ?_⟩
  · unfold QI3 qiNode
    refine sum_bij (fun t _ => (M t.1, M t.2.1, M t.2.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨a, b, c⟩ ht
      simp only [mem_filter, mem_univ, true_and] at ht
      simp only [orderings, mem_filter, mem_product, mem_image, mem_univ, true_and]
      exact ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩, hM.ne ht.1, hM.ne ht.2.1, hM.ne ht.2.2⟩
    · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [hM h.1, hM h.2.1, hM h.2.2]
    · rintro ⟨B₁, B₂, B₃⟩ hB
      simp only [orderings, mem_filter, mem_product, mem_image, mem_univ, true_and] at hB
      obtain ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩, hab, hac, hbc⟩ := hB
      refine ⟨(a, b, c), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun e => hab (e ▸ rfl), fun e => hac (e ▸ rfl), fun e => hbc (e ▸ rfl)⟩
  · have hf : (univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter
        (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) =
        {(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)} := by decide
    rw [QI3, hf, QI1_eq]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]
    simp [interMatrix]
    ring

omit [Fintype X] in
/-- **A node as a collection of `C(d, 3)` tripartitions** (`poly:collection`, Section 3.3: "for each
degree `d` node in an input gene tree, we treat it as a collection of `C(d, 3)` tripartitions").
Eq. (3) at a node is the sum, over its sets of three parts, of Eq. (1); there are `C(d, 3)` such
sets. -/
theorem qiNode_eq_sum_powersetCard (A₁ A₂ A₃ : Finset X) (P : Finset (Finset X)) :
    qiNode A₁ A₂ A₃ P = ∑ Q ∈ P.powersetCard 3, qiNode A₁ A₂ A₃ Q ∧
      #(P.powersetCard 3) = (#P).choose 3 := by
  refine ⟨?_, card_powersetCard 3 P⟩
  -- an ordering of the parts of a node is an ordering of exactly one set of three parts
  have hU : orderings P = (P.powersetCard 3).biUnion orderings := by
    ext ⟨a, b, c⟩
    simp only [orderings, mem_filter, mem_product, mem_biUnion, mem_powersetCard]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
      refine ⟨{a, b, c}, ⟨fun D hD => ?_, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩⟩,
        ⟨by simp, by simp, by simp⟩, hab, hac, hbc⟩
      simp only [mem_insert, mem_singleton] at hD
      rcases hD with rfl | rfl | rfl <;> assumption
    · rintro ⟨Q, ⟨hQP, -⟩, ⟨ha, hb, hc⟩, hab, hac, hbc⟩
      exact ⟨⟨hQP ha, hQP hb, hQP hc⟩, hab, hac, hbc⟩
  have hset : ∀ {Q : Finset (Finset X)}, #Q = 3 → ∀ {t}, t ∈ orderings Q →
      ({t.1, t.2.1, t.2.2} : Finset (Finset X)) = Q := by
    intro Q hQ t ht
    simp only [orderings, mem_filter, mem_product] at ht
    obtain ⟨⟨h1, h2, h3⟩, h12, h13, h23⟩ := ht
    refine eq_of_subset_of_card_le (fun D hD => ?_) ?_
    · simp only [mem_insert, mem_singleton] at hD
      rcases hD with rfl | rfl | rfl <;> assumption
    · rw [hQ, card_eq_three.2 ⟨_, _, _, h12, h13, h23, rfl⟩]
  unfold qiNode
  rw [hU, sum_biUnion]
  intro Q hQ Q' hQ' hne
  refine disjoint_left.2 fun t ht ht' => hne ?_
  rw [← hset (mem_powersetCard.1 hQ).2 ht, ← hset (mem_powersetCard.1 hQ').2 ht']

/-- For a quartet tree that an unrooted tree displays and each of its cherries `{a, b}`, one of the
two nodes of the quartet tree (`poly_two_nodes`) separates `a` and `b` from the other cherry: if
both separated the other cherry, they would be the node where the path from one of its taxa joins
the path from the other to `a`, and so equal. -/
theorem exists_separates_of_displays {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    {s : QuartetTree X} (hs : Displays T s) {a b : X} (hab : ({a, b} : Finset X) ∈ s.val) :
    ∃ P ∈ vertices T, Separates P a b (s.taxa \ {a, b}) := by
  obtain ⟨heq, h2⟩ := poly_two_nodes hT hs
  rw [heq] at h2
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨c, d, -, hRcd⟩ := card_eq_two.1 (s.card_of_mem (s.sdiff_mem hab))
  have hab' : s.taxa \ {c, d} = {a, b} := by
    rw [← hRcd, sdiff_sdiff_right_self, inter_eq_right.2 (s.subset_taxa hab)]
  -- every node of the quartet tree separates `c` and `d` from `a` and `b`
  have hsep : ∀ P ∈ (vertices T).filter (fun P => IsAnchoredAtVertex P s),
      Separates P c d {a, b} := by
    intro P hP
    obtain ⟨hPv, hanc⟩ := mem_filter.1 hP
    obtain ⟨a', b', hab'', hsep'⟩ := hanc.exists_separates
    rw [s.eq_pair_of_mem hab] at hab''
    rcases mem_insert.1 hab'' with h | h
    · rw [h] at hsep'
      rcases Finset.pair_eq_pair_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hsep' (hno P hPv)
      · exact absurd hsep'.symm (hno P hPv)
    · rw [mem_singleton.1 h, hRcd, hab'] at hsep'
      rcases Finset.pair_eq_pair_iff.1 (hRcd ▸ mem_singleton.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep'
      · exact hsep'.symm
  obtain ⟨P, P', hPP', hNe⟩ := card_eq_two.1 h2
  have hP : P ∈ (vertices T).filter (fun P => IsAnchoredAtVertex P s) := by rw [hNe]; simp
  have hP' : P' ∈ (vertices T).filter (fun P => IsAnchoredAtVertex P s) := by rw [hNe]; simp
  have ha : a ∈ ({a, b} : Finset X) := mem_insert_self a _
  obtain ⟨h1, h2⟩ := (hsep P hP).joinsAt (mem_filter.1 (mem_filter.1 hP).1).2 ha
  obtain ⟨h1', h2'⟩ := (hsep P' hP').joinsAt (mem_filter.1 (mem_filter.1 hP').1).2 ha
  exact hPP' (TreeMetric.JoinsAt.unique hT h1 h1' h2 h2')

/-- **The weight of a tripartition from one gene tree, binary or not.** For an unrooted gene tree
`g` and three pairwise disjoint sets `N`, the quartet trees of `g` associated with `N` number the
sum of Eq. (3) over the nodes of `g`. A quartet tree counted at a node, with its cells in three
parts of the node, is induced by `g` (`poly_selection`); a quartet tree of `g` associated with `N`
is counted at the one of its two nodes (`poly_two_nodes`) that splits its cherry across two parts
of `N`, and at no other node. -/
theorem card_filter_isAnchoredAt_displays {g : Finset (Finset X)} (hU : IsUnrootedTree g)
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    #(univ.filter fun s => IsAnchoredAt A₁ A₂ A₃ s ∧ Displays g s) =
      ∑ P ∈ vertices g, qiNode A₁ A₂ A₃ P := by
  have hVd : ∀ P ∈ vertices g, ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C := fun P hP =>
    (mem_filter.1 hP).2.pairwiseDisjoint
  have hsum : ∑ P ∈ vertices g, qiNode A₁ A₂ A₃ P = ∑ P ∈ vertices g,
      #(univ.filter fun s => ∃ t ∈ orderings P, CellAnchored A₁ A₂ A₃ t s) :=
    sum_congr rfl fun P hP => (card_filter_cellAnchored h₁₂ h₁₃ h₂₃ (hVd P hP)).symm
  -- the quartet tree split at a node: the node that separates its cherry
  have node : ∀ {P : Finset (Finset X)} {t : Finset X × Finset X × Finset X} {s : QuartetTree X},
      P ∈ vertices g → t ∈ orderings P → CellAnchored A₁ A₂ A₃ t s →
        ∃ Q, IsAnchoredWith A₁ A₂ A₃ Q s ∧ ∀ a b, ({a, b} : Finset X) ∈ s.val →
          ({a, b} : Finset X) ≠ Q → Separates P a b Q := by
    intro P t s hP ht h
    obtain ⟨d₁, d₂, d₃⟩ := disjoint_of_mem_orderings (hVd P hP) ht
    obtain ⟨Q, hQA, hQt⟩ := h.isAnchoredWith h₁₂ h₁₃ h₂₃ d₁ d₂ d₃
    simp only [orderings, mem_filter, mem_product] at ht
    exact ⟨Q, hQA, fun a b hab hne => hQt.separates ht.1.1 ht.1.2.1 ht.1.2.2 d₁ d₂ d₃ hab hne⟩
  rw [hsum, ← card_biUnion]
  · congr 1
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨ha, hd⟩
      obtain ⟨-, -, -, -, Q, hQ, hQp⟩ := (isAnchoredAt_iff h₁₂ h₁₃ h₂₃ s).1 ha
      have hQA : IsAnchoredWith A₁ A₂ A₃ Q s := ⟨hQ, ha, hQp⟩
      -- the other cherry, `a b`, and the node of `g` that separates `a`, `b` from `Q`
      have hR := s.sdiff_mem hQ
      obtain ⟨a, b, -, hReq⟩ := card_eq_two.1 (s.card_of_mem hR)
      have hab : ({a, b} : Finset X) ∈ s.val := hReq ▸ hR
      obtain ⟨u, hu, hsep⟩ := exists_separates_of_displays hU hd hab
      have hQ' : s.taxa \ {a, b} = Q := by
        rw [← hReq, sdiff_sdiff_right_self, inter_eq_right.2 (s.subset_taxa hQ)]
      rw [hQ'] at hsep
      obtain ⟨Ba, hBa, Bb, hBb, BQ, hBQ, n₁, n₂, n₃, haB, hbB, hQB⟩ := hsep
      have hV := (mem_filter.1 hu).2
      have dab := hV.pairwiseDisjoint _ hBa _ hBb n₁
      have daQ := hV.pairwiseDisjoint _ hBa _ hBQ n₂
      have dbQ := hV.pairwiseDisjoint _ hBb _ hBQ n₃
      have hsplit : IsSplitBy Ba Bb BQ s := ⟨a, haB, b, hbB, hab, hQ' ▸ hQB⟩
      obtain ⟨t, ht, hc⟩ := exists_cellAnchored h₁₂ h₁₃ h₂₃ hBa hBb hBQ dab daQ dbQ hQA
        ⟨hQ, Or.inl hsplit, Or.inr (Or.inr hQB)⟩
      exact ⟨u, hu, t, ht, hc⟩
    · rintro ⟨P, hP, t, ht, h⟩
      obtain ⟨d₁, d₂, d₃⟩ := disjoint_of_mem_orderings (hVd P hP) ht
      obtain ⟨Q, hQA, hQt⟩ := h.isAnchoredWith h₁₂ h₁₃ h₂₃ d₁ d₂ d₃
      simp only [orderings, mem_filter, mem_product] at ht
      exact ⟨hQA.2.1, displays_of_isAnchoredAtVertex hP
        ⟨t.1, ht.1.1, t.2.1, ht.1.2.1, t.2.2, ht.1.2.2, ht.2.1, ht.2.2.1, ht.2.2.2, hQt.2.1⟩⟩
  · -- a quartet tree is counted at one node only
    intro P hP P' hP' hne
    refine disjoint_filter.2 fun s _ h h' => hne ?_
    obtain ⟨t, ht, hc⟩ := h
    obtain ⟨t', ht', hc'⟩ := h'
    obtain ⟨Q, hQA, hsep⟩ := node hP ht hc
    obtain ⟨Q', hQA', hsep'⟩ := node hP' ht' hc'
    have hQQ : Q = Q' := hQA.unique h₁₂ h₁₃ h₂₃ hQA'
    subst hQQ
    obtain ⟨a, b, -, hReq⟩ := card_eq_two.1 (s.card_of_mem (s.sdiff_mem hQA.1))
    have hab : ({a, b} : Finset X) ∈ s.val := hReq ▸ s.sdiff_mem hQA.1
    obtain ⟨q, hq⟩ : Q.Nonempty := by
      rw [← card_pos, s.card_of_mem hQA.1]
      norm_num
    have hne' : ({a, b} : Finset X) ≠ Q := by
      intro e
      have : q ∈ s.taxa \ Q := by rw [hReq, e]; exact hq
      exact (mem_sdiff.1 this).2 hq
    obtain ⟨h1, h2⟩ := (hsep a b hab hne').joinsAt (mem_filter.1 hP).2 hq
    obtain ⟨h1', h2'⟩ := (hsep' a b hab hne').joinsAt (mem_filter.1 hP').2 hq
    exact TreeMetric.JoinsAt.unique hU h1 h1' h2 h2'

/-- **ASTRAL's computation stays intact** (`poly:intact`, Section 3.3: "all the algorithmic
assumptions of ASTRAL remain intact, as long as for each degree `d` node in an input gene tree, we
treat it as a collection of `C(d, 3)` tripartitions"). For unrooted gene trees, binary or not, and
three pairwise disjoint sets of taxa, the weight of the tripartition, the total weight of the quartet
trees associated with it with each counted as many times as the gene trees induce it, is the sum of
Eq. (3) over the nodes of the gene trees. The proof is ASTRAL-I's for binary gene trees (the weights of
its supplement, lean4-astral's `Astral.supp_W`), run at the nodes of any degree: each quartet tree of a
gene tree maps to exactly two of its nodes (`poly_two_nodes`), at exactly one of which the cherry that
lies inside a part of the tripartition lies inside a part of the node, where Eq. (3) counts it; and a
quartet tree that Eq. (3) counts is induced by the gene tree (`poly_selection`). -/
theorem poly_intact {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, ∑ P ∈ vertices (𝒯 i), (qiNode A₁ A₂ A₃ P : ℝ) := by
  have hswap : tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, (#(univ.filter fun s => IsAnchoredAt A₁ A₂ A₃ s ∧ Displays (𝒯 i) s) : ℝ) := by
    unfold tripartitionWeight geneWeight quartetCount
    have : ∀ s : QuartetTree X, (if IsAnchoredAt A₁ A₂ A₃ s then
        (#(univ.filter fun i => Displays (id (𝒯 i)) s) : ℝ) else 0) =
        ∑ i, if IsAnchoredAt A₁ A₂ A₃ s ∧ Displays (𝒯 i) s then (1 : ℝ) else 0 := by
      intro s
      split_ifs with h
      · rw [sum_boole]
        simp [h]
      · simp [h]
    simp_rw [this]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_boole _ _
  rw [hswap]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_sum, card_filter_isAnchoredAt_displays (h𝒯 i) h₁₂ h₁₃ h₂₃]

/-- **Resolved quartet trees counted, unresolved ones left out** (`supp:S14b`, Supplementary
Fig. S14b: "By treating the polytomy as a collection of `C(d, 3)` tripartitions ..., we ensure that
all resolved quartet trees are counted and all unresolved quartet trees are left out"). A quartet
tree is associated with a set of three parts of a node of an unrooted tree exactly when the tree
induces it. -/
theorem supp_S14b {T : Finset (Finset X)} (hT : IsUnrootedTree T) (s : QuartetTree X) :
    (∃ P ∈ vertices T, ∃ Q ∈ P.powersetCard 3, IsAnchoredAtVertex Q s) ↔ Displays T s := by
  constructor
  · rintro ⟨P, hP, Q, hQ, D₁, h₁, D₂, h₂, D₃, h₃, h₁₂, h₁₃, h₂₃, h⟩
    have hQP := (mem_powersetCard.1 hQ).1
    exact displays_of_isAnchoredAtVertex hP ⟨D₁, hQP h₁, D₂, hQP h₂, D₃, hQP h₃, h₁₂, h₁₃, h₂₃, h⟩
  · intro hd
    obtain ⟨heq, h2⟩ := poly_two_nodes hT hd
    obtain ⟨P, hP⟩ := card_pos.1 (show 0 < #(mappedNodes T s.taxa) by omega)
    rw [heq] at hP
    obtain ⟨hPv, D₁, h₁, D₂, h₂, D₃, h₃, h₁₂, h₁₃, h₂₃, h⟩ := mem_filter.1 hP
    refine ⟨P, hPv, {D₁, D₂, D₃}, mem_powersetCard.2 ⟨?_, card_eq_three.2 ⟨D₁, D₂, D₃, h₁₂, h₁₃,
      h₂₃, rfl⟩⟩, D₁, by simp, D₂, by simp, D₃, by simp, h₁₂, h₁₃, h₂₃, h⟩
    intro D hD
    simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;> assumption

omit [Fintype X] in
/-- **An unresolved quartet is not counted** (`supp:S14b:unresolved`, Supplementary Fig. S14b:
"`x₁x₂|y₁z₁` would be counted only if we choose taxa from four different partitions, and therefore
will not be counted in our collection of `C(d, 3)` tripartitions"). If the four taxa of a quartet
tree lie in four distinct parts of a node, no set of parts of the node has the quartet tree
associated with it. -/
theorem supp_S14b_unresolved {P : Finset (Finset X)} {s : QuartetTree X}
    (h : InDistinctBlocks P s.taxa) : ∀ Q ⊆ P, ¬ IsAnchoredAtVertex Q s := by
  rintro Q hQ ⟨D₁, h₁, D₂, h₂, D₃, h₃, -, -, -, ha⟩
  -- the cherry inside a part would meet that block twice
  have key : ∀ {E₁ E₂ E₃ : Finset X}, E₃ ∈ P → IsSplitBy E₁ E₂ E₃ s → False := by
    rintro E₁ E₂ E₃ hE ⟨a, -, b, -, hab, hsub⟩
    have hle := card_le_card (show s.taxa \ {a, b} ⊆ E₃ ∩ s.taxa from fun x hx =>
      mem_inter.2 ⟨hsub hx, (mem_sdiff.1 hx).1⟩)
    rw [s.card_of_mem (s.sdiff_mem hab)] at hle
    have := h E₃ hE
    omega
  rcases ha with h' | h' | h'
  · exact key (hQ h₃) h'
  · exact key (hQ h₁) h'
  · exact key (hQ h₂) h'

/-! ### The running time with polytomies -/

/-- The ordered triples of distinct elements of a finite set `s` number `|s|(|s| - 1)(|s| - 2)`. -/
theorem card_distinctTriples {α : Type*} [DecidableEq α] (s : Finset α) :
    #((s ×ˢ s ×ˢ s).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) =
      #s * (#s - 1) * (#s - 2) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := s)
    (fun t ht => (mem_product.1 (mem_filter.1 ht).1).1)]
  -- the triples starting with `a`: the pairs of distinct elements other than `a`
  have hfib : ∀ a ∈ s, #(((s ×ˢ s ×ˢ s).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      t.2.1 ≠ t.2.2).filter fun t => t.1 = a) = (#s - 1) * (#s - 2) := by
    intro a ha
    rw [card_nbij' Prod.snd (fun bc => (a, bc)) ?_ ?_ ?_ ?_, offDiag_card, card_erase_of_mem ha,
      ← Nat.mul_sub_one]
    · congr 1
    · rintro ⟨a', b, c⟩ ht
      rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product] at ht
      obtain ⟨⟨⟨-, hb, hc⟩, hab, hac, hbc⟩, rfl⟩ := ht
      rw [mem_coe, mem_offDiag, mem_erase, mem_erase]
      exact ⟨⟨Ne.symm hab, hb⟩, ⟨Ne.symm hac, hc⟩, hbc⟩
    · rintro ⟨b, c⟩ hbc
      rw [mem_coe, mem_offDiag, mem_erase, mem_erase] at hbc
      obtain ⟨⟨hba, hb⟩, ⟨hca, hc⟩, hbc⟩ := hbc
      rw [mem_coe, mem_filter, mem_filter, mem_product, mem_product]
      exact ⟨⟨⟨ha, hb, hc⟩, Ne.symm hba, Ne.symm hca, hbc⟩, rfl⟩
    · rintro ⟨a', b, c⟩ ht
      rw [mem_coe, mem_filter] at ht
      rw [← ht.2]
    · rintro ⟨b, c⟩ -
      rfl
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_assoc]

omit [Fintype X] in
/-- The ordered triples of distinct parts of a node with `d` parts number `d(d - 1)(d - 2)`:
Eq. (3) at a polytomy costs "time cubic in its degree". -/
theorem card_orderings (P : Finset (Finset X)) : #(orderings P) = #P * (#P - 1) * (#P - 2) :=
  card_distinctTriples P

/-- The operations of Eq. (3) on a gene tree for one tripartition: one for each ordered triple of
distinct parts of each of its nodes, and one for each taxon (the leaves of the traversal). -/
def polyTreeOperations (g : Finset (Finset X)) : ℕ :=
  Fintype.card X + ∑ P ∈ vertices g, #(orderings P)

/-- The operations of ASTRAL-II with gene trees that may have polytomies: ASTRAL-I's steps 1 and 3,
and for step 2 the operations of Eq. (3) on each gene tree for each allowed tripartition. -/
def polyOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒞 : Finset (Finset X)) : ℕ :=
  tripartitionOperations 𝒞 + #(allowedTripartitions 𝒞) * ∑ i, polyTreeOperations (𝒯 i) +
    recursionOperations 𝒞

/-- Three taxa in three distinct blocks of a node of an unrooted tree determine the node and the
blocks: at two distinct nodes, a block of each covers all the taxa, and at most one of the three
taxa lies in each of these two blocks. -/
theorem eq_of_mem_product_orderings {T : Finset (Finset X)} (hT : IsUnrootedTree T)
    {P P' : Finset (Finset X)} (hP : P ∈ vertices T) (hP' : P' ∈ vertices T)
    {t t' : Finset X × Finset X × Finset X} (ht : t ∈ orderings P) (ht' : t' ∈ orderings P')
    {x : X × X × X} (hx : x ∈ t.1 ×ˢ t.2.1 ×ˢ t.2.2) (hx' : x ∈ t'.1 ×ˢ t'.2.1 ×ˢ t'.2.2) :
    P = P' ∧ t = t' := by
  have hV := (mem_filter.1 hP).2
  have hV' := (mem_filter.1 hP').2
  simp only [orderings, mem_filter, mem_product] at ht ht'
  rw [mem_product, mem_product] at hx hx'
  obtain ⟨⟨h1, h2, h3⟩, n12, n13, n23⟩ := ht
  obtain ⟨⟨h1', h2', h3'⟩, n12', n13', n23'⟩ := ht'
  have hPP : P = P' := by
    by_contra hne
    obtain ⟨C, hC, C', hC', hu⟩ := hV.exists_union_eq_univ hT hV' hne
    have mC : ∀ {B : Finset X} {z : X}, B ∈ P → z ∈ B → z ∈ C → B = C :=
      fun hB hzB hzC => TreeMetric.eq_of_mem_block hV hB hC hzB hzC
    have mC' : ∀ {B : Finset X} {z : X}, B ∈ P' → z ∈ B → z ∈ C' → B = C' :=
      fun hB hzB hzC => TreeMetric.eq_of_mem_block hV' hB hC' hzB hzC
    have cov : ∀ z, z ∈ C ∨ z ∈ C' := fun z => mem_union.1 (hu ▸ mem_univ z)
    rcases cov x.1 with a1 | a1 <;> rcases cov x.2.1 with a2 | a2 <;>
      rcases cov x.2.2 with a3 | a3
    · exact n12 ((mC h1 hx.1 a1).trans (mC h2 hx.2.1 a2).symm)
    · exact n12 ((mC h1 hx.1 a1).trans (mC h2 hx.2.1 a2).symm)
    · exact n13 ((mC h1 hx.1 a1).trans (mC h3 hx.2.2 a3).symm)
    · exact n23' ((mC' h2' hx'.2.1 a2).trans (mC' h3' hx'.2.2 a3).symm)
    · exact n23 ((mC h2 hx.2.1 a2).trans (mC h3 hx.2.2 a3).symm)
    · exact n13' ((mC' h1' hx'.1 a1).trans (mC' h3' hx'.2.2 a3).symm)
    · exact n12' ((mC' h1' hx'.1 a1).trans (mC' h2' hx'.2.1 a2).symm)
    · exact n12' ((mC' h1' hx'.1 a1).trans (mC' h2' hx'.2.1 a2).symm)
  subst hPP
  exact ⟨rfl, Prod.ext (TreeMetric.eq_of_mem_block hV h1 h1' hx.1 hx'.1)
    (Prod.ext (TreeMetric.eq_of_mem_block hV h2 h2' hx.2.1 hx'.2.1)
      (TreeMetric.eq_of_mem_block hV h3 h3' hx.2.2 hx'.2.2))⟩

/-- Over the nodes of an unrooted tree on `n` taxa, the triples of taxa in three distinct blocks
number at most `n(n - 1)(n - 2)`: a triple of distinct taxa lies in three distinct blocks of at
most one node, in one way. -/
theorem sum_sum_card_mul_le {T : Finset (Finset X)} (hT : IsUnrootedTree T) :
    ∑ P ∈ vertices T, ∑ t ∈ orderings P, #t.1 * #t.2.1 * #t.2.2 ≤
      Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) := by
  have hcard : ∀ t : Finset X × Finset X × Finset X,
      #t.1 * #t.2.1 * #t.2.2 = #(t.1 ×ˢ t.2.1 ×ˢ t.2.2) := fun t => by
    rw [card_product, card_product, mul_assoc]
  simp_rw [hcard]
  rw [← card_univ, ← card_distinctTriples, ← sum_congr rfl fun P hP => card_biUnion
    (s := orderings P) (t := fun t => t.1 ×ˢ t.2.1 ×ˢ t.2.2) fun t ht t' ht' hne =>
      disjoint_left.2 fun x hx hx' => hne (eq_of_mem_product_orderings hT hP hP ht ht' hx hx').2,
    ← card_biUnion]
  · refine card_le_card fun x hx => ?_
    simp only [mem_biUnion] at hx
    obtain ⟨P, hP, t, ht, hx⟩ := hx
    have hV := (mem_filter.1 hP).2
    simp only [orderings, mem_filter, mem_product] at ht
    rw [mem_product, mem_product] at hx
    obtain ⟨⟨h1, h2, h3⟩, n12, n13, n23⟩ := ht
    have hne : ∀ {B C : Finset X} {y z : X}, B ∈ P → C ∈ P → B ≠ C → y ∈ B → z ∈ C → y ≠ z :=
      fun hB hC hBC hy hz e => disjoint_left.1 (hV.pairwiseDisjoint _ hB _ hC hBC) hy (e ▸ hz)
    simp only [mem_filter, mem_product, mem_univ, true_and]
    exact ⟨hne h1 h2 n12 hx.1 hx.2.1, hne h1 h3 n13 hx.1 hx.2.2, hne h2 h3 n23 hx.2.1 hx.2.2⟩
  · intro P hP P' hP' hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    simp only [mem_biUnion] at hx hx'
    obtain ⟨t, ht, hx⟩ := hx
    obtain ⟨t', ht', hx'⟩ := hx'
    exact (eq_of_mem_product_orderings hT hP hP' ht ht' hx hx').1

/-- At a node of an unrooted tree, each ordered triple of distinct parts holds a triple of taxa. -/
theorem card_orderings_le_sum {T P : Finset (Finset X)} (hT : IsUnrootedTree T)
    (hP : P ∈ vertices T) : #(orderings P) ≤ ∑ t ∈ orderings P, #t.1 * #t.2.1 * #t.2.2 := by
  have hV := (mem_filter.1 hP).2
  rw [card_eq_sum_ones]
  refine sum_le_sum fun t ht => ?_
  simp only [orderings, mem_filter, mem_product] at ht
  have h1 := card_pos.2 (hT.nonempty_of_mem (hV.mem _ ht.1.1))
  have h2 := card_pos.2 (hT.nonempty_of_mem (hV.mem _ ht.1.2.1))
  have h3 := card_pos.2 (hT.nonempty_of_mem (hV.mem _ ht.1.2.2))
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-- The ordered triples of distinct parts of the nodes of an unrooted tree on `n` taxa number at
most `n(n - 1)(n - 2)`. -/
theorem sum_card_orderings_le {T : Finset (Finset X)} (hT : IsUnrootedTree T) :
    ∑ P ∈ vertices T, #(orderings P) ≤
      Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) :=
  (sum_le_sum fun _ hP => card_orderings_le_sum hT hP).trans (sum_sum_card_mul_le hT)

/-- `n + n(n - 1)(n - 2) ≤ n³`. -/
theorem add_mul_sub_le_pow_three (n : ℕ) : n + n * (n - 1) * (n - 2) ≤ n ^ 3 := by
  rcases n with _ | _ | _ | m
  · simp
  · simp
  · simp
  · rw [show m + 1 + 1 + 1 - 1 = m + 2 by omega, show m + 1 + 1 + 1 - 2 = m + 1 by omega]
    nlinarith

/-- **The running time with polytomies** (`poly:time`, Section 3.3: "analyzing each polytomy
requires time cubic in its degree ...; in this case, the running time is `O(n³k|X|²)`"). For `k ≥ 1`
unrooted gene trees on `n` taxa, binary or not, Eq. (3) costs at most `n + n(n - 1)(n - 2)` per gene
tree and tripartition, and ASTRAL-II at most `24 n³ k |X|²` operations.

Departure from the paper: the paper bounds the cost through its worst case, "all gene trees have a
polytomy with `d = n/2`", which is not the worst case (`poly_worst_strict`) and would not bound a gene
tree with several polytomies. The bound is proved instead by counting triples of taxa: each ordered
triple of distinct parts of a node holds a triple of distinct taxa, and a triple of distinct taxa lies
in distinct parts of at most one node, in one order. -/
theorem poly_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    (∀ i, polyTreeOperations (𝒯 i) ≤
        Fintype.card X + Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2)) ∧
      polyOperations 𝒯 (sides 𝒳) ≤ 24 * Fintype.card X ^ 3 * k * #𝒳 ^ 2 := by
  have htree : ∀ i, polyTreeOperations (𝒯 i) ≤
      Fintype.card X + Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) := fun i =>
    Nat.add_le_add_left (sum_card_orderings_le (h𝒯 i)) _
  refine ⟨htree, ?_⟩
  -- steps 1 and 3, and the allowed tripartitions, as in ASTRAL-I
  have hc : #(sides 𝒳) ≤ 2 * #𝒳 := card_sides_le h𝒳
  have hci : #(insert univ (sides 𝒳)) ≤ 2 * #𝒳 + 1 := (card_insert_le _ _).trans (by omega)
  have hprod : #((insert univ (sides 𝒳)) ×ˢ (sides 𝒳)) ≤ 6 * #𝒳 ^ 2 := by
    rw [card_product]
    calc #(insert univ (sides 𝒳)) * #(sides 𝒳) ≤ (2 * #𝒳 + 1) * (2 * #𝒳) :=
          Nat.mul_le_mul hci hc
      _ ≤ 6 * #𝒳 ^ 2 := by nlinarith
  have h1 : tripartitionOperations (sides 𝒳) ≤ Fintype.card X * (6 * #𝒳 ^ 2) :=
    Nat.mul_le_mul_left _ hprod
  have h2 : #(allowedTripartitions (sides 𝒳)) ≤ 6 * #𝒳 ^ 2 :=
    (card_le_card (filter_subset _ _)).trans hprod
  have h3 : ∑ i, polyTreeOperations (𝒯 i) ≤ k * Fintype.card X ^ 3 := by
    calc ∑ i, polyTreeOperations (𝒯 i) ≤ ∑ _i : Fin k, Fintype.card X ^ 3 :=
          sum_le_sum fun i _ => (htree i).trans (add_mul_sub_le_pow_three _)
      _ = k * Fintype.card X ^ 3 := by simp
  have h4 : recursionOperations (sides 𝒳) ≤ 6 * #𝒳 ^ 2 := by
    unfold recursionOperations
    calc ∑ A ∈ insert univ (sides 𝒳), #((sides 𝒳).filter fun A' => A' ⊂ A)
        ≤ ∑ _A ∈ insert univ (sides 𝒳), #(sides 𝒳) := sum_le_sum fun A _ => card_filter_le _ _
      _ = #((insert univ (sides 𝒳)) ×ˢ (sides 𝒳)) := by rw [sum_const, smul_eq_mul, card_product]
      _ ≤ 6 * #𝒳 ^ 2 := hprod
  have htot : polyOperations 𝒯 (sides 𝒳) ≤ Fintype.card X * (6 * #𝒳 ^ 2) +
      6 * #𝒳 ^ 2 * (k * Fintype.card X ^ 3) + 6 * #𝒳 ^ 2 := by
    unfold polyOperations
    exact add_le_add (add_le_add h1 (Nat.mul_le_mul h2 h3)) h4
  rcases Nat.eq_zero_or_pos #𝒳 with hx | hx
  · rw [hx] at htot ⊢
    simpa using htot
  · -- a bipartition has a taxon
    obtain ⟨b, hb⟩ := card_pos.1 hx
    obtain ⟨A, ⟨a, -⟩, -, -⟩ := h𝒳 b hb
    have hn : 1 ≤ Fintype.card X := Fintype.card_pos_iff.2 ⟨a⟩
    have hnk : Fintype.card X ≤ Fintype.card X ^ 3 * k := by
      calc Fintype.card X = Fintype.card X ^ 1 := (pow_one _).symm
        _ ≤ Fintype.card X ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
        _ ≤ Fintype.card X ^ 3 * k := Nat.le_mul_of_pos_right _ hk
    have hnk' : 1 ≤ Fintype.card X ^ 3 * k := hn.trans hnk
    calc polyOperations 𝒯 (sides 𝒳) ≤ Fintype.card X * (6 * #𝒳 ^ 2) +
          6 * #𝒳 ^ 2 * (k * Fintype.card X ^ 3) + 6 * #𝒳 ^ 2 := htot
      _ ≤ (Fintype.card X ^ 3 * k) * (6 * #𝒳 ^ 2) + 6 * #𝒳 ^ 2 * (k * Fintype.card X ^ 3) +
          (Fintype.card X ^ 3 * k) * (6 * #𝒳 ^ 2) := by
        refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hnk) le_rfl) ?_
        calc 6 * #𝒳 ^ 2 = 1 * (6 * #𝒳 ^ 2) := (one_mul _).symm
          _ ≤ _ := Nat.mul_le_mul_right _ hnk'
      _ ≤ 24 * Fintype.card X ^ 3 * k * #𝒳 ^ 2 := by ring_nf; omega

/-- With at least three taxa, the star tree costs `n + n(n - 1)(n - 2)`. -/
theorem polyTreeOperations_starTree (hn : 3 ≤ Fintype.card X) :
    polyTreeOperations (starTree : Finset (Finset X)) =
      Fintype.card X + Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) := by
  rw [polyTreeOperations, vertices_starTree hn, sum_singleton, card_orderings,
    card_image_of_injective _ singleton_injective, card_univ]

/-- **The worst case** (`poly:worst`, Section 3.3: "the worst case is when all gene trees have a
polytomy with `d = n/2`"). A gene tree with a node of degree `d` costs at least `d(d - 1)(d - 2)`
per tripartition, of order `n³` for `d = n/2`. The star tree, an unrooted tree whose single polytomy
has degree `n`, costs `n + n(n - 1)(n - 2)`, the bound of `poly_time`; by `poly_worst_strict`, every
other gene tree costs less. -/
theorem poly_worst {g P : Finset (Finset X)} (hP : P ∈ vertices g) (hn : 3 ≤ Fintype.card X) :
    #P * (#P - 1) * (#P - 2) ≤ ∑ Q ∈ vertices g, #(orderings Q) ∧
      IsUnrootedTree (starTree : Finset (Finset X)) ∧
      polyTreeOperations (starTree : Finset (Finset X)) =
        Fintype.card X + Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) := by
  refine ⟨?_, isUnrootedTree_starTree (by omega), ?_⟩
  · rw [← card_orderings]
    exact single_le_sum (f := fun Q => #(orderings Q)) (fun _ _ => Nat.zero_le _) hP
  · exact polyTreeOperations_starTree hn

/-- **The star tree is the only worst case.** With at least three taxa, every unrooted gene tree
other than the star tree costs strictly less than the star tree; a gene tree with a polytomy of
degree `n/2` is not a worst case. Such a tree has a side `A` with at least two taxa on each side of
the split, and the node at one end of its edge has the block `Aᶜ`, whose orderings each hold more
than one triple of taxa. -/
theorem poly_worst_strict (hn : 3 ≤ Fintype.card X) {g : Finset (Finset X)}
    (hg : IsUnrootedTree g) (hne : g ≠ starTree) :
    polyTreeOperations g < polyTreeOperations (starTree : Finset (Finset X)) := by
  rw [polyTreeOperations_starTree hn, polyTreeOperations]
  refine Nat.add_lt_add_left (lt_of_lt_of_le ?_ (sum_sum_card_mul_le hg)) _
  have hS := hg.isSplitFamily (by omega)
  -- a side of `g` with at least two taxa on each side: `g` holds all the trivial splits
  obtain ⟨A, hA, hA2, hAc2⟩ : ∃ A ∈ g, 2 ≤ #A ∧ 2 ≤ #Aᶜ := by
    by_contra hno
    simp only [not_exists, not_and, not_le] at hno
    apply hne
    ext A
    simp only [starTree, mem_union, mem_image, mem_univ, true_and]
    constructor
    · intro hA
      have h1 := card_pos.2 (hS.nonempty A hA)
      have h2 := card_pos.2 (hS.compl_nonempty A hA)
      by_cases h : 2 ≤ #A
      · obtain ⟨x, hx⟩ := card_eq_one.1 (show #Aᶜ = 1 by have := hno A hA h; omega)
        exact Or.inr ⟨x, by rw [← hx, compl_compl]⟩
      · obtain ⟨x, hx⟩ := card_eq_one.1 (show #A = 1 by omega)
        exact Or.inl ⟨x, hx.symm⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact hS.singleton_mem x
      · exact hS.compl_mem _ (hS.singleton_mem x)
  -- the node at the end of its edge on the side of `A`, with the block `Aᶜ`
  obtain ⟨y, hy⟩ := hS.compl_nonempty A hA
  have hV := TreeMetric.isVertexPartition_nodeOfSide hS hA (mem_compl.1 hy) hA2
  have hP : TreeMetric.nodeOfSide g y A ∈ vertices g := mem_filter.2 ⟨mem_univ _, hV⟩
  have hAc : Aᶜ ∈ TreeMetric.nodeOfSide g y A := mem_insert_self _ _
  obtain ⟨D, hD, hDA, -⟩ := TreeMetric.exists_block_ne hV Aᶜ Aᶜ
  obtain ⟨E, hE, hEA, hED⟩ := TreeMetric.exists_block_ne hV Aᶜ D
  have ht : (Aᶜ, D, E) ∈ orderings (TreeMetric.nodeOfSide g y A) := by
    simp only [orderings, mem_filter, mem_product]
    exact ⟨⟨hAc, hD, hE⟩, Ne.symm hDA, Ne.symm hEA, Ne.symm hED⟩
  refine sum_lt_sum (fun P hP' => card_orderings_le_sum hg hP') ⟨_, hP, ?_⟩
  rw [card_eq_sum_ones]
  refine sum_lt_sum (fun t ht' => ?_) ⟨_, ht, ?_⟩
  · simp only [orderings, mem_filter, mem_product] at ht'
    have h1 := card_pos.2 (hg.nonempty_of_mem (hV.mem _ ht'.1.1))
    have h2 := card_pos.2 (hg.nonempty_of_mem (hV.mem _ ht'.1.2.1))
    have h3 := card_pos.2 (hg.nonempty_of_mem (hV.mem _ ht'.1.2.2))
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  · have h2 := card_pos.2 (hg.nonempty_of_mem (hV.mem _ hD))
    have h3 := card_pos.2 (hg.nonempty_of_mem (hV.mem _ hE))
    calc 1 < 2 * 1 * 1 := by norm_num
      _ ≤ #Aᶜ * #D * #E := Nat.mul_le_mul (Nat.mul_le_mul hAc2 h2) h3

end AstralII
