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
  four taxa maps to exactly two nodes when the gene tree resolves it, and to exactly one when it does
  not (`poly:two-nodes`, `poly:one-node`).
* `poly_selection`: three parts of a node, two taxa from one and one from each of the others, induce
  a resolved quartet tree (`poly:selection`).
* `eq3`, `qiNode_eq_sum_powersetCard`: Eq. (3), and the same as the sum of Eq. (1) over the
  `C(d, 3)` tripartitions of the node (`eq3`).
* `poly_intact`: for every gene tree, binary or not, Eq. (3) at its nodes gives the weight of a
  tripartition (`poly:intact`).
* `supp_S14b`, `supp_S14b_unresolved`: the resolved quartet trees are counted and the unresolved
  ones left out (`supp:S14b`).
* `card_orderings`, `poly_time`, `poly_worst`: the cost of a node of degree `d` is
  `d(d - 1)(d - 2)`; the running time is `O(n³k|X|²)`; a polytomy of degree `n/2` costs order `n³`,
  and the star tree, with its polytomy of degree `n`, is the worst case (`poly:time`,
  `poly:worst`).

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

/-- **Resolved quartet trees map to two nodes** (`poly:two-nodes`, Section 3.3: "every resolved
quartet tree induced by a gene tree maps to two nodes in the gene tree regardless of whether the
gene tree is binary or not"). For an unrooted tree, binary or not, and a quartet tree that it
induces, the nodes to which its taxa map are the nodes where the quartet tree maps in the sense of
ASTRAL-I, and there are exactly two. -/
theorem poly_two_nodes {T : Finset (Finset X)} (hT : IsUnrootedTree T) {s : QuartetTree X}
    (hs : Displays T s) :
    mappedNodes T s.taxa = (vertices T).filter (fun P => IsAnchoredAtVertex P s) ∧
      #(mappedNodes T s.taxa) = 2 := by
  sorry

/-- **Unresolved quartets map to one node** (`poly:one-node`, Section 3.3: "induced quartet trees
that map to only one node of the gene tree are unresolved"; Supplementary Fig. S14b: "A quartet
mapped to only one node ... is an unresolved quartet"). Four taxa that an unrooted tree does not
resolve map to exactly one of its nodes, a polytomy at which they lie in four distinct parts. -/
theorem poly_one_node {T : Finset (Finset X)} (hT : IsUnrootedTree T) {q : Finset X}
    (hq : #q = 4) (hun : ∀ s ∈ treesOn q, ¬ Displays T s) :
    #(mappedNodes T q) = 1 := by
  sorry

/-- A set of four taxa is resolved by an unrooted tree exactly when it maps to two of its nodes
(Supplementary Fig. S14b: "A quartet mapped to two nodes ... is a resolved quartet topology"). -/
theorem resolved_iff_two_nodes {T : Finset (Finset X)} (hT : IsUnrootedTree T) {q : Finset X}
    (hq : #q = 4) : (∃ s ∈ treesOn q, Displays T s) ↔ #(mappedNodes T q) = 2 := by
  sorry

/-- A set of four taxa is unresolved by an unrooted tree exactly when it maps to one of its
nodes. -/
theorem unresolved_iff_one_node {T : Finset (Finset X)} (hT : IsUnrootedTree T) {q : Finset X}
    (hq : #q = 4) : (∀ s ∈ treesOn q, ¬ Displays T s) ↔ #(mappedNodes T q) = 1 := by
  sorry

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
  sorry

/-! ### Equation (3) -/

/-- `QI(T, M)` of Eq. (3) for `T = A₁|A₂|A₃` and a multipartition `M = M₁|…|M_d`:
`∑_{(a,b,c) ∈ P₃} F(C_{1a}, C_{2b}, C_{3c})` over the ordered triples of distinct indices, with
`C_ij = |A_i ∩ M_j|`. -/
def QI3 {d : ℕ} (A₁ A₂ A₃ : Finset X) (M : Fin d → Finset X) : ℕ :=
  ∑ t ∈ (univ : Finset (Fin d × Fin d × Fin d)).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
    F #(A₁ ∩ M t.1) #(A₂ ∩ M t.2.1) #(A₃ ∩ M t.2.2)

/-- **Equation (3)** (`eq3`, Section 3.3). For a multipartition with distinct parts, Eq. (3) is the
sum over the numberings of the parts of the node (`Astral.qiNode`); with three parts it is
Eq. (1). -/
theorem eq3 {d : ℕ} (A₁ A₂ A₃ : Finset X) {M : Fin d → Finset X} (hM : Function.Injective M) :
    QI3 A₁ A₂ A₃ M = qiNode A₁ A₂ A₃ (univ.image M) ∧
      ∀ B₁ B₂ B₃ : Finset X, QI3 A₁ A₂ A₃ ![B₁, B₂, B₃] =
        QI1 (interMatrix ![A₁, A₂, A₃] ![B₁, B₂, B₃]) := by
  sorry

/-- **A node as a collection of `C(d, 3)` tripartitions** (Section 3.3: "for each degree `d` node in
an input gene tree, we treat it as a collection of `C(d, 3)` tripartitions"). Eq. (3) at a node is the
sum, over its sets of three parts, of Eq. (1); there are `C(d, 3)` such sets. -/
theorem qiNode_eq_sum_powersetCard (A₁ A₂ A₃ : Finset X) (P : Finset (Finset X)) :
    qiNode A₁ A₂ A₃ P = ∑ Q ∈ P.powersetCard 3, qiNode A₁ A₂ A₃ Q ∧
      #(P.powersetCard 3) = (#P).choose 3 := by
  sorry

/-- **ASTRAL's computation stays intact** (`poly:intact`, Section 3.3: "all the algorithmic
assumptions of ASTRAL remain intact, as long as for each degree `d` node in an input gene tree, we
treat it as a collection of `C(d, 3)` tripartitions"). For unrooted gene trees, binary or not, and
three pairwise disjoint sets of taxa, the weight of the tripartition, the total weight of the quartet
trees associated with it with each counted as many times as the gene trees induce it, is the sum of
Eq. (3) over the nodes of the gene trees. -/
theorem poly_intact {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, ∑ P ∈ vertices (𝒯 i), (qiNode A₁ A₂ A₃ P : ℝ) := by
  sorry

/-- **Resolved quartet trees counted, unresolved ones left out** (`supp:S14b`, Supplementary
Fig. S14b: "By treating the polytomy as a collection of `C(d, 3)` tripartitions ..., we ensure that
all resolved quartet trees are counted and all unresolved quartet trees are left out"). A quartet
tree is associated with a set of three parts of a node of an unrooted tree exactly when the tree
induces it. -/
theorem supp_S14b {T : Finset (Finset X)} (hT : IsUnrootedTree T) (s : QuartetTree X) :
    (∃ P ∈ vertices T, ∃ Q ∈ P.powersetCard 3, IsAnchoredAtVertex Q s) ↔ Displays T s := by
  sorry

/-- **An unresolved quartet is not counted** (`supp:S14b:unresolved`, Supplementary Fig. S14b:
"`x₁x₂|y₁z₁` would be counted only if we choose taxa from four different partitions, and therefore
will not be counted in our collection of `C(d, 3)` tripartitions"). If the four taxa of a quartet
tree lie in four distinct parts of a node, no set of parts of the node has the quartet tree
associated with it. -/
theorem supp_S14b_unresolved {P : Finset (Finset X)} {s : QuartetTree X}
    (h : InDistinctBlocks P s.taxa) : ∀ Q ⊆ P, ¬ IsAnchoredAtVertex Q s := by
  sorry

/-! ### The running time with polytomies -/

/-- The ordered triples of distinct parts of a node with `d` parts number `d(d - 1)(d - 2)`:
Eq. (3) at a polytomy costs "time cubic in its degree". -/
theorem card_orderings (P : Finset (Finset X)) : #(orderings P) = #P * (#P - 1) * (#P - 2) := by
  sorry

/-- The operations of Eq. (3) on a gene tree for one tripartition: one for each ordered triple of
distinct parts of each of its nodes, and one for each taxon (the leaves of the traversal). -/
def polyTreeOperations (g : Finset (Finset X)) : ℕ :=
  Fintype.card X + ∑ P ∈ vertices g, #(orderings P)

/-- The operations of ASTRAL-II with gene trees that may have polytomies: ASTRAL-I's steps 1 and 3,
and for step 2 the operations of Eq. (3) on each gene tree for each allowed tripartition. -/
def polyOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒞 : Finset (Finset X)) : ℕ :=
  tripartitionOperations 𝒞 + #(allowedTripartitions 𝒞) * ∑ i, polyTreeOperations (𝒯 i) +
    recursionOperations 𝒞

/-- **The running time with polytomies** (`poly:time`, Section 3.3: "analyzing each polytomy
requires time cubic in its degree ...; in this case, the running time is `O(n³k|X|²)`"). For `k ≥ 1`
unrooted gene trees on `n` taxa, binary or not, Eq. (3) costs at most `n + n(n - 1)(n - 2)` per gene
tree and tripartition, and ASTRAL-II at most `24 n³ k |X|²` operations. -/
theorem poly_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    (∀ i, polyTreeOperations (𝒯 i) ≤
        Fintype.card X + Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2)) ∧
      polyOperations 𝒯 (sides 𝒳) ≤ 24 * Fintype.card X ^ 3 * k * #𝒳 ^ 2 := by
  sorry

/-- **The worst case** (`poly:worst`, Section 3.3: "the worst case is when all gene trees have a
polytomy with `d = n/2`"). A gene tree with a node of degree `d` costs at least `d(d - 1)(d - 2)`
per tripartition, order `n³` for `d = n/2`; but the star tree, with its single polytomy of degree
`n`, costs `n + n(n - 1)(n - 2)`, the largest cost of any gene tree. -/
theorem poly_worst {g : Finset (Finset X)} (hg : IsUnrootedTree g) {P : Finset (Finset X)}
    (hP : P ∈ vertices g) (hn : 3 ≤ Fintype.card X) :
    #P * (#P - 1) * (#P - 2) ≤ ∑ Q ∈ vertices g, #(orderings Q) ∧
      IsUnrootedTree (starTree : Finset (Finset X)) ∧
      polyTreeOperations (starTree : Finset (Finset X)) =
        Fintype.card X + Fintype.card X * (Fintype.card X - 1) * (Fintype.card X - 2) := by
  sorry

end AstralII
