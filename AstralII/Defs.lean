module

public import Mathlib

/-!
# The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/AstralII/Challenge.lean` (formalize-math-paper, `references/palomar.md`, Section 2). They
are in the namespace `AstralIIChallenge`, with the Challenge's theorems.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `Phylogenetics` or from any other repository of the collection. The library states the
paper's results with the definitions of `Phylogenetics`, of lean4-astral and of its own modules,
which have the same text, and proves that the two agree (`AstralII.Bridge`).

The definitions of the multispecies coalescent, of unrooted trees and quartet trees, and of ASTRAL's
dynamic program are those of lean4-astral's Challenge (`Astral/Defs.lean` at commit `c111153`,
Apache-2.0), in this namespace. Those of ASTRAL-II follow.

## Conventions

* Taxa form a finite type `X`; gene lineages a finite type `L`, sampled from the taxa by `s : L → X`
  (here one lineage per taxon, `s = id`). A rooted tree is the set of its clusters; a hierarchy
  contains `X` and every singleton, has nonempty clusters, any two nested or disjoint. An unrooted
  tree is the set of the sides of its splits, pendant edges included (`unroot H` for a hierarchy
  `H`). A node of degree at least three of an unrooted tree is the partition of the taxa it induces
  (`IsVertexPartition`).
* A quartet tree `ab|cd` is the pair `{{a, b}, {c, d}}` of its cherries; a tree displays it when one
  of its sides meets `{a, b, c, d}` in a cherry.
* A bipartition is the pair `{A, Aᶜ}` of its two nonempty sides; `sides 𝒳` is the set `X'` of the
  sides of the bipartitions in `𝒳`.
* ASTRAL's recursion `astralValue` takes values in `WithBot ℝ`, `⊥` when a cluster has no binary
  tree with clusters in `X'`; backtracking (`IsTraceback`) chooses among the optimal splits by any
  rule; `Returns 𝒯 𝒳 T` says that ASTRAL returns a tree, and every tree it can return is `T`.
* A rooted gene tree for Algorithm 1 is a `GeneTree`, a rooted binary tree with leaves labelled by
  taxa.
* The heuristics of ASTRAL-II are random: their definitions are relations (`IsGreedyConsensus`,
  `UpgmaRun`, `Alg3Tree`, `AddedTree`) that hold of every result that some run can give.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace AstralIIChallenge

open Finset MeasureTheory

section Kingman

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The roots of a forest `F`: its maximal clusters. -/
def roots (F : Finset (Finset L)) : Finset (Finset L) :=
  F.filter fun A => ∀ B ∈ F, A ⊆ B → B = A

/-- The generator of Kingman's coalescent on forests. From a forest `F` with `k` roots, each of
the `k.choose 2` pairs of distinct roots `A, B` merges at rate `1`; the merge adds the cluster
`A ∪ B` to `F`. -/
noncomputable def kingmanGenerator : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G =>
    if G = F then -((#(roots F)).choose 2 : ℝ)
    else if ∃ A ∈ roots F, ∃ B ∈ roots F, A ≠ B ∧ G = insert (A ∪ B) F then 1 else 0

/-- The transition probabilities of Kingman's coalescent on forests over a time `t`, in
coalescent units: the matrix exponential `exp (t • Q)` of the generator. -/
noncomputable def kingmanTransition (t : ℝ) : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  NormedSpace.exp (t • kingmanGenerator)

/-- The transition probabilities of Kingman's coalescent on forests over an infinite time: the
entrywise limits of `kingmanTransition t` as `t → ∞`. -/
noncomputable def kingmanAbsorption : Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  fun F G => Filter.limUnder Filter.atTop fun t : ℝ => kingmanTransition t F G

end Kingman

section MultispeciesCoalescent

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-- A hierarchy of clusters on `X`: a rooted tree on `X` given by its clusters. It contains `X` and
every singleton, its clusters are nonempty, and any two of them are nested or disjoint. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The children of a cluster `A` in a family `H` of clusters: the maximal members of `H`
strictly contained in `A`. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The forest of singleton clusters `{l}` of the lineages `l` sampled from the taxa in `A` (at an
internal cluster these singletons already belong to the forests of its children). -/
def sampledForest (s : L → X) (A : Finset X) : Finset (Finset L) :=
  (univ.filter fun l => s l ∈ A).image fun l => {l}

/-- The population on the edge above the cluster `A`: Kingman's coalescent runs for the time
`len A`, or, above the root `A = univ`, for an infinite time. -/
noncomputable def populationKernel (len : Finset X → ℝ) (A : Finset X) :
    Matrix (Finset (Finset L)) (Finset (Finset L)) ℝ :=
  if A = univ then kingmanAbsorption else kingmanTransition (len A)

/-- The multispecies coalescent on the species tree with clusters `H` and edge lengths `len`,
with lineages sampled according to `s : L → X`: `forestDist H len s A G` is the probability that
the forest of gene lineages leaving the population above the cluster `A` (at its ancient end) is
`G`. The forests leaving the populations of the children of `A` are independent; their union,
together with the singletons of the lineages sampled at `A`, enters the population above `A`. -/
noncomputable def forestDist (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X)
    (A : Finset X) (G : Finset (Finset L)) : ℝ :=
  ∑ f : childClusters H A → Finset (Finset L),
    (∏ B : childClusters H A, forestDist H len s B (f B)) *
      populationKernel len A (univ.sup f ∪ sampledForest s A) G
termination_by #A
decreasing_by exact card_lt_card (mem_filter.1 B.2).2.1

/-- A rooted species tree on the taxa `X`: a hierarchy of clusters on `X`, with a strictly positive
length, in coalescent units, on the edge above each cluster other than the root `univ`. The
lengths of pendant edges (above singletons) matter only when several lineages are sampled from a
taxon. -/
structure SpeciesTree (X : Type*) [Fintype X] [DecidableEq X] where
  /-- The clusters: the sets of taxa below the nodes of the tree. -/
  clusters : Finset (Finset X)
  univ_mem : (univ : Finset X) ∈ clusters
  singleton_mem : ∀ x : X, {x} ∈ clusters
  nonempty_of_mem : ∀ A ∈ clusters, A.Nonempty
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B
  /-- The length of the edge above each cluster (its value at `univ` and at non-clusters is
  irrelevant). -/
  length : Finset X → ℝ
  length_pos : ∀ A ∈ clusters, A ≠ univ → 0 < length A

/-- The unrooted tree of a rooted tree (or of a rooted forest) `G`: the sides of the splits
induced by its non-root clusters. -/
def unroot (G : Finset (Finset L)) : Finset (Finset L) :=
  G.erase univ ∪ (G.erase univ).image compl

/-- An unrooted tree on `X`, given by the sides of its splits (pendant edges included): the unrooted
tree of a hierarchy. -/
def IsUnrootedTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T

/-- A binary unrooted tree: it has a binary rooting, in which every cluster with at least two taxa
has exactly two children. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

namespace SpeciesTree

/-- A species tree is binary if every cluster with at least two taxa is the union of two disjoint
clusters (equivalently, every internal node has exactly two children). -/
def IsBinary (σ : SpeciesTree X) : Prop :=
  ∀ A ∈ σ.clusters, 2 ≤ #A → ∃ B ∈ σ.clusters, ∃ C ∈ σ.clusters, Disjoint B C ∧ B ∪ C = A

/-- The distribution of rooted gene trees (topologies, given by their clusters) under the
multispecies coalescent on `σ`, with lineages sampled according to `s : L → X`. -/
noncomputable def rootedDist (σ : SpeciesTree X) (s : L → X) (G : Finset (Finset L)) : ℝ :=
  forestDist σ.clusters σ.length s univ G

end SpeciesTree

/-- A sequence of independent rooted gene trees, each with the law of the multispecies coalescent on
the species tree `σ`, with one lineage per species. -/
structure IsMSCSample (σ : SpeciesTree X) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℕ → Ω → Finset (Finset X)) : Prop where
  /-- The gene trees are random variables. -/
  measurable : ∀ i g, MeasurableSet (G i ⁻¹' {g})
  /-- The gene trees are independent. -/
  indep : ∀ (s : Finset ℕ) (g : ℕ → Finset (Finset X)),
    P (⋂ i ∈ s, G i ⁻¹' {g i}) = ∏ i ∈ s, P (G i ⁻¹' {g i})
  /-- Each gene tree has the law of the multispecies coalescent on `σ`. -/
  law : ∀ i g, P.real (G i ⁻¹' {g}) = σ.rootedDist id g

/-- ASTRAL's input after `k` genes: the unrooted topologies of the first `k` gene trees. -/
def geneTrees {Ω : Type*} (G : ℕ → Ω → Finset (Finset X)) (k : ℕ) (ω : Ω) :
    Fin k → Finset (Finset X) :=
  fun i => unroot (G i ω)

end MultispeciesCoalescent

section Trees

open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A resolved quartet tree `ab|cd`: the unordered pair of its cherries `{a,b}`, `{c,d}`. -/
def IsQuartetTree (s : Finset (Finset X)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

/-- The resolved quartet trees on `X`. -/
abbrev QuartetTree (X : Type*) [DecidableEq X] := {s : Finset (Finset X) // IsQuartetTree s}

instance : Fintype (QuartetTree X) := Fintype.ofFinite _

omit [Fintype X] in
/-- The four taxa of a quartet tree. -/
def QuartetTree.taxa (s : QuartetTree X) : Finset X := s.val.sup id

/-- The tree (given by the sides of its splits) displays the quartet tree `ab|cd`: some split
restricts to `ab|cd`. -/
def Displays (T : Finset (Finset X)) (s : QuartetTree X) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val

/-- The Maximum Quartet Support objective, or weighted quartet score of `T`: the sum, over the quartet
trees that `T` displays, of the weight `w`. -/
def quartetSupport (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : ℝ :=
  ∑ s, if Displays T s then w s else 0

/-- The bipartition `(A | S - A)` with side `A`: the unordered pair of its two sides. -/
def bipartition (A : Finset X) : Finset (Finset X) := {A, Aᶜ}

/-- A bipartition of the species: the pair of the two sides of a split, both nonempty. -/
def IsBipartition (b : Finset (Finset X)) : Prop :=
  ∃ A : Finset X, A.Nonempty ∧ Aᶜ.Nonempty ∧ b = bipartition A

/-- `X*`, the sets that are a side of a bipartition of `𝒳`. -/
def sides (𝒳 : Finset (Finset (Finset X))) : Finset (Finset X) := 𝒳.biUnion id

/-- `w(q, 𝒯)`: the number of trees of the list `𝒯` that display the quartet tree `q`. -/
def geneWeight {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (q : QuartetTree X) : ℝ :=
  ((univ.filter fun i => Displays (𝒯 i) q).card : ℝ)

/-- The default mode: all the bipartitions of the input gene trees. -/
def defaultBipartitions {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) : Finset (Finset (Finset X)) :=
  (univ.biUnion 𝒯).image bipartition

/-- `s` is the quartet tree `ab|cd` with `a ∈ A`, `b ∈ B` and `c, d ∈ C`. -/
def IsSplitBy (A B C : Finset X) (s : QuartetTree X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ({a, b} : Finset X) ∈ s.val ∧ s.taxa \ {a, b} ⊆ C

/-- The quartet tree `s` is associated to the tripartition `(A|B|C)`: one cherry has its taxa in two
of the parts, and the other cherry lies in the third part. -/
def IsAnchoredAt (A B C : Finset X) (s : QuartetTree X) : Prop :=
  IsSplitBy A B C s ∨ IsSplitBy B C A s ∨ IsSplitBy C A B s

/-- The weight `W(A|B|C)` of a tripartition: the total weight of the quartet trees associated to
it. -/
def tripartitionWeight (w : QuartetTree X → ℝ) (A B C : Finset X) : ℝ :=
  ∑ s, if IsAnchoredAt A B C s then w s else 0

/-- The allowed splits of `C`: the nonempty `A' ⊂ C` with `A' ∈ X*` and `C - A' ∈ X*`. -/
def astralSplits (𝒞 : Finset (Finset X)) (C : Finset X) : Finset (Finset X) :=
  𝒞.filter fun A => A.Nonempty ∧ A ⊂ C ∧ C \ A ∈ 𝒞

/-- The recursion of ASTRAL: `C(A) = max {C(A') + C(A - A') + W(A'|A - A'|S - A)}`, over the allowed
splits of `A`, with the boundary condition `C({x}) = 0`. The value `⊥` means that `A` has no binary
tree with clusters in `𝒞`. -/
def astralValue (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) : WithBot ℝ :=
  if C.card = 1 then 0 else
    (astralSplits 𝒞 C).attach.sup fun A =>
      astralValue w 𝒞 A.1 + astralValue w 𝒞 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by C.card
decreasing_by
  · exact card_lt_card (mem_filter.1 A.2).2.2.1
  · obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 A.2
    exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- The allowed splits of `C` attaining the maximum in the recursion, among which backtracking
chooses. -/
def optimalSplits (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    Finset (Finset X) :=
  (astralSplits 𝒞 C).filter fun A =>
    astralValue w 𝒞 C = astralValue w 𝒞 A + astralValue w 𝒞 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties: `R` is a tree that backtracking can produce
from `C`. -/
inductive IsTraceback (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) :
    Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsTraceback w 𝒞 {x} {{x}}
  | node {C A : Finset X} {R₁ R₂ : Finset (Finset X)} (hA : A ∈ optimalSplits w 𝒞 C)
      (h₁ : IsTraceback w 𝒞 A R₁) (h₂ : IsTraceback w 𝒞 (C \ A) R₂) :
      IsTraceback w 𝒞 C (insert C (R₁ ∪ R₂))

/-- An output of ASTRAL on the gene trees `𝒯` with the bipartitions `𝒳`: the unrooted tree of a
tree that backtracking produces from the recursion over the allowed clusters `X*`. -/
def IsAstralOutput {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  ∃ R, IsTraceback (geneWeight 𝒯) (sides 𝒳) univ R ∧ T = unroot R

/-- ASTRAL returns `T`: it returns a tree, and every tree it can return is `T`, whatever the rule
for breaking ties. -/
def Returns {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  (∃ T', IsAstralOutput 𝒯 𝒳 T') ∧ ∀ T', IsAstralOutput 𝒯 𝒳 T' → T' = T

/-- A vertex of degree at least three of the tree `T`: the partition of the taxa according to the
components of the tree with the vertex deleted. -/
structure IsVertexPartition (T P : Finset (Finset X)) : Prop where
  mem : ∀ B ∈ P, B ∈ T
  pairwiseDisjoint : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
  cover : P.sup id = univ
  three_le : 3 ≤ P.card
  edge_in_block : ∀ C ∈ T, (∃ B ∈ P, C ⊆ B) ∨ ∃ B ∈ P, Cᶜ ⊆ B

/-- The nodes of degree at least three of the tree `T`, as the partitions of the species that they
induce. -/
def vertices (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  univ.filter fun P => IsVertexPartition T P

/-- The allowed tripartitions, as the pairs `(A, A')` with `A ∈ X*` or `A = S`, `A' ∈ X*`, `A' ⊂ A`
and `A - A' ∈ X*`: the tripartition is `(A'|A - A'|S - A)`. -/
def allowedTripartitions (𝒞 : Finset (Finset X)) : Finset (Finset X × Finset X) :=
  ((insert univ 𝒞) ×ˢ 𝒞).filter fun p => p.2 ⊂ p.1 ∧ p.1 \ p.2 ∈ 𝒞

/-- Step 1: `n` operations for each pair of a cluster of `X* ∪ {S}` and a cluster of `X*`. -/
def tripartitionOperations (𝒞 : Finset (Finset X)) : ℕ :=
  Fintype.card X * #((insert univ 𝒞) ×ˢ 𝒞)

/-- Step 3: one operation for each `A'` of `X*` strictly inside a cluster `A` of `X* ∪ {S}`. -/
def recursionOperations (𝒞 : Finset (Finset X)) : ℕ :=
  ∑ A ∈ insert univ 𝒞, #(𝒞.filter fun A' => A' ⊂ A)

end Trees

section AstralII

open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! #### Equations (1) and (3) -/

/-- `F(a, b, c) = C(a,2) b c + a C(b,2) c + a b C(c,2)`: the number of quartet trees of a node whose
parts have `a`, `b`, `c` taxa. -/
def F (a b c : ℕ) : ℕ := a.choose 2 * b * c + a * b.choose 2 * c + a * b * c.choose 2

/-- `QI(C)` of Eq. (1): `∑_{(a,b,c) ∈ G₃} F(C_{1a}, C_{2b}, C_{3c})` over the permutations of
`{1, 2, 3}`, for a `3 × 3` matrix `C`. -/
def QI1 (C : Fin 3 → Fin 3 → ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin 3), F (C 0 (σ 0)) (C 1 (σ 1)) (C 2 (σ 2))

/-- The ordered triples of distinct parts of a node `P`. -/
def orderings (P : Finset (Finset X)) : Finset (Finset X × Finset X × Finset X) :=
  (P ×ˢ P ×ˢ P).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- `QI(T, M)` of Eq. (3) for `T = (A₁|A₂|A₃)` and a node of a gene tree with the set of parts `P`:
the sum of `F(|A₁ ∩ M_a|, |A₂ ∩ M_b|, |A₃ ∩ M_c|)` over the ordered triples of distinct parts. -/
def qiNode (A₁ A₂ A₃ : Finset X) (P : Finset (Finset X)) : ℕ :=
  ∑ t ∈ orderings P, F #(A₁ ∩ t.1) #(A₂ ∩ t.2.1) #(A₃ ∩ t.2.2)

/-! #### Algorithm 1 and the running time -/

/-- A rooted binary gene tree whose leaves are labelled by taxa. -/
inductive GeneTree (X : Type*) where
  | leaf (x : X)
  | node (l r : GeneTree X)

/-- The labels of the leaves of a gene tree, from left to right. -/
def GeneTree.leaves {Y : Type*} : GeneTree Y → List Y
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

/-- The set of the taxa at the leaves of a gene tree. -/
def GeneTree.leafSet (t : GeneTree X) : Finset X := t.leaves.toFinset

/-- The clusters of a gene tree: for each node, the set of the taxa at the leaves below it. -/
def GeneTree.clusters : GeneTree X → Finset (Finset X)
  | .leaf x => {{x}}
  | .node l r => insert (l.leafSet ∪ r.leafSet) (l.clusters ∪ r.clusters)

/-- The nodes of a gene tree in post-order, each given by its subtree, the root last. -/
def postOrder {Y : Type*} : GeneTree Y → List (GeneTree Y)
  | .leaf x => [.leaf x]
  | .node l r => postOrder l ++ postOrder r ++ [.node l r]

/-- `(X[u], Y[u], Z[u])` at a leaf with taxon `x`. -/
def leafCounts (A₁ A₂ A₃ : Finset X) (x : X) : ℕ × ℕ × ℕ :=
  (if x ∈ A₁ then 1 else 0, if x ∈ A₂ then 1 else 0, if x ∈ A₃ then 1 else 0)

/-- The sum of two counts. -/
def addCounts (c₁ c₂ : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (c₁.1 + c₂.1, c₁.2.1 + c₂.2.1, c₁.2.2 + c₂.2.2)

/-- The matrix `C` of Algorithm 1 at an internal node, from the counts `c₁`, `c₂` pulled from the
stack: the rows `c₁`, `c₂` and `(|X| - x, |Y| - y, |Z| - z)` with `(x, y, z) = c₁ + c₂`. -/
def alg1Matrix (A₁ A₂ A₃ : Finset X) (c₁ c₂ : ℕ × ℕ × ℕ) : Fin 3 → Fin 3 → ℕ :=
  ![![c₁.1, c₁.2.1, c₁.2.2], ![c₂.1, c₂.2.1, c₂.2.2],
    ![#A₁ - (addCounts c₁ c₂).1, #A₂ - (addCounts c₁ c₂).2.1, #A₃ - (addCounts c₁ c₂).2.2]]

/-- One iteration of the loop of WEIGHT (Algorithm 1) at the node `u`, on the running sum and the
stack: at a leaf, push its counts; at an internal node, pull two counts, push their sum and add
`QI(C)`. -/
def weightStep (A₁ A₂ A₃ : Finset X) (st : ℕ × List (ℕ × ℕ × ℕ)) :
    GeneTree X → ℕ × List (ℕ × ℕ × ℕ)
  | .leaf x => (st.1, leafCounts A₁ A₂ A₃ x :: st.2)
  | .node _ _ =>
    match st.2 with
    | c₁ :: c₂ :: S => (st.1 + QI1 (alg1Matrix A₁ A₂ A₃ c₁ c₂), addCounts c₁ c₂ :: S)
    | S => (st.1, S)

/-- `WEIGHT(g, X|Y|Z)` (Algorithm 1): the sum after the loop over the post-order traversal of `g`,
from `0` and an empty stack. -/
def weight (g : GeneTree X) (A₁ A₂ A₃ : Finset X) : ℕ :=
  ((postOrder g).foldl (weightStep A₁ A₂ A₃) (0, [])).1

/-- The operations of ASTRAL-II on the rooted gene trees `G` with the allowed clusters `𝒞`: steps 1
and 3 of ASTRAL-I, and one operation for each allowed tripartition and each step of the traversal of
each gene tree in Algorithm 1. The search over a given set `X` is counted; building `X` is not. -/
def astralIIOperations {k : ℕ} (G : Fin k → GeneTree X) (𝒞 : Finset (Finset X)) : ℕ :=
  tripartitionOperations 𝒞 + #(allowedTripartitions 𝒞) * ∑ i, (postOrder (G i)).length +
    recursionOperations 𝒞

/-! #### The heuristics that add bipartitions to `X` -/

/-- The nodes of degree at least four of the tree `T`. -/
def multifurcations (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  univ.filter fun P => IsVertexPartition T P ∧ 4 ≤ P.card

/-- The tree `T` restricted to the taxa `S`: the splits with both sides meeting `S`, restricted to
`S`, as a tree on the subtype `S`. -/
def restrictSplits (S : Finset X) (T : Finset (Finset X)) : Finset (Finset S) :=
  (T.filter fun A => (A ∩ S).Nonempty ∧ (Aᶜ ∩ S).Nonempty).image fun A => A.subtype (· ∈ S)

/-- The star tree: the pendant edges only. -/
def starTree : Finset (Finset X) :=
  univ.image (fun x => ({x} : Finset X)) ∪ univ.image (fun x => ({x} : Finset X)ᶜ)

/-- The frequency of the bipartition with side `A`: the number of gene trees that have it. -/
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

/-- The tree built from the star tree by adding the bipartitions of the list in order, each unless
it conflicts with the tree so far. -/
def greedyFold (L : List (Finset X)) : Finset (Finset X) :=
  L.foldl addIfCompatible starTree

/-- `greedy(G, t, b)`: a greedy consensus of the gene trees with threshold `t`; if `b` is true, any
binary tree that contains it. -/
def IsGreedyConsensus {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (t : ℝ) (b : Bool)
    (gc : Finset (Finset X)) : Prop :=
  ∃ L, IsGreedyOrder 𝒯 t L ∧ if b then IsBinaryTree gc ∧ greedyFold L ⊆ gc else gc = greedyFold L

/-- The similarity of two clusters: the average similarity of the pairs of taxa, one from each. -/
def avgSimilarity (S : X → X → ℝ) (A B : Finset X) : ℝ :=
  (∑ a ∈ A, ∑ b ∈ B, S a b) / (#A * #B)

/-- A run of UPGMA from the clusters `C`, ending with the clusters `H` (those it builds and those of
`C`): while two clusters remain, combine two of highest similarity. -/
inductive UpgmaRun (S : X → X → ℝ) : Finset (Finset X) → Finset (Finset X) → Prop
  | done {C : Finset (Finset X)} (hC : #C ≤ 1) : UpgmaRun S C C
  | merge {C H : Finset (Finset X)} {A B : Finset X} (hA : A ∈ C) (hB : B ∈ C) (hAB : A ≠ B)
      (hmax : ∀ A' ∈ C, ∀ B' ∈ C, A' ≠ B' → avgSimilarity S A' B' ≤ avgSimilarity S A B)
      (h : UpgmaRun S (insert (A ∪ B) ((C.erase A).erase B)) H) :
      UpgmaRun S C (insert A (insert B H))

/-- `upgma(S, C)`: a tree that UPGMA builds from the groups `C`: the clusters of a run, with the
singletons. -/
def IsUpgmaTree (S : X → X → ℝ) (C : Finset (Finset X)) (H : Finset (Finset X)) : Prop :=
  ∃ H₀, UpgmaRun S C H₀ ∧ H = H₀ ∪ univ.image fun x => ({x} : Finset X)

/-- `randSample(p)`: the set `L₀` meets each part of the node `P` in exactly one taxon. -/
def IsSample (P : Finset (Finset X)) (L₀ : Finset X) : Prop :=
  ∀ B ∈ P, #(B ∩ L₀) = 1

/-- The side of `resolve(p, r)` for a side `S` of `r`: the union of the parts of `P` whose sampled
taxon is in `S`. -/
def liftSide (P : Finset (Finset X)) {L₀ : Finset X} (S : Finset L₀) : Finset X :=
  (P.filter fun B => ∃ x ∈ S, (x : X) ∈ B).sup id

/-- `resolve(p, r)`: the tree `T` with its node `P` resolved according to the tree `r` on a
sample. -/
def resolveNode (T P : Finset (Finset X)) {L₀ : Finset X} (r : Finset (Finset L₀)) :
    Finset (Finset X) :=
  T ∪ r.image (liftSide P)

/-- `pectinate(O)` for the list `O = x :: xs`: the rooted tree `(x, (x₁, (x₂, …)))`. -/
def pectinate {Y : Type*} (x : Y) : List Y → GeneTree Y
  | [] => .leaf x
  | y :: ys => .node (.leaf x) (pectinate y ys)

/-- `sortBy(S, x, sample)`: the list `O` lists the taxa of the sample, each once, the taxa other
than `x` by decreasing similarity to `x`; `x` itself may stand anywhere. -/
def IsSortedBy {Y : Type*} [DecidableEq Y] (S : Y → Y → ℝ) (x : Y) (O : List Y) (sample : Finset Y) :
    Prop :=
  O.Nodup ∧ O.toFinset = sample ∧ (O.filter (· ≠ x)).Pairwise fun a b => S x b ≤ S x a

/-- The thresholds `THS` of Algorithm 3. -/
def THS : Finset ℝ := {0, 1 / 100, 1 / 50, 1 / 20, 1 / 10, 1 / 4, 1 / 3}

/-- The largest threshold `LTH` for the pectinate trees of Algorithm 3. -/
def LTH : ℝ := 1 / 100

/-- The trees whose bipartitions `ADDBYGREEDY(G, S)` (Algorithm 3) adds to `X`. -/
inductive Alg3Tree {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (S : X → X → ℝ) :
    Finset (Finset X) → Prop
  | upgma {t : ℝ} {gc P H : Finset (Finset X)} (ht : t ∈ THS) (hgc : IsGreedyConsensus 𝒯 t false gc)
      (hP : P ∈ multifurcations gc) (hH : IsUpgmaTree S P H) : Alg3Tree 𝒯 S (unroot H)
  | greedySample {t : ℝ} {gc P : Finset (Finset X)} {L₀ : Finset X} {r : Finset (Finset L₀)}
      (ht : t ∈ THS) (hgc : IsGreedyConsensus 𝒯 t false gc) (hP : P ∈ multifurcations gc)
      (hL₀ : IsSample P L₀) (hr : IsGreedyConsensus (fun i => restrictSplits L₀ (𝒯 i)) 0 true r) :
      Alg3Tree 𝒯 S (resolveNode gc P r)
  | upgmaSample {t : ℝ} {gc P : Finset (Finset X)} {L₀ : Finset X} {H : Finset (Finset L₀)}
      (ht : t ∈ THS) (hgc : IsGreedyConsensus 𝒯 t false gc) (hP : P ∈ multifurcations gc)
      (hL₀ : IsSample P L₀) (hH : IsUpgmaTree (fun a b : L₀ => S a b) (univ.image fun x => {x}) H) :
      Alg3Tree 𝒯 S (resolveNode gc P (unroot H))
  | pectinate {t : ℝ} {gc P : Finset (Finset X)} {L₀ : Finset X} {x y : L₀} {ys : List L₀}
      (ht : t ∈ THS) (hgc : IsGreedyConsensus 𝒯 t false gc) (hP : P ∈ multifurcations gc)
      (hL₀ : IsSample P L₀) (hlt : t ≤ LTH)
      (hO : IsSortedBy (fun a b : L₀ => S a b) x (y :: ys) univ) :
      Alg3Tree 𝒯 S (resolveNode gc P (unroot (pectinate y ys).clusters))

/-- The trees whose bipartitions ASTRAL-II adds to `X`: the UPGMA tree of the similarity matrix
(Section 3.2.1), the trees of Algorithm 3 (Section 3.2.2), and the polytomies of the gene trees
resolved by the resolved greedy consensus (Section 3.2.3). -/
inductive AddedTree {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (S : X → X → ℝ) :
    Finset (Finset X) → Prop
  | similarity {H : Finset (Finset X)} (hH : IsUpgmaTree S (univ.image fun x => {x}) H) :
      AddedTree 𝒯 S (unroot H)
  | greedy {T : Finset (Finset X)} (h : Alg3Tree 𝒯 S T) : AddedTree 𝒯 S T
  | genePolytomy {i : Fin k} {rgc P : Finset (Finset X)} {L₀ : Finset X}
      (hrgc : IsGreedyConsensus 𝒯 0 true rgc) (hP : P ∈ multifurcations (𝒯 i))
      (hL₀ : IsSample P L₀) : AddedTree 𝒯 S (resolveNode (𝒯 i) P (restrictSplits L₀ rgc))

/-- A set `X` of bipartitions that ASTRAL-II can search: it contains the bipartitions of the gene
trees, and its other bipartitions are bipartitions of trees that its heuristics add. -/
def IsSearchSpace {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (S : X → X → ℝ)
    (𝒳 : Finset (Finset (Finset X))) : Prop :=
  defaultBipartitions 𝒯 ⊆ 𝒳 ∧
    ∀ b ∈ 𝒳, b ∉ defaultBipartitions 𝒯 → ∃ T, AddedTree 𝒯 S T ∧ ∃ A ∈ T, b = bipartition A

end AstralII

end AstralIIChallenge
-- END SHARED DEFINITIONS
