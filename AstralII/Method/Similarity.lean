module

public import AstralII.Method.Weight

/-!
# Section 3.2.1: the similarity matrix, Algorithm 2

Mirarab, Warnow 2015, Section 3.2.1 and Algorithm 2. "We define the similarity between a pair of
taxa as the number of quartet trees induced by gene trees where the pair appear on the same side of
the quartet. We compute a similarity matrix by traversing all nodes of input gene trees, rooted
arbitrarily (Algorithm 2). For each node `u`, we look at all pairs of leaves chosen each from one of
the children of `u`. For each such pair, we add `C(y, 2)` to their similarity score, where `y` is
the number of leaves outside the subtree below `u`. This will process each pair of nodes in each of
the input `k` genes exactly once and would therefore require `O(n²k)` computations."

## Main results

* `alg2_once`: each pair of distinct leaves is processed at exactly one node, its least common
  ancestor (`alg2:once`).
* `alg2_time`: one gene tree on `m` leaves makes `C(m, 2)` updates (`alg2:time`).
* `alg2`: what Algorithm 2 computes: the quartet trees `lr|xy` induced by a gene tree with `x` and
  `y` outside the smallest cluster of the rooted gene tree that holds `l` and `r` (`alg2`).
* `alg2_le`, `alg2_counterexample`: this is at most the similarity, and can be smaller, and depends on
  the rooting: on the caterpillar `((a,b),c,(d,e))` rooted on the edge of `a`, Algorithm 2 gives
  `S[a, c] = 0`, while the similarity of `a` and `c` is `1`, which the rooting on the edge between
  `c` and `(d, e)` gives (`alg2:counterexample`).

## Conventions

* `similarity 𝒯 l r` is the paper's similarity, before the normalization it mentions ("not shown").
* GETSIMILARITY loops over the gene trees and the nodes `u` of each in post-order, and for
  `l ∈ Left(u)` and `r ∈ Right(u)` sets `S[l, r] = S[r, l] = S[r, l] + C(n - leafCount(u), 2)`: the
  update `simUpdate` adds this to both entries of each pair split by the children of `u`.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The similarity** (`sim`, Section 3.2.1) of the taxa `l` and `r`: the number of quartet trees
induced by the gene trees in which `l` and `r` form a cherry, counted with multiplicity. -/
def similarity {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (l r : X) : ℕ :=
  ∑ i, #(univ.filter fun s : QuartetTree X => Displays (𝒯 i) s ∧ ({l, r} : Finset X) ∈ s.val)

/-- The pair `l, r` is split by the children of an internal node with subtrees `a` and `b`. -/
def SplitAt (a b : GeneTree X) (l r : X) : Prop :=
  (l ∈ a.leaves ∧ r ∈ b.leaves) ∨ (r ∈ a.leaves ∧ l ∈ b.leaves)

/-- The update of Algorithm 2 at the node `u`: at an internal node with subtrees `a` and `b`, add
`C(n - leafCount(u), 2)` to `S[l, r]` and `S[r, l]` for each pair split by its children. -/
def simUpdate (S : X → X → ℕ) : GeneTree X → X → X → ℕ
  | .leaf _ => S
  | .node a b => fun l r =>
      if SplitAt a b l r then S l r + (Fintype.card X - (a.leaves.length + b.leaves.length)).choose 2
      else S l r

/-- **GETSIMILARITY(G)** (Algorithm 2): from the zero matrix, the updates at every node of every
rooted gene tree, in post-order. -/
def getSimilarity {k : ℕ} (G : Fin k → GeneTree X) : X → X → ℕ :=
  (List.finRange k).foldl (fun S i => (postOrder (G i)).foldl simUpdate S) fun _ _ => 0

/-- **Each pair once** (`alg2:once`, Section 3.2.1: "This will process each pair of nodes in each of
the input `k` genes exactly once"). In a rooted gene tree with distinct leaf labels, two distinct
leaves are split by the children of exactly one internal node. -/
theorem alg2_once {g : GeneTree X} (hnd : g.leaves.Nodup) {l r : X} (hl : l ∈ g.leaves)
    (hr : r ∈ g.leaves) (hlr : l ≠ r) :
    (g.internalNodes.filter fun v => decide (SplitAt v.1 v.2 l r)).length = 1 := by
  sorry

/-- **The number of updates** (`alg2:time`, Section 3.2.1: "would therefore require `O(n²k)`
computations"). A rooted gene tree on `m` distinct leaves makes `C(m, 2)` updates, one for each pair
of leaves. -/
theorem alg2_time {g : GeneTree X} (hnd : g.leaves.Nodup) :
    (g.internalNodes.map fun v => v.1.leaves.length * v.2.leaves.length).sum =
      g.leaves.length.choose 2 := by
  sorry

/-- **What Algorithm 2 computes** (`alg2`, Section 3.2.1, Algorithm 2). For rooted gene trees whose
leaves are the taxa, each once, and distinct taxa `l` and `r`, `S[l, r]` counts, over the gene
trees, the quartet trees `lr|xy` whose taxa `x`, `y` lie outside some cluster of the rooted gene tree
that holds `l` and `r`. -/
theorem alg2 {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) {l r : X} (hlr : l ≠ r) :
    getSimilarity G l r =
      ∑ i, #(univ.filter fun s : QuartetTree X => ({l, r} : Finset X) ∈ s.val ∧
        ∃ K ∈ (G i).clusters, l ∈ K ∧ r ∈ K ∧ Disjoint K (s.taxa \ {l, r})) := by
  sorry

/-- Algorithm 2 gives at most the similarity: every quartet tree that it counts is induced by the
gene tree, with `l` and `r` on the same side. -/
theorem alg2_le {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) {l r : X} (hlr : l ≠ r) :
    getSimilarity G l r ≤ similarity (fun i => unroot (G i).clusters) l r := by
  sorry

/-- The caterpillar `((a,b),c,(d,e))` on `a, b, c, d, e = 0, …, 4` rooted on the pendant edge of `a`:
`(a,(b,(c,(d,e))))`. -/
def caterpillarAtA : GeneTree (Fin 5) :=
  .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4))))

/-- The same unrooted tree rooted on the edge between `c` and `(d, e)`: `(((a,b),c),(d,e))`. -/
def caterpillarAtDE : GeneTree (Fin 5) :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.node (.leaf 3) (.leaf 4))

/-- **Algorithm 2 depends on the rooting** (`alg2:counterexample`; Section 3.2.1 computes the
similarity matrix from the gene trees "rooted arbitrarily"). The two rootings have the same unrooted
tree, the caterpillar `ab|cde, abc|de`; in it the similarity of `a` and `c` is `1` (the quartet tree
`ac|de`), but Algorithm 2 gives `S[a, c] = 0` on the first rooting and `1` on the second. -/
theorem alg2_counterexample :
    unroot caterpillarAtA.clusters = unroot caterpillarAtDE.clusters ∧
      similarity (fun _ : Fin 1 => unroot caterpillarAtA.clusters) 0 2 = 1 ∧
      getSimilarity (fun _ : Fin 1 => caterpillarAtA) 0 2 = 0 ∧
      getSimilarity (fun _ : Fin 1 => caterpillarAtDE) 0 2 = 1 := by
  sorry

end AstralII
