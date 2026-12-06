module

public import AstralII.Background.Tripartitions
public import AstralII.Trees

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
* `alg1_sum`: summed over binary gene trees, WEIGHT gives the weight `w` of Eq. (2) (`alg1:w`).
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
  sorry

/-- **Algorithm 1 computes the gene tree's term of Eq. (2)** (`alg1`, Section 3.1). For a rooted
gene tree `g` whose leaves are the taxa, each once, WEIGHT(g, X|Y|Z) is
`∑_{T' ∈ N(g)} QI(X|Y|Z, T')` over the nodes of the unrooted gene tree, however it is rooted. -/
theorem alg1 {g : GeneTree X} (hnd : g.leaves.Nodup) (hcov : g.leafSet = univ)
    (A₁ A₂ A₃ : Finset X) :
    weight g A₁ A₂ A₃ = ∑ P ∈ vertices (unroot g.clusters), qiNode A₁ A₂ A₃ P := by
  sorry

/-- **WEIGHT summed over the gene trees is `w`** (`alg1:w`, Algorithm 1: "Function WEIGHT is called
for all `g ∈ G` and results are summed to compute `w` defined in Eq. (2)"). For rooted gene trees
whose leaves are the taxa, each once, and pairwise disjoint parts, the sum of WEIGHT is the weight of
the tripartition: the total weight of the quartet trees associated with it, each counted as many
times as the gene trees induce it. -/
theorem alg1_sum {k : ℕ} (G : Fin k → GeneTree X) (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ)
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    (∑ i, weight (G i) A₁ A₂ A₃ : ℝ) =
      tripartitionWeight (geneWeight fun i => unroot (G i).clusters) A₁ A₂ A₃ := by
  sorry

/-- **The traversal has `2n - 1` steps** (`alg1:time`, Section 3.1: "calculating `w` for each
tripartition requires `O(nk)` running time"). A rooted binary gene tree with `n` leaves has `2n - 1`
nodes, and the loop of Algorithm 1 does `O(1)` work at each. -/
theorem length_postOrder (g : GeneTree X) : (postOrder g).length = 2 * g.leaves.length - 1 := by
  sorry

end AstralII
