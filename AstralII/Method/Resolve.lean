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
* "`sortBy(S, s, sample)`": the taxa of the sample sorted by decreasing similarity to `s` (Section
  3.2.2: "for each subsampled taxon `x`, we resolve the polytomy as a pectinate tree by sorting the
  remaining taxa according to their similarity with `x` (in decreasing order)").

## Main results

* `resolve_compatible`: the tree `T` restricted to a sample of its node `P` has only trivial splits,
  so every tree on the sample is compatible with it (`resolve:compatible`).
* `resolveNode_isResolutionOf`: resolving `P` according to a tree on the sample gives an unrooted tree that contains
  `T` (`resolve`).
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
  sorry

/-- **Resolving a polytomy** (`resolve`, Table S3: "Every bipartition in `r` defines a further
resolution of `p`. This function resolves `p` according to `r`"). For a node `P` of an unrooted tree
`T`, a sample `L₀` of `P` and an unrooted tree `r` on the sample, `resolve(p, r)` is an unrooted tree
that contains `T`: a resolution of `T`. -/
theorem resolveNode_isResolutionOf {T P : Finset (Finset X)} (hT : IsUnrootedTree T) (hP : P ∈ vertices T)
    {L₀ : Finset X} (hL₀ : IsSample P L₀) {r : Finset (Finset L₀)} (hr : IsUnrootedTree r) :
    IsResolutionOf (resolveNode T P r) T := by
  sorry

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

/-- The pectinate tree of a list of all the taxa, each once, is a binary unrooted tree. -/
theorem pectinate_isBinaryTree {x : X} {xs : List X} (hnd : (x :: xs).Nodup)
    (hcov : ∀ y, y ∈ x :: xs) : IsBinaryTree (unroot (pectinate x xs).clusters) := by
  sorry

/-- `sortBy(S, x, sample)`: the list `O` starts with `x` and lists the other taxa of the sample, each
once, by decreasing similarity to `x`. -/
def IsSortedBy {Y : Type*} [DecidableEq Y] (S : Y → Y → ℝ) (x : Y) (O : List Y) (sample : Finset Y) :
    Prop :=
  O.Nodup ∧ O.toFinset = sample ∧ O.head? = some x ∧ O.tail.Pairwise fun a b => S x b ≤ S x a

end AstralII
