module

public import AstralII.Background.Tripartitions
public import AstralII.External.Mirarab2014.Theorems

/-!
# Section 2: the score from the nodes, and the dynamic program

Mirarab, Warnow 2015, Section 2. ASTRAL-I computes the WQ score of a species tree from its nodes:
"summing `w(T)` for all nodes in the tree and then dividing this sum by 2 (every gene tree quartet
will be counted twice)". Its dynamic program over the allowed clusters
`X' = {A : A|L - A ∈ X}` computes `V(A)`, "the score for an optimal subtree on `A`", and the tree it
builds draws its bipartitions from `X`.

## Main results

* `wq_half`, `wq_half_score`: the score is half the sum of the weights of the nodes (`wq-half`).
* `dp_recursion`, `dp`: the recursion for `V(A)` and what it computes (`dp:recursion`, `dp`).
* `dp_restricted`: the bipartitions of the tree constructed are in `X` (`dp:restricted`).

## Conventions

* The weight of a node `P` of a tree (`vertexWeight w P`) is the total weight of the quartet trees
  associated with it; at a node with three parts it is the weight of the tripartition in any order
  (`vertexWeight_eq_tripartitionWeight`), which Eq. (2) computes (`AstralII.eq2`).
* `V(A)` is `Phylogenetics.astralValue` with the allowed clusters `X' = Astral.sides X`.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The score from the nodes -/

/-- The weight `w` of a node `P` of a tree: the total weight of the quartet trees associated with
it. -/
def vertexWeight (w : QuartetTree X → ℝ) (P : Finset (Finset X)) : ℝ :=
  ∑ s, if IsAnchoredAtVertex P s then w s else 0

/-- At a node with three parts, the weight of the node is that of the tripartition, in any order. -/
theorem vertexWeight_eq_tripartitionWeight (w : QuartetTree X → ℝ) {A B C : Finset X}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    vertexWeight w {A, B, C} = tripartitionWeight w A B C := by
  sorry

/-- **The score from the nodes** (`wq-half`, Section 2: "the WQ score of the species tree can be
computed by summing `w(T)` for all nodes in the tree and then dividing this sum by 2 (every gene tree
quartet will be counted twice)"). For every unrooted tree `T` and weights `w`, the weights of the
nodes of `T` sum to twice the weighted quartet score of `T`: each quartet tree that `T` induces is
associated with exactly two of its nodes (Lemma 1 of ASTRAL-I), and the others with none. -/
theorem wq_half {T : Finset (Finset X)} (hT : IsUnrootedTree T) (w : QuartetTree X → ℝ) :
    ∑ P ∈ vertices T, vertexWeight w P = 2 * quartetSupport w T := by
  sorry

/-- The WQ score of a binary species tree is half the sum, over its nodes `(A|B|C)`, of the weights
`w(A|B|C)` that Eq. (2) computes from binary gene trees. -/
theorem wq_half_score {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    score 𝒯 T = (∑ P ∈ vertices T, vertexWeight (geneWeight 𝒯) P) / 2 ∧
      ∀ P ∈ vertices T, ∀ A B C, P = {A, B, C} → A ≠ B → A ≠ C → B ≠ C →
        vertexWeight (geneWeight 𝒯) P = w2 𝒯 A B C := by
  sorry

/-! ### The dynamic program -/

/-- **The recursion** (`dp:recursion`, Section 2:
`V(A) = max_{A', A - A' ∈ X'} {V(A') + V(A - A') + w(A'|A - A'|L - A)}`). For `|A| ≠ 1`, `V(A)` is
the largest, over the allowed splits `A'` of `A` with `A'` and `A - A'` in `X'`, of
`V(A') + V(A - A') + w(A'|A - A'|L - A)`. -/
theorem dp_recursion (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) {A : Finset X}
    (hA : #A ≠ 1) :
    astralValue w 𝒞 A = (astralSplits 𝒞 A).sup fun A' =>
      astralValue w 𝒞 A' + astralValue w 𝒞 (A \ A') +
        ((tripartitionWeight w A' (A \ A') Aᶜ : ℝ) : WithBot ℝ) := by
  sorry

/-- **What `V(A)` gives** (`dp`, Section 2: "`V(A)` gives the score for an optimal subtree on
`A`"). If `A` has a rooted binary tree with clusters in `X'`, then `V(A)` is the largest total
support of such a tree, and a tree that backtracking produces attains it. -/
theorem dp (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) {A : Finset X}
    (h : ∃ R, IsBinaryClusterTree 𝒞 A R) :
    (∃ R, IsBinaryClusterTree 𝒞 A R ∧
        astralValue w 𝒞 A = ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ)) ∧
      ∀ R, IsBinaryClusterTree 𝒞 A R →
        ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 A := by
  sorry

/-- **The search space** (`dp:restricted`, Section 2: "bipartitions that we allow in the species
tree we construct are restricted to those found in the set `X`"). Every tree that ASTRAL can return
draws its bipartitions from `X`. -/
theorem dp_restricted {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) {T : Finset (Finset X)} (hT : IsAstralOutput 𝒯 𝒳 T) :
    DrawsFrom T 𝒳 := by
  sorry

end AstralII
