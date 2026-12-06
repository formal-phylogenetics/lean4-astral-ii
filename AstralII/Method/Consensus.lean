module

public import AstralII.Trees

/-!
# Section 3.2.2: the greedy consensus

Mirarab, Warnow 2015, Section 3.2.2 and Supplementary Table S3. "The greedy consensus of a set of
trees is obtained by starting from a star tree and adding bipartitions from input trees in the
decreasing order of their frequency if they do not conflict with previous bipartitions. This process
ends when no remaining bipartition has frequency above a given threshold or when the tree is fully
resolved." Table S3, `greedy(G, t, b)`: it "sorts bipartitions by the descending order of frequency
(with arbitrary tiebreakers) and discards those with frequency below `t`", adds them one at a time,
ignoring those that conflict with the tree, and "if `b` is true, any remaining polytomies in the tree
are randomly resolved".

## Main results

* `greedy`: the greedy consensus is an unrooted tree, its splits other than the pendant edges are
  splits of the gene trees with frequency at least `t`, and every bipartition of the order is in it or
  conflicts with it (`greedy`).
* `greedy_resolved`: a fully resolved tree takes no further bipartition, so the process may stop
  there (`greedy:resolved`).
* `exists_isGreedyOrder`: a greedy order exists for every threshold.

## Conventions

* The frequency of a bipartition is the number of gene trees that have it; "frequency at least `t`",
  for the fractions `t` of Algorithm 3, is at least `t · k` gene trees. The text's "frequency above a
  given threshold" is Table S3's "discards those with frequency below `t`" and Algorithm 3's
  "frequency `≥ t`".
* The order of the bipartitions is any list of the nontrivial bipartitions of the gene trees with
  frequency at least `t`, one side for each, sorted by decreasing frequency: the tie-breakers are
  arbitrary. Random resolution is any binary tree containing the consensus.
* Two sides `A`, `B` conflict unless one contains the other, they are disjoint, or they cover the
  taxa (`Phylogenetics.IsSplitFamily`).
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The frequency of the bipartition with side `A` among the gene trees: the number that have it. -/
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

/-- The tree built from the star tree by adding the bipartitions of the list in order, each unless it
conflicts with the tree so far. -/
def greedyFold (L : List (Finset X)) : Finset (Finset X) :=
  L.foldl addIfCompatible starTree

/-- **`greedy(G, t, b)`** (Table S3): a greedy consensus of the gene trees with threshold `t`, for
some order of the bipartitions; if `b` is true, with its polytomies resolved: any binary tree that
contains it. -/
def IsGreedyConsensus {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (t : ℝ) (b : Bool)
    (gc : Finset (Finset X)) : Prop :=
  ∃ L, IsGreedyOrder 𝒯 t L ∧ if b then IsBinaryTree gc ∧ greedyFold L ⊆ gc else gc = greedyFold L

/-- **The greedy consensus** (`greedy`, Section 3.2.2; Table S3). For unrooted gene trees on at least
two taxa and an order with threshold `t`, the greedy consensus is an unrooted tree; each of its splits
other than the pendant edges is a split of a gene tree with frequency at least `t`; and each
bipartition of the order is in the tree or conflicts with it. -/
theorem greedy {k : ℕ} {𝒯 : Fin k → Finset (Finset X)} (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (hn : 2 ≤ Fintype.card X) {t : ℝ} {L : List (Finset X)} (hL : IsGreedyOrder 𝒯 t L) :
    IsUnrootedTree (greedyFold L) ∧
      (∀ A ∈ greedyFold L, 2 ≤ #A → 2 ≤ #Aᶜ → (∃ i, A ∈ 𝒯 i) ∧ t * k ≤ bipartitionFreq 𝒯 A) ∧
      ∀ A ∈ L, A ∈ greedyFold L ∨ ¬ CompatibleWith (greedyFold L) A := by
  sorry

/-- **A fully resolved tree is final** (`greedy:resolved`, Section 3.2.2: "This process ends ... when
the tree is fully resolved"). A bipartition that conflicts with no split of a binary tree is already
in it: once the tree is binary, adding the remaining bipartitions changes nothing. -/
theorem greedy_resolved {T : Finset (Finset X)} (hT : IsBinaryTree T) {A : Finset X}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (h : CompatibleWith T A) : A ∈ T := by
  sorry

/-- A greedy order exists for every threshold: sort the bipartitions by decreasing frequency. -/
theorem exists_isGreedyOrder {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    (t : ℝ) : ∃ L, IsGreedyOrder 𝒯 t L := by
  sorry

end AstralII
