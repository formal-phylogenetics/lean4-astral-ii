module

public import AstralII.Method.Weight
public import AstralII.External.Mirarab2014.Theorems

/-!
# Section 3.1: the running time, Theorem 2

Mirarab, Warnow 2015, abstract, Sections 1 and 3.1, Theorem 2: "The running time of ASTRAL-II is
`O(nk|X|²)`", against ASTRAL-I's `O(n²k|X|²)`. "The score `w` needs to be calculated for each
tripartition and `O(|X|²)` such tripartitions need to be scored. ASTRAL-I computes `w` in `O(n²k)`
time for each tripartition, but in ASTRAL-II, we use a better algorithm that uses only `O(nk)` time."

## Main results

* `tripartitions_count`: at most `6|X|²` tripartitions to score (`tripartitions-count`).
* `astral1_weight_time`: ASTRAL-I's weights take `O(n²k)` per tripartition
  (`astral1:w-time`).
* `theorem2`: ASTRAL-II runs in at most `24 n k |X|²` operations (`thm2`).
* `intro_factor`: the weights of ASTRAL-II cost `(2n - 1)/(n(n - 2))` times those of ASTRAL-I, an
  improvement "by a factor of `n`" (`intro:factor`).
* `abs_time`: the two running times of the abstract (`abs:time`).

## Conventions

There is no machine model: as for ASTRAL-I in lean4-astral (`Astral.astralOperations`), each count
is the number of operations that the paper charges, read from what each step enumerates. ASTRAL-II
keeps ASTRAL-I's steps 1 (the allowed tripartitions, `Astral.tripartitionOperations`) and 3 (the
dynamic program, `Astral.recursionOperations`) and replaces step 2, which charges `n` for each pair of
an allowed tripartition and a node of a gene tree, by Algorithm 1, which charges one operation for
each pair of an allowed tripartition and a step of the traversal of a rooted gene tree.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The operations of ASTRAL-II on the rooted gene trees `G` with the allowed clusters `𝒞 = X'`:
ASTRAL-I's steps 1 and 3, and for step 2 the steps of Algorithm 1 for each allowed tripartition. -/
def astralIIOperations {k : ℕ} (G : Fin k → GeneTree X) (𝒞 : Finset (Finset X)) : ℕ :=
  tripartitionOperations 𝒞 + #(allowedTripartitions 𝒞) * ∑ i, (postOrder (G i)).length +
    recursionOperations 𝒞

/-- **The number of tripartitions** (`tripartitions-count`, Section 3.1: "`O(|X|²)` such
tripartitions need to be scored"). The allowed tripartitions `(A'|A - A'|L - A)` number at most
`6|X|²`. -/
theorem tripartitions_count {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    #(allowedTripartitions (sides 𝒳)) ≤ 6 * #𝒳 ^ 2 := by
  sorry

/-- **ASTRAL-I's weights** (`astral1:w-time`, Section 3.1: "In ASTRAL-I, we sum over `O(nk)` input
gene tree nodes, and, for each node, we first calculate `C` and then compute `QI` using Equation (1).
We represent subsets of taxa as bitsets, which results in `O(n)` running time for calculating `C`;
therefore, calculating each `w` requires `O(n²k)`"). For `k` binary gene trees on `n` taxa, the
operations of ASTRAL-I for one tripartition, `n` for each node of each gene tree, are at most
`n²k`. -/
theorem astral1_weight_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) :
    Fintype.card X * ∑ i, #(vertices (𝒯 i)) ≤ Fintype.card X ^ 2 * k := by
  sorry

/-- **Theorem 2** (`thm2`, Section 3.1: "The running time of ASTRAL-II is `O(nk|X|²)`"). For
`k ≥ 1` rooted gene trees whose leaves are the `n` taxa, each once, and a set `X` of bipartitions,
ASTRAL-II takes at most `24 n k |X|²` operations. -/
theorem theorem2 {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) (hk : 1 ≤ k)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralIIOperations G (sides 𝒳) ≤ 24 * Fintype.card X * k * #𝒳 ^ 2 := by
  sorry

/-- **A factor of `n`** (`intro:factor`, Section 1: "We improve the running time asymptotically by a
factor of `n`"). For `k` gene trees whose leaves are the `n ≥ 2` taxa, each once, ASTRAL-I's step 2
charges `n(n - 2)` operations for each allowed tripartition and gene tree, and Algorithm 1 charges
`2n - 1`: ASTRAL-I's count times `2n - 1` is ASTRAL-II's count times `n(n - 2)`. -/
theorem intro_factor {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) (hn : 2 ≤ Fintype.card X)
    (𝒞 : Finset (Finset X)) :
    (2 * Fintype.card X - 1) * weightOperations (fun i => unroot (G i).clusters) 𝒞 =
      Fintype.card X * (Fintype.card X - 2) *
        (#(allowedTripartitions 𝒞) * ∑ i, (postOrder (G i)).length) := by
  sorry

/-- **The running times of the abstract** (`abs:time`: "ASTRAL's running time is `O(n²k|X|²)`, and
ASTRAL-II's running time is `O(nk|X|²)`"). For `k ≥ 1` rooted gene trees whose leaves are the `n`
taxa, each once, ASTRAL-I takes at most `18 n² k |X|²` operations on their unrooted trees, and
ASTRAL-II at most `24 n k |X|²`. -/
theorem abs_time {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) (hk : 1 ≤ k)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralOperations (fun i => unroot (G i).clusters) (sides 𝒳) ≤
        18 * Fintype.card X ^ 2 * k * #𝒳 ^ 2 ∧
      astralIIOperations G (sides 𝒳) ≤ 24 * Fintype.card X * k * #𝒳 ^ 2 := by
  sorry

end AstralII
