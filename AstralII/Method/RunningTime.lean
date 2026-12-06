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

As in the paper's argument for Theorem 2 ("The score `w` ... needs to be calculated for each
tripartition and `O(|X|²)` such tripartitions need to be scored"), the counts are those of the search
over a given set `X`: the heuristics that build `X` (Section 3.2) are not counted.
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

/-- The pairs of a cluster of `X' ∪ {L}` and a cluster of `X'` number at most `6|X|²`. -/
theorem card_product_sides_le {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    #((insert univ (sides 𝒳)) ×ˢ (sides 𝒳)) ≤ 6 * #𝒳 ^ 2 := by
  have hc : #(sides 𝒳) ≤ 2 * #𝒳 := card_sides_le h𝒳
  have hci : #(insert univ (sides 𝒳)) ≤ 2 * #𝒳 + 1 := (card_insert_le _ _).trans (by omega)
  rw [card_product]
  calc #(insert univ (sides 𝒳)) * #(sides 𝒳) ≤ (2 * #𝒳 + 1) * (2 * #𝒳) := Nat.mul_le_mul hci hc
    _ ≤ 6 * #𝒳 ^ 2 := by nlinarith

/-- Step 1 of ASTRAL-I, kept by ASTRAL-II, takes at most `6n|X|²` operations. -/
theorem tripartitionOperations_le {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    tripartitionOperations (sides 𝒳) ≤ 6 * Fintype.card X * #𝒳 ^ 2 := by
  unfold tripartitionOperations
  calc Fintype.card X * #((insert univ (sides 𝒳)) ×ˢ (sides 𝒳))
      ≤ Fintype.card X * (6 * #𝒳 ^ 2) := Nat.mul_le_mul_left _ (card_product_sides_le h𝒳)
    _ = 6 * Fintype.card X * #𝒳 ^ 2 := by ring

/-- Step 3 of ASTRAL-I, the dynamic program, kept by ASTRAL-II, takes at most `6|X|²`
operations. -/
theorem recursionOperations_le {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) : recursionOperations (sides 𝒳) ≤ 6 * #𝒳 ^ 2 := by
  unfold recursionOperations
  calc ∑ A ∈ insert univ (sides 𝒳), #((sides 𝒳).filter fun A' => A' ⊂ A)
      ≤ ∑ _A ∈ insert univ (sides 𝒳), #(sides 𝒳) := sum_le_sum fun A _ => card_filter_le _ _
    _ = #((insert univ (sides 𝒳)) ×ˢ (sides 𝒳)) := by rw [sum_const, smul_eq_mul, card_product]
    _ ≤ 6 * #𝒳 ^ 2 := card_product_sides_le h𝒳

/-- A gene tree whose leaves are the taxa, each once, has `n` leaves. -/
theorem length_leaves_eq {g : GeneTree X} (hnd : g.leaves.Nodup) (hcov : g.leafSet = univ) :
    g.leaves.length = Fintype.card X := by
  rw [← List.toFinset_card_of_nodup hnd, ← card_univ, ← hcov]
  rfl

/-- **The number of tripartitions** (`tripartitions-count`, Section 3.1: "`O(|X|²)` such
tripartitions need to be scored"). The allowed tripartitions `(A'|A - A'|L - A)` number at most
`6|X|²`. -/
theorem tripartitions_count {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    #(allowedTripartitions (sides 𝒳)) ≤ 6 * #𝒳 ^ 2 :=
  (card_le_card (filter_subset _ _)).trans (card_product_sides_le h𝒳)

/-- **ASTRAL-I's weights** (`astral1:w-time`, Section 3.1: "In ASTRAL-I, we sum over `O(nk)` input
gene tree nodes, and, for each node, we first calculate `C` and then compute `QI` using Equation (1).
We represent subsets of taxa as bitsets, which results in `O(n)` running time for calculating `C`;
therefore, calculating each `w` requires `O(n²k)`"). For `k` binary gene trees on `n` taxa, the
operations of ASTRAL-I for one tripartition, `n` for each node of each gene tree, are at most
`n²k`. -/
theorem astral1_weight_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) :
    Fintype.card X * ∑ i, #(vertices (𝒯 i)) ≤ Fintype.card X ^ 2 * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  -- the gene trees have at most `kn` nodes (ASTRAL-I's supplement, Theorem 1)
  have h := (External.Mirarab2014.supp_theorem1 𝒯 h𝒯 hk (𝒳 := ∅) (by simp)).2.2.1
  calc Fintype.card X * ∑ i, #(vertices (𝒯 i)) ≤ Fintype.card X * (k * Fintype.card X) :=
        Nat.mul_le_mul_left _ h
    _ = Fintype.card X ^ 2 * k := by ring

/-- **Theorem 2** (`thm2`, Section 3.1: "The running time of ASTRAL-II is `O(nk|X|²)`"). For
`k ≥ 1` rooted gene trees whose leaves are the `n` taxa, each once, and a set `X` of bipartitions,
ASTRAL-II takes at most `24 n k |X|²` operations. -/
theorem theorem2 {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) (hk : 1 ≤ k)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralIIOperations G (sides 𝒳) ≤ 24 * Fintype.card X * k * #𝒳 ^ 2 := by
  set n := Fintype.card X
  set x := #𝒳
  -- each gene tree: `2n - 1` steps of Algorithm 1
  have hsteps : ∑ i, (postOrder (G i)).length ≤ 2 * n * k := by
    calc ∑ i, (postOrder (G i)).length = ∑ _i : Fin k, (2 * n - 1) := sum_congr rfl fun i _ => by
          rw [length_postOrder, length_leaves_eq (hG i).1 (hG i).2]
      _ ≤ ∑ _i : Fin k, 2 * n := sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = 2 * n * k := by simp [mul_comm]
  have hn : 1 ≤ n := by
    have := (G ⟨0, hk⟩).one_le_length_leaves
    rwa [length_leaves_eq (hG _).1 (hG _).2] at this
  have h2 := tripartitions_count h𝒳
  calc astralIIOperations G (sides 𝒳)
      ≤ 6 * n * x ^ 2 + 6 * x ^ 2 * (2 * n * k) + 6 * x ^ 2 := by
        unfold astralIIOperations
        exact add_le_add (add_le_add (tripartitionOperations_le h𝒳)
          (Nat.mul_le_mul h2 hsteps)) (recursionOperations_le h𝒳)
    _ ≤ 6 * (n * k) * x ^ 2 + 12 * n * k * x ^ 2 + 6 * (n * k) * x ^ 2 := by
        have hnk : 1 ≤ n * k := Nat.one_le_iff_ne_zero.2 (by positivity)
        have e1 : 6 * n * x ^ 2 ≤ 6 * (n * k) * x ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_right n hk))
        have e2 : 6 * x ^ 2 * (2 * n * k) = 12 * n * k * x ^ 2 := by ring
        have e3 : 6 * x ^ 2 ≤ 6 * (n * k) * x ^ 2 := by
          calc 6 * x ^ 2 = 6 * 1 * x ^ 2 := by ring
            _ ≤ 6 * (n * k) * x ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hnk)
        linarith
    _ = 24 * n * k * x ^ 2 := by ring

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
  unfold weightOperations
  have hv : ∀ i, #(vertices (unroot (G i).clusters)) = Fintype.card X - 2 := fun i =>
    card_vertices_of_isBinaryTree (AstralII.GeneTree.isBinaryTree_unroot (hG i).1 (hG i).2) hn
  have hl : ∀ i, (postOrder (G i)).length = 2 * Fintype.card X - 1 := fun i => by
    rw [length_postOrder, length_leaves_eq (hG i).1 (hG i).2]
  simp only [hv, hl, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **The running times of the abstract** (`abs:time`: "ASTRAL's running time is `O(n²k|X|²)`, and
ASTRAL-II's running time is `O(nk|X|²)`"). For `k ≥ 1` rooted gene trees whose leaves are the `n`
taxa, each once, ASTRAL-I takes at most `18 n² k |X|²` operations on their unrooted trees, and
ASTRAL-II at most `24 n k |X|²`. -/
theorem abs_time {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) (hk : 1 ≤ k)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralOperations (fun i => unroot (G i).clusters) (sides 𝒳) ≤
        18 * Fintype.card X ^ 2 * k * #𝒳 ^ 2 ∧
      astralIIOperations G (sides 𝒳) ≤ 24 * Fintype.card X * k * #𝒳 ^ 2 :=
  ⟨(External.Mirarab2014.theorem1_time _
      (fun i => AstralII.GeneTree.isBinaryTree_unroot (hG i).1 (hG i).2) hk h𝒳).trans
      (le_of_eq (by ring)),
    theorem2 G hG hk h𝒳⟩

end AstralII
