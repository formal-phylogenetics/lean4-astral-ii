module

public import AstralII.External.Mirarab2014.Tripartitions
public import Mathlib.Data.Fintype.Perm

/-!
# Section 2: quartet trees, tripartitions, `QI` and the weights

Mirarab, Warnow 2015, Section 2 ("Background: ASTRAL-I"), and Supplementary Fig. S14a. The paper
recalls ASTRAL-I (Mirarab et al. 2014): the weighted quartet (WQ) score of a species tree; the
tripartitions defined by the nodes of an unrooted binary tree, and the quartet trees that a node
defines; the number `QI(T, T')` of Eq. (1) for two tripartitions; and the weight `w(T)` of Eq. (2).

## Main results

* `wq_multiset`: `k` binary gene trees on `n` taxa induce `k · C(n, 4)` quartet trees (`wq:multiset`).
* `score_eq_sum_card`: the WQ score counts the quartet trees of this multiset that the tree also
  induces (`wq`).
* `tripartition`: the nodes of a binary tree are its tripartitions, and conversely (`tripartition`).
* `node_quartets`: the quartet trees a node defines, `F(|A|, |B|, |C|)` of them, are induced by every
  tree with that node (`node-quartets`).
* `eq1`, `F_closed_form`: Eq. (1) and the closed form of `F` (`eq1`, `F`).
* `eq1_count`, `eq1_not_shared`: what Eq. (1) counts, and that it is not the number of quartet trees
  "shared by `T` and `T'`" that its description gives (`eq1:count`, `eq1:shared`).
* `eq2`: with Eq. (1) at the nodes of binary gene trees, Eq. (2) is the weight of the tripartition
  (`eq2`).

## Conventions

* Gene trees and species trees are unrooted trees given by the sides of their splits, pendant edges
  included (`Phylogenetics.IsUnrootedTree`); the input is a list `Fin k → Finset (Finset X)`, since
  gene trees may repeat. A node of a tree of degree at least three is its partition of the taxa
  (`Astral.vertices`).
* `QI1 C` is Eq. (1) for a `3 × 3` matrix `C`, the sum over the permutations `G₃` of `{1, 2, 3}`;
  `interMatrix A B` is the matrix `C_ij = |A_i ∩ B_j|`.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The WQ score -/

/-- A binary tree on `n` taxa induces exactly one quartet tree on each set of four taxa, `C(n, 4)`
in all. -/
theorem card_displays_eq_choose {g : Finset (Finset X)} (hg : IsBinaryTree g) :
    #(univ.filter fun s : QuartetTree X => Displays g s) = (Fintype.card X).choose 4 := by
  sorry

/-- **The multiset of quartet trees** (`wq:multiset`, Section 2: "Given a set `G` of `k` binary
input gene trees on `n` taxa, there is a multi-set of `k · C(n, 4)` quartet trees induced by the
input"). The weights `w(q, G)`, the multiplicities of the quartet trees in that multiset, sum to
`k · C(n, 4)`. -/
theorem wq_multiset {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) :
    ∑ s, geneWeight 𝒯 s = k * (Fintype.card X).choose 4 := by
  sorry

/-- **The WQ score** (`wq`, Section 2: "the number of quartet trees from this multi-set that the
given tree also induces"). ASTRAL's objective `∑_{q ∈ Q(T)} w(q, G)` counts, over the gene trees,
the quartet trees that each gene tree induces and `T` induces too. -/
theorem score_eq_sum_card {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (T : Finset (Finset X)) :
    score 𝒯 T = ∑ i, (#(univ.filter fun s : QuartetTree X => Displays (𝒯 i) s ∧ Displays T s) : ℝ) := by
  sorry

/-! ### Tripartitions -/

/-- Three pairwise disjoint sides of an unrooted tree that cover the taxa form a node of it: every
split of the tree has a side inside one of them. -/
theorem mem_vertices_of_sides {T : Finset (Finset X)} (hT : IsUnrootedTree T) {A B C : Finset X}
    (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hcov : A ∪ B ∪ C = univ) :
    ({A, B, C} : Finset (Finset X)) ∈ vertices T := by
  sorry

/-- **Nodes and tripartitions** (`tripartition`, Section 2: "Each internal node of an unrooted tree
divides the set of leaves into three parts, defining a tripartition, and vice versa, such
tripartitions define nodes in an unrooted tree"; Supplementary Fig. S14a: "conversely any given
tripartition defines a node"). Each node of an unrooted binary tree has exactly three parts;
conversely three pairwise disjoint sides of the tree that cover the taxa form one of its nodes. -/
theorem tripartition {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (∀ P ∈ vertices T, #P = 3) ∧
      ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, Disjoint A B → Disjoint A C → Disjoint B C → A ∪ B ∪ C = univ →
        ({A, B, C} : Finset (Finset X)) ∈ vertices T := by
  sorry

/-- **The quartet trees of a node** (`node-quartets`, Section 2: "Each tripartition also defines some
number of quartet topologies that will be induced by any tree that includes that tripartition as a
node"; Supplementary Fig. S14a: their number is
`C(|A|,2)|B||C| + |A|C(|B|,2)|C| + |A||B|C(|C|,2) = |A||B||C|(|A| + |B| + |C| - 3)/2`, and "any
tree that includes the node `u` will induce all these quartet topologies"). The quartet trees
associated with a node `(A|B|C)` of a tree number `F(|A|, |B|, |C|)`, and every tree with this node
induces each of them. -/
theorem node_quartets {T : Finset (Finset X)} {A B C : Finset X}
    (hP : ({A, B, C} : Finset (Finset X)) ∈ vertices T) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    #(univ.filter fun s : QuartetTree X => IsAnchoredAt A B C s) = F #A #B #C ∧
      2 * F #A #B #C = #A * #B * #C * (#A + #B + #C - 3) ∧
      ∀ T', ({A, B, C} : Finset (Finset X)) ∈ vertices T' →
        ∀ s, IsAnchoredAt A B C s → Displays T' s := by
  sorry

/-! ### Equation (1) -/

/-- `QI(C)` of Eq. (1): `∑_{(a,b,c) ∈ G₃} F(C_{1a}, C_{2b}, C_{3c})`, over the permutations of
`{1, 2, 3}`, for a `3 × 3` matrix `C` of natural numbers. -/
def QI1 (C : Fin 3 → Fin 3 → ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin 3), F (C 0 (σ 0)) (C 1 (σ 1)) (C 2 (σ 2))

/-- The matrix `C_ij = |A_i ∩ B_j|` of two tripartitions `T = A₁|A₂|A₃` and `T' = B₁|B₂|B₃`. -/
def interMatrix (A B : Fin 3 → Finset X) : Fin 3 → Fin 3 → ℕ := fun i j => #(A i ∩ B j)

/-- **Equation (1)** (`eq1`, Section 2). For `T = A₁|A₂|A₃` and `T' = B₁|B₂|B₃`,
`QI(T, T') = ∑_{(a,b,c) ∈ G₃} F(C_{1a}, C_{2b}, C_{3c})` with `C_ij = |A_i ∩ B_j|`: the six terms of
ASTRAL-I's supplement. -/
theorem eq1 (A₁ A₂ A₃ B₁ B₂ B₃ : Finset X) :
    QI1 (interMatrix ![A₁, A₂, A₃] ![B₁, B₂, B₃]) = QI A₁ A₂ A₃ B₁ B₂ B₃ := by
  sorry

/-- `QI(C)` is symmetric under transposing `C`: `F` is symmetric in its arguments. -/
theorem QI1_transpose (C : Fin 3 → Fin 3 → ℕ) : QI1 (fun i j => C j i) = QI1 C := by
  sorry

/-- **`F` in closed form** (`F`, Section 2: "`F(a, b, c) = C(a,2) b c + a C(b,2) c + a b C(c,2) =
abc(a + b + c - 3)/2`"). -/
theorem F_closed_form (a b c : ℕ) :
    F a b c = a.choose 2 * b * c + a * b.choose 2 * c + a * b * c.choose 2 ∧
      2 * F a b c = a * b * c * (a + b + c - 3) := by
  sorry

/-- **What Eq. (1) counts** (`eq1:count`). For three pairwise disjoint sets `T = (A₁|A₂|A₃)` and a
tripartition `T' = (B₁|B₂|B₃)` of the taxa, `QI(T, T')` is the number of quartet trees associated
with both with the same cherry inside a part of each. -/
theorem eq1_count {A₁ A₂ A₃ B₁ B₂ B₃ : Finset X} (hA₁₂ : Disjoint A₁ A₂) (hA₁₃ : Disjoint A₁ A₃)
    (hA₂₃ : Disjoint A₂ A₃) (hB₁₂ : Disjoint B₁ B₂) (hB₁₃ : Disjoint B₁ B₃) (hB₂₃ : Disjoint B₂ B₃)
    (hB : B₁ ∪ B₂ ∪ B₃ = univ) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hB₃ : B₃.Nonempty) :
    QI1 (interMatrix ![A₁, A₂, A₃] ![B₁, B₂, B₃]) =
      #(univ.filter fun s : QuartetTree X =>
        ∃ Q, IsAnchoredWith A₁ A₂ A₃ Q s ∧ IsAnchoredWith B₁ B₂ B₃ Q s) := by
  sorry

/-- **Eq. (1) is not the number of quartet trees shared by two tripartitions** (`eq1:shared`;
Section 2 describes Eq. (1) as "the number of quartets shared by `T` and `T'`"). The tree `ab|cd`
has the nodes `T = ({a, b}|{c}|{d})` and `T' = ({a}|{b}|{c, d})`, and both define its quartet tree
`ab|cd`, but Eq. (1) gives `0`. -/
theorem eq1_not_shared :
    QI1 (interMatrix ![({0, 1} : Finset (Fin 4)), {2}, {3}] ![{0}, {1}, {2, 3}]) = 0 ∧
      ∃ s : QuartetTree (Fin 4), IsAnchoredAt {0, 1} {2} {3} s ∧ IsAnchoredAt {0} {1} {2, 3} s := by
  sorry

/-! ### Equation (2) -/

/-- `w(T)` of Eq. (2) for a tripartition `T = (A₁|A₂|A₃)`: `∑_{g ∈ G} ∑_{T' ∈ N(g)} QI(T, T')`, with
`QI(T, T')` at a node `T'` of a gene tree summed over the numberings of its parts
(`Astral.qiNode`), Eq. (1) at a node with three parts. -/
def w2 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (A₁ A₂ A₃ : Finset X) : ℕ :=
  ∑ i, ∑ P ∈ vertices (𝒯 i), qiNode A₁ A₂ A₃ P

/-- At a node with three parts, the sum over the numberings of its parts is Eq. (1), whatever the
numbering. -/
theorem qiNode_eq_QI1 (A₁ A₂ A₃ : Finset X) {B₁ B₂ B₃ : Finset X} (h₁₂ : B₁ ≠ B₂) (h₁₃ : B₁ ≠ B₃)
    (h₂₃ : B₂ ≠ B₃) :
    qiNode A₁ A₂ A₃ {B₁, B₂, B₃} = QI1 (interMatrix ![A₁, A₂, A₃] ![B₁, B₂, B₃]) := by
  sorry

/-- **Equation (2)** (`eq2`, Section 2). For binary gene trees and three pairwise disjoint sets of
taxa `T = (A₁|A₂|A₃)`, `w(T) = ∑_{g ∈ G} ∑_{T' ∈ N(g)} QI(T, T')` is the total weight of the quartet
trees associated with `T`, each counted as many times as the gene trees induce it. -/
theorem eq2 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ = w2 𝒯 A₁ A₂ A₃ := by
  sorry

end AstralII
