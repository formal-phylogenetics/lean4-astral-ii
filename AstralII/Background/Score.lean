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
* `mem_sides_iff`: `X'` is the set of the sides of the bipartitions in `X` (`xprime`).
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
  refine sum_congr rfl fun s _ => if_congr ?_ rfl rfl
  constructor
  · rintro ⟨D₁, h₁, D₂, h₂, D₃, h₃, n₁₂, n₁₃, n₂₃, h⟩
    simp only [mem_insert, mem_singleton] at h₁ h₂ h₃
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      rcases h₃ with rfl | rfl | rfl <;>
      first
      | exact absurd rfl n₁₂ | exact absurd rfl n₁₃ | exact absurd rfl n₂₃
      | exact h
      | exact (isAnchoredAt_comm _ _ _ _).1 h
      | exact (isAnchoredAt_rotate _ _ _ _).1 h
      | exact (isAnchoredAt_rotate _ _ _ _).2 h
      | exact (isAnchoredAt_comm _ _ _ _).1 ((isAnchoredAt_rotate _ _ _ _).1 h)
      | exact (isAnchoredAt_comm _ _ _ _).1 ((isAnchoredAt_rotate _ _ _ _).2 h)
  · intro h
    exact ⟨A, by simp, B, by simp, C, by simp, hAB, hAC, hBC, h⟩

/-- **The score from the nodes** (`wq-half`, Section 2: "the WQ score of the species tree can be
computed by summing `w(T)` for all nodes in the tree and then dividing this sum by 2 (every gene tree
quartet will be counted twice)"). For every unrooted tree `T` and weights `w`, the weights of the
nodes of `T` sum to twice the weighted quartet score of `T`: each quartet tree that `T` induces is
associated with exactly two of its nodes (Lemma 1 of ASTRAL-I), and the others with none. -/
theorem wq_half {T : Finset (Finset X)} (hT : IsUnrootedTree T) (w : QuartetTree X → ℝ) :
    ∑ P ∈ vertices T, vertexWeight w P = 2 * quartetSupport w T := by
  unfold vertexWeight quartetSupport
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hs : Displays T s
  · obtain ⟨B, C, hBC, hB, hC, hd, -⟩ := s.exists_eq_pair
    obtain ⟨x₁, x₂, -, rfl⟩ := card_eq_two.1 hB
    obtain ⟨y₁, y₂, -, rfl⟩ := card_eq_two.1 hC
    have hne : ({x₁, x₂} : Finset X) ≠ {y₁, y₂} := fun e => by
      have := disjoint_left.1 hd (mem_insert_self x₁ {x₂})
      rw [← e] at this
      exact this (mem_insert_self _ _)
    obtain ⟨u, v, huv, hf, -, -⟩ :=
      External.Mirarab2014.lemma1 hT hs (by rw [hBC]; simp) (by rw [hBC]; simp) hne
    rw [hf, card_pair huv, ite_eq_left_iff.2 (fun h => absurd hs h)]
    push_cast
    ring
  · rw [filter_false_of_mem (fun P hP => not_isAnchoredAtVertex_of_not_displays hs hP), card_empty]
    simp [hs]

/-- The WQ score of a binary species tree is half the sum, over its nodes `(A|B|C)`, of the weights
`w(A|B|C)` that Eq. (2) computes from binary gene trees. -/
theorem wq_half_score {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    score 𝒯 T = (∑ P ∈ vertices T, vertexWeight (geneWeight 𝒯) P) / 2 ∧
      ∀ P ∈ vertices T, ∀ A B C, P = {A, B, C} → A ≠ B → A ≠ C → B ≠ C →
        vertexWeight (geneWeight 𝒯) P = w2 𝒯 A B C := by
  refine ⟨?_, fun P hP A B C hABC hAB hAC hBC => ?_⟩
  · rw [wq_half hT.isUnrootedTree, score]
    ring
  · have hV : IsVertexPartition T P := (mem_filter.1 hP).2
    subst hABC
    rw [vertexWeight_eq_tripartitionWeight _ hAB hAC hBC]
    exact eq2 𝒯 h𝒯 (hV.pairwiseDisjoint A (by simp) B (by simp) hAB)
      (hV.pairwiseDisjoint A (by simp) C (by simp) hAC)
      (hV.pairwiseDisjoint B (by simp) C (by simp) hBC)

/-! ### The dynamic program -/

/-- **The allowed clusters** (`xprime`, Section 2: "Let `X' = {A : A|L - A ∈ X}` (thus, `X'` is the
set of both parts from all bipartitions in `X`)"). For a set `X` of bipartitions, a set of taxa is in
`X'` (`Astral.sides X`) exactly when its bipartition is in `X`. -/
theorem mem_sides_iff {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b)
    {A : Finset X} : A ∈ sides 𝒳 ↔ bipartition A ∈ 𝒳 := by
  constructor
  · intro h
    obtain ⟨b, hb, hAb⟩ := mem_biUnion.1 h
    obtain ⟨B, -, -, rfl⟩ := h𝒳 b hb
    simp only [bipartition, id, mem_insert, mem_singleton] at hAb
    rcases hAb with rfl | rfl
    · exact hb
    · simpa [bipartition, pair_comm] using hb
  · intro h
    exact mem_biUnion.2 ⟨_, h, by simp [bipartition]⟩

/-- **The recursion** (`dp:recursion`, Section 2:
`V(A) = max_{A', A - A' ∈ X'} {V(A') + V(A - A') + w(A'|A - A'|L - A)}`). For `|A| ≠ 1`, `V(A)` is
the largest, over the allowed splits `A'` of `A` with `A'` and `A - A'` in `X'`, of
`V(A') + V(A - A') + w(A'|A - A'|L - A)`. -/
theorem dp_recursion (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) {A : Finset X}
    (hA : #A ≠ 1) :
    astralValue w 𝒞 A = (astralSplits 𝒞 A).sup fun A' =>
      astralValue w 𝒞 A' + astralValue w 𝒞 (A \ A') +
        ((tripartitionWeight w A' (A \ A') Aᶜ : ℝ) : WithBot ℝ) :=
  astralValue_of_card_ne_one w 𝒞 hA

/-- **What `V(A)` gives** (`dp`, Section 2: "`V(A)` gives the score for an optimal subtree on
`A`"). If `A` has a rooted binary tree with clusters in `X'`, then `V(A)` is the largest total
support of such a tree, and a tree that backtracking produces attains it. -/
theorem dp (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) {A : Finset X}
    (h : ∃ R, IsBinaryClusterTree 𝒞 A R) :
    (∃ R, IsBinaryClusterTree 𝒞 A R ∧
        astralValue w 𝒞 A = ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ)) ∧
      ∀ R, IsBinaryClusterTree 𝒞 A R →
        ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 A :=
  External.Mirarab2014.astralValue_eq_sup_nodeCount w 𝒞 h

/-- **The search space** (`dp:restricted`, Section 2: "bipartitions that we allow in the species
tree we construct are restricted to those found in the set `X`"). Every tree that ASTRAL can return
draws its bipartitions from `X`. -/
theorem dp_restricted {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) {T : Finset (Finset X)} (hT : IsAstralOutput 𝒯 𝒳 T) :
    DrawsFrom T 𝒳 := by
  obtain ⟨R, hR, rfl⟩ := hT
  obtain ⟨hRt, -⟩ := hR.spec
  exact (drawsFrom_iff_subset_sides h𝒳).2 (hRt.unroot_subset fun A hA => compl_mem_sides h𝒳 hA)

end AstralII
