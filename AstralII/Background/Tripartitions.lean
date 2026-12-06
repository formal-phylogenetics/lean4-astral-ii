module

public import AstralII.External.Mirarab2014.Tripartitions
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Astral.Approach.Recursion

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
* `tripartition`, `tripartition_exists`: the nodes of a binary tree are its tripartitions, and
  conversely every tripartition is a node of some binary tree (`tripartition`,
  `tripartition:exists`).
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
  rw [← card_univ, ← card_powersetCard]
  refine card_bij (fun s _ => s.taxa) (fun s _ => mem_powersetCard.2 ⟨subset_univ _, s.card_taxa⟩)
    (fun s hs s' hs' h => hg.isUnrootedTree.displays_unique (mem_filter.1 hs).2
      (mem_filter.1 hs').2 h) (fun q hq => ?_)
  obtain ⟨s, hs, hd⟩ := hg.exists_displays (mem_powersetCard.1 hq).2
  exact ⟨s, mem_filter.2 ⟨mem_univ s, hd⟩, mem_treesOn.1 hs⟩

/-- Counting pairs: the number of gene trees with a property, summed over the quartet trees, is the
number of quartet trees, summed over the gene trees. -/
theorem sum_card_filter_comm {k : ℕ} (p : Fin k → QuartetTree X → Prop) [∀ i s, Decidable (p i s)] :
    ∑ s, (#(univ.filter fun i => p i s) : ℝ) = ∑ i, (#(univ.filter fun s => p i s) : ℝ) := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact sum_comm

/-- **The multiset of quartet trees** (`wq:multiset`, Section 2: "Given a set `G` of `k` binary
input gene trees on `n` taxa, there is a multi-set of `k · C(n, 4)` quartet trees induced by the
input"). The weights `w(q, G)`, the multiplicities of the quartet trees in that multiset, sum to
`k · C(n, 4)`. -/
theorem wq_multiset {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) :
    ∑ s, geneWeight 𝒯 s = k * (Fintype.card X).choose 4 := by
  unfold geneWeight quartetCount
  rw [sum_card_filter_comm (fun i s => Displays (id (𝒯 i)) s)]
  simp only [id, card_displays_eq_choose (h𝒯 _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **The WQ score** (`wq`, Section 2: "the number of quartet trees from this multi-set that the
given tree also induces"). ASTRAL's objective `∑_{q ∈ Q(T)} w(q, G)` counts, over the gene trees,
the quartet trees that each gene tree induces and `T` induces too. -/
theorem score_eq_sum_card {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (T : Finset (Finset X)) :
    score 𝒯 T = ∑ i, (#(univ.filter fun s : QuartetTree X => Displays (𝒯 i) s ∧ Displays T s) : ℝ) := by
  rw [← sum_card_filter_comm (fun i s => Displays (𝒯 i) s ∧ Displays T s)]
  unfold score quartetSupport geneWeight quartetCount
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · simp [h]
  · simp [h]

/-! ### Tripartitions -/

/-- A partition of the taxa into three sides of an unrooted tree has a side of every split of the
tree inside one of its parts: otherwise the parts inside the side and the parts outside it would be
four. -/
theorem edge_in_block_of_card_three {T P : Finset (Finset X)} (hT : IsUnrootedTree T)
    (hPT : ∀ B ∈ P, B ∈ T)
    (hcov : P.sup id = univ) (h3 : #P = 3) {D : Finset X} (hD : D ∈ T) :
    (∃ B ∈ P, D ⊆ B) ∨ ∃ B ∈ P, Dᶜ ⊆ B := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have key : ∀ B ∈ P, B ⊆ D ∨ Disjoint D B := by
    intro B hB
    rcases hT.compatible hD (hPT B hB) with h | h | h | h
    · exact absurd h (h1 B hB)
    · exact Or.inl h
    · exact Or.inr h
    · refine absurd (fun z hz => ?_) (h2 B hB)
      have : z ∈ D ∪ B := h ▸ mem_univ z
      rcases mem_union.1 this with h' | h'
      · exact absurd h' (mem_compl.1 hz)
      · exact h'
  have blk : ∀ z, ∃ B ∈ P, z ∈ B := fun z => by
    have : z ∈ P.sup id := hcov ▸ mem_univ z
    simpa [mem_sup] using this
  have sub : ∀ {B z}, B ∈ P → z ∈ B → z ∈ D → B ⊆ D := fun hB hzB hzD =>
    (key _ hB).resolve_right fun hd => disjoint_left.1 hd hzD hzB
  have dis : ∀ {B z}, B ∈ P → z ∈ B → z ∉ D → Disjoint D B := fun hB hzB hzD =>
    (key _ hB).resolve_left fun hs => hzD (hs hzB)
  obtain ⟨x, hx⟩ := hT.nonempty_of_mem hD
  obtain ⟨Bx, hBx, hxB⟩ := blk x
  obtain ⟨x', hx'D, hx'B⟩ := not_subset.1 (h1 Bx hBx)
  obtain ⟨Bx', hBx', hx'B'⟩ := blk x'
  obtain ⟨y, hy⟩ := hT.nonempty_of_mem (hT.compl_mem hD)
  obtain ⟨By, hBy, hyB⟩ := blk y
  obtain ⟨y', hy'D, hy'B⟩ := not_subset.1 (h2 By hBy)
  obtain ⟨By', hBy', hy'B'⟩ := blk y'
  have sx := sub hBx hxB hx
  have sx' := sub hBx' hx'B' hx'D
  have dy := dis hBy hyB (mem_compl.1 hy)
  have dy' := dis hBy' hy'B' (mem_compl.1 hy'D)
  have n1 : Bx ≠ Bx' := fun e => hx'B (e ▸ hx'B')
  have n2 : By ≠ By' := fun e => hy'B (e ▸ hy'B')
  have n3 : ∀ {B B'}, B ⊆ D → Disjoint D B' → B ∈ P → B ≠ B' := fun hs hd hB e => by
    obtain ⟨z, hz⟩ := (hT.nonempty_of_mem (hPT _ hB))
    exact disjoint_left.1 hd (hs hz) (e ▸ hz)
  have hsub : ({Bx, Bx', By, By'} : Finset (Finset X)) ⊆ P := by
    intro B hB
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> assumption
  have hc := card_le_card hsub
  rw [card_insert_of_notMem (by simp [n1, n3 sx dy hBx, n3 sx dy' hBx]),
    card_insert_of_notMem (by simp [n3 sx' dy hBx', n3 sx' dy' hBx']), card_pair n2] at hc
  omega

/-- Three pairwise disjoint sides of an unrooted tree that cover the taxa form a node of it: every
split of the tree has a side inside one of them. -/
theorem mem_vertices_of_sides {T : Finset (Finset X)} (hT : IsUnrootedTree T) {A B C : Finset X}
    (hA : A ∈ T) (hB : B ∈ T) (hC : C ∈ T) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hcov : A ∪ B ∪ C = univ) :
    ({A, B, C} : Finset (Finset X)) ∈ vertices T := by
  have ne : ∀ {D E : Finset X}, D ∈ T → Disjoint D E → D ≠ E := fun hD hd e => by
    obtain ⟨x, hx⟩ := hT.nonempty_of_mem hD
    exact disjoint_left.1 hd hx (e ▸ hx)
  have hAB' := ne hA hAB
  have hAC' := ne hA hAC
  have hBC' := ne hB hBC
  have h3 : #({A, B, C} : Finset (Finset X)) = 3 := by
    rw [card_insert_of_notMem (by simp [hAB', hAC']), card_pair hBC']
  have hdisj : ∀ D ∈ ({A, B, C} : Finset (Finset X)), ∀ E ∈ ({A, B, C} : Finset (Finset X)),
      D ≠ E → Disjoint D E := by
    intro D hD E hE hDE
    simp only [mem_insert, mem_singleton] at hD hE
    rcases hD with rfl | rfl | rfl <;> rcases hE with rfl | rfl | rfl <;>
      first | exact absurd rfl hDE | assumption | exact Disjoint.symm ‹_›
  have hcov' : ({A, B, C} : Finset (Finset X)).sup id = univ := by
    simp only [sup_insert, sup_singleton, id]
    rw [← hcov, union_assoc]
  refine mem_filter.2 ⟨mem_univ _, ⟨fun D hD => ?_, hdisj, hcov', h3.ge, fun D hD => ?_⟩⟩
  · simp only [mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;> assumption
  · exact edge_in_block_of_card_three hT (fun E hE => by
      simp only [mem_insert, mem_singleton] at hE
      rcases hE with rfl | rfl | rfl <;> assumption) hcov' h3 hD

/-- **Nodes and tripartitions** (`tripartition`, Section 2: "Each internal node of an unrooted tree
divides the set of leaves into three parts, defining a tripartition, and vice versa, such
tripartitions define nodes in an unrooted tree"; Supplementary Fig. S14a: "conversely any given
tripartition defines a node"). Each node of an unrooted binary tree has exactly three parts;
conversely three pairwise disjoint sides of the tree that cover the taxa form one of its nodes. -/
theorem tripartition {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (∀ P ∈ vertices T, #P = 3) ∧
      ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, Disjoint A B → Disjoint A C → Disjoint B C → A ∪ B ∪ C = univ →
        ({A, B, C} : Finset (Finset X)) ∈ vertices T :=
  ⟨fun _ hP => card_eq_three_of_mem_vertices hT hP,
    fun _ hA _ hB _ hC hAB hAC hBC hcov =>
      mem_vertices_of_sides hT.isUnrootedTree hA hB hC hAB hAC hBC hcov⟩

/-- **Every tripartition is a node** (`tripartition:exists`, Supplementary Fig. S14a: "conversely
any given tripartition defines a node"). Every partition of the taxa into three nonempty parts is a
node of some unrooted binary tree: join binary trees on the three parts. -/
theorem tripartition_exists {A B C : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = univ) :
    ∃ T, IsBinaryTree T ∧ ({A, B, C} : Finset (Finset X)) ∈ vertices T := by
  obtain ⟨RA, hRA⟩ := exists_isBinaryClusterTree (𝒞 := univ) hA fun D _ _ => mem_univ D
  obtain ⟨RB, hRB⟩ := exists_isBinaryClusterTree (𝒞 := univ) hB fun D _ _ => mem_univ D
  obtain ⟨RC, hRC⟩ := exists_isBinaryClusterTree (𝒞 := univ) hC fun D _ _ => mem_univ D
  have hRAB := IsBinaryClusterTree.node (mem_univ A) (mem_univ B) hAB hRA hRB
  have hdis : Disjoint (A ∪ B) C := disjoint_union_left.2 ⟨hAC, hBC⟩
  have hR := IsBinaryClusterTree.node (mem_univ _) (mem_univ C) hdis hRAB hRC
  rw [hcov] at hR
  set R := insert univ (insert (A ∪ B) (RA ∪ RB) ∪ RC)
  have hmem : ∀ {D}, D ∈ R → D ≠ univ → D ∈ unroot R := fun hD hDu =>
    mem_unroot.2 (Or.inl ⟨hD, hDu⟩)
  have hne : ∀ {D E : Finset X}, E.Nonempty → Disjoint D E → D ≠ univ := by
    intro D E hE hd hu
    obtain ⟨e, he⟩ := hE
    exact disjoint_left.1 hd (hu ▸ mem_univ e) he
  refine ⟨unroot R, hR.isBinaryTree_unroot, mem_vertices_of_sides hR.isBinaryTree_unroot.isUnrootedTree
    (hmem (by simp [R, hRA.self_mem]) (hne hB hAB)) (hmem (by simp [R, hRB.self_mem]) (hne hA hAB.symm))
    (hmem (by simp [R, hRC.self_mem]) (hne hA hAC.symm)) hAB hAC hBC hcov⟩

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
  have hV : IsVertexPartition T {A, B, C} := (mem_filter.1 hP).2
  have hdAB : Disjoint A B := hV.pairwiseDisjoint A (by simp) B (by simp) hAB
  have hdAC : Disjoint A C := hV.pairwiseDisjoint A (by simp) C (by simp) hAC
  have hdBC : Disjoint B C := hV.pairwiseDisjoint B (by simp) C (by simp) hBC
  refine ⟨card_filter_isAnchoredAt hdAB hdAC hdBC, External.Mirarab2014.two_mul_F _ _ _,
    fun T' hT' s hs => IsAnchoredAtVertex.displays (mem_filter.1 hT').2
      ⟨A, by simp, B, by simp, C, by simp, hAB, hAC, hBC, hs⟩⟩

/-! ### Equation (1) -/

/-- `QI(C)` of Eq. (1): `∑_{(a,b,c) ∈ G₃} F(C_{1a}, C_{2b}, C_{3c})`, over the permutations of
`{1, 2, 3}`, for a `3 × 3` matrix `C` of natural numbers. -/
def QI1 (C : Fin 3 → Fin 3 → ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin 3), F (C 0 (σ 0)) (C 1 (σ 1)) (C 2 (σ 2))

/-- The six permutations of `{1, 2, 3}`. -/
theorem univ_perm_fin_three :
    (univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, finRotate 3, (finRotate 3).symm, Equiv.swap 0 2} := by
  decide

/-- `QI(C)` as the sum of its six terms. -/
theorem QI1_eq (C : Fin 3 → Fin 3 → ℕ) :
    QI1 C = F (C 0 0) (C 1 1) (C 2 2) + F (C 0 0) (C 1 2) (C 2 1) + F (C 0 1) (C 1 0) (C 2 2) +
      F (C 0 1) (C 1 2) (C 2 0) + F (C 0 2) (C 1 0) (C 2 1) + F (C 0 2) (C 1 1) (C 2 0) := by
  unfold QI1
  rw [univ_perm_fin_three]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only [Equiv.Perm.one_apply,
    show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide,
    show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide,
    show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide,
    show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide,
    show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide,
    show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide,
    show (finRotate 3) 0 = 1 by decide,
    show (finRotate 3) 1 = 2 by decide,
    show (finRotate 3) 2 = 0 by decide,
    show ((finRotate 3).symm) 0 = 2 by decide,
    show ((finRotate 3).symm) 1 = 0 by decide,
    show ((finRotate 3).symm) 2 = 1 by decide,
    show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide,
    show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide,
    show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide]
  ring

/-- The matrix `C_ij = |A_i ∩ B_j|` of two tripartitions `T = A₁|A₂|A₃` and `T' = B₁|B₂|B₃`. -/
def interMatrix (A B : Fin 3 → Finset X) : Fin 3 → Fin 3 → ℕ := fun i j => #(A i ∩ B j)

omit [Fintype X] in
/-- **Equation (1)** (`eq1`, Section 2). For `T = A₁|A₂|A₃` and `T' = B₁|B₂|B₃`,
`QI(T, T') = ∑_{(a,b,c) ∈ G₃} F(C_{1a}, C_{2b}, C_{3c})` with `C_ij = |A_i ∩ B_j|`: the six terms of
ASTRAL-I's supplement. -/
theorem eq1 (A₁ A₂ A₃ B₁ B₂ B₃ : Finset X) :
    QI1 (interMatrix ![A₁, A₂, A₃] ![B₁, B₂, B₃]) = QI A₁ A₂ A₃ B₁ B₂ B₃ := by
  rw [QI1_eq]
  simp only [interMatrix, QI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- `QI(C)` is symmetric under transposing `C`: `F` is symmetric in its arguments. -/
theorem QI1_transpose (C : Fin 3 → Fin 3 → ℕ) : QI1 (fun i j => C j i) = QI1 C := by
  rw [QI1_eq, QI1_eq]
  simp only [F]
  ring

/-- **`F` in closed form** (`F`, Section 2: "`F(a, b, c) = C(a,2) b c + a C(b,2) c + a b C(c,2) =
abc(a + b + c - 3)/2`"). -/
theorem F_closed_form (a b c : ℕ) :
    F a b c = a.choose 2 * b * c + a * b.choose 2 * c + a * b * c.choose 2 ∧
      2 * F a b c = a * b * c * (a + b + c - 3) :=
  ⟨rfl, External.Mirarab2014.two_mul_F a b c⟩

/-- **What Eq. (1) counts** (`eq1:count`). For three pairwise disjoint sets `T = (A₁|A₂|A₃)` and a
tripartition `T' = (B₁|B₂|B₃)` of the taxa, `QI(T, T')` is the number of quartet trees associated
with both with the same cherry inside a part of each. -/
theorem eq1_count {A₁ A₂ A₃ B₁ B₂ B₃ : Finset X} (hA₁₂ : Disjoint A₁ A₂) (hA₁₃ : Disjoint A₁ A₃)
    (hA₂₃ : Disjoint A₂ A₃) (hB₁₂ : Disjoint B₁ B₂) (hB₁₃ : Disjoint B₁ B₃) (hB₂₃ : Disjoint B₂ B₃)
    (hB : B₁ ∪ B₂ ∪ B₃ = univ) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hB₃ : B₃.Nonempty) :
    QI1 (interMatrix ![A₁, A₂, A₃] ![B₁, B₂, B₃]) =
      #(univ.filter fun s : QuartetTree X =>
        ∃ Q, IsAnchoredWith A₁ A₂ A₃ Q s ∧ IsAnchoredWith B₁ B₂ B₃ Q s) := by
  rw [eq1]
  exact External.Mirarab2014.qi_eq_card hA₁₂ hA₁₃ hA₂₃ hB₁₂ hB₁₃ hB₂₃ hB hB₁ hB₂ hB₃

/-- **Eq. (1) is not the number of quartet trees shared by two tripartitions** (`eq1:shared`;
Section 2 describes Eq. (1) as "the number of quartets shared by `T` and `T'`"). The tree `ab|cd`
has the nodes `T = ({a, b}|{c}|{d})` and `T' = ({a}|{b}|{c, d})`, and both define its quartet tree
`ab|cd`, but Eq. (1) gives `0`. -/
theorem eq1_not_shared :
    QI1 (interMatrix ![({0, 1} : Finset (Fin 4)), {2}, {3}] ![{0}, {1}, {2, 3}]) = 0 ∧
      ∃ s : QuartetTree (Fin 4), IsAnchoredAt {0, 1} {2} {3} s ∧ IsAnchoredAt {0} {1} {2, 3} s := by
  rw [eq1]
  exact External.Mirarab2014.qi_ne_card_anchoredAt_both

/-! ### Equation (2) -/

/-- `w(T)` of Eq. (2) for a tripartition `T = (A₁|A₂|A₃)`: `∑_{g ∈ G} ∑_{T' ∈ N(g)} QI(T, T')`, with
`QI(T, T')` at a node `T'` of a gene tree summed over the numberings of its parts
(`Astral.qiNode`), Eq. (1) at a node with three parts. -/
def w2 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (A₁ A₂ A₃ : Finset X) : ℕ :=
  ∑ i, ∑ P ∈ vertices (𝒯 i), qiNode A₁ A₂ A₃ P

omit [Fintype X] in
/-- At a node with three parts, the sum over the numberings of its parts is Eq. (1), whatever the
numbering. -/
theorem qiNode_eq_QI1 (A₁ A₂ A₃ : Finset X) {B₁ B₂ B₃ : Finset X} (h₁₂ : B₁ ≠ B₂) (h₁₃ : B₁ ≠ B₃)
    (h₂₃ : B₂ ≠ B₃) :
    qiNode A₁ A₂ A₃ {B₁, B₂, B₃} = QI1 (interMatrix ![A₁, A₂, A₃] ![B₁, B₂, B₃]) := by
  rw [eq1, qiNode_eq_QI A₁ A₂ A₃ h₁₂ h₁₃ h₂₃]

/-- **Equation (2)** (`eq2`, Section 2). For binary gene trees and three pairwise disjoint sets of
taxa `T = (A₁|A₂|A₃)`, `w(T) = ∑_{g ∈ G} ∑_{T' ∈ N(g)} QI(T, T')` is the total weight of the quartet
trees associated with `T`, each counted as many times as the gene trees induce it. -/
theorem eq2 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ = w2 𝒯 A₁ A₂ A₃ := by
  rw [External.Mirarab2014.supp_W 𝒯 h𝒯 h₁₂ h₁₃ h₂₃, w2]
  push_cast
  rfl

end AstralII
