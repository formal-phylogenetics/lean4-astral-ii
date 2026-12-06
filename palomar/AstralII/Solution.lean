module

public import AstralII.Defs
public import AstralII.Bridge

/-! # ASTRAL-II (Mirarab, Warnow 2015): the proofs of the statements of record

Restates each theorem of `AstralII.Challenge` word for word, in the namespace
`AstralIIChallenge`, and proves it from the library, through the agreement of the Challenge's
definitions with those of the library (`AstralII.Bridge`). It is the entry point of the library.
-/

@[expose] public noncomputable section

universe u

namespace AstralIIChallenge

open Finset MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 1** (Mirarab, Warnow 2015, Section 2). Under the multispecies coalescent on a species
tree whose unrooted tree is binary, ASTRAL run with sets of bipartitions `𝒳` that contain the
bipartitions of the input gene trees is statistically consistent. -/
theorem theorem1 {σ : SpeciesTree X} (hσ : IsBinaryTree (unroot σ.clusters)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) (𝒳 : ℕ → Ω → Finset (Finset (Finset X)))
    (h𝒳 : ∀ᵐ ω ∂P, ∀ k, ∀ b ∈ 𝒳 k ω, IsBipartition b)
    (h₀ : ∀ k ω, defaultBipartitions (geneTrees G k ω) ⊆ 𝒳 k ω) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (𝒳 k ω) (unroot σ.clusters)}) atTop
      (𝓝 1) := by
  have h := AstralII.theorem1 (σ := σ.toRoot) ((isBinaryTree_iff _).1 hσ)
    ((isMSCSample_iff σ P G).1 hG) 𝒳 h𝒳 h₀
  refine Filter.Tendsto.congr (fun k => ?_) h
  congr 1
  ext ω
  exact (returns_iff _ _ _).symm

/-- **Algorithm 1** (Mirarab, Warnow 2015, Section 3.1). For rooted gene trees whose leaves are the
taxa, each once, and pairwise disjoint parts, `WEIGHT` summed over the gene trees is the weight of
the tripartition. -/
theorem alg1_sum {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ)
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    (∑ i, weight (G i) A₁ A₂ A₃ : ℝ) =
      tripartitionWeight (geneWeight fun i => unroot (G i).clusters) A₁ A₂ A₃ := by
  have h := AstralII.alg1_sum_weight (fun i => (G i).toLib)
    (fun i => by rw [GeneTree.leaves_toLib, GeneTree.leafSet_toLib]; exact hG i) h₁₂ h₁₃ h₂₃
  simp only [GeneTree.clusters_toLib] at h
  rw [tripartitionWeight_eq, geneWeight_eq]
  simp only [weight_eq]
  exact h

/-- **Theorem 2** (Mirarab, Warnow 2015, Section 3.1). For `k ≥ 1` rooted gene trees whose leaves
are the `n` taxa, each once, ASTRAL-II takes at most `24 n k |𝒳|²` operations. -/
theorem theorem2 {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) (hk : 1 ≤ k)
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralIIOperations G (sides 𝒳) ≤ 24 * Fintype.card X * k * #𝒳 ^ 2 := by
  rw [astralIIOperations_eq]
  exact AstralII.theorem2 _
    (fun i => by rw [GeneTree.leaves_toLib, GeneTree.leafSet_toLib]; exact hG i) hk h𝒳

/-- **Multifurcating gene trees** (Mirarab, Warnow 2015, Section 3.3). For unrooted gene trees,
binary or not, and pairwise disjoint parts, the weight of the tripartition is the sum of Eq. (3)
over the nodes of the gene trees. -/
theorem poly_intact {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, ∑ P ∈ vertices (𝒯 i), (qiNode A₁ A₂ A₃ P : ℝ) := by
  rw [tripartitionWeight_eq, geneWeight_eq]
  simp only [vertices_eq, qiNode_eq]
  exact AstralII.poly_intact 𝒯 h𝒯 h₁₂ h₁₃ h₂₃

/-- **Theorem 3** (Mirarab, Warnow 2015, Section 3.4). Under the multispecies coalescent on a species
tree whose unrooted tree is binary, ASTRAL-II is statistically consistent, whatever its heuristics
add to `X`, with any similarity matrices. -/
theorem theorem3 {σ : SpeciesTree X} (hσ : IsBinaryTree (unroot σ.clusters)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) (S : ℕ → Ω → X → X → ℝ) (𝒳 : ℕ → Ω → Finset (Finset (Finset X)))
    (h𝒳 : ∀ k ω, IsSearchSpace (geneTrees G k ω) (S k ω) (𝒳 k ω)) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (𝒳 k ω) (unroot σ.clusters)}) atTop
      (𝓝 1) := by
  have h := AstralII.theorem3 (σ := σ.toRoot) ((isBinaryTree_iff _).1 hσ)
    ((isMSCSample_iff σ P G).1 hG) S 𝒳 fun k ω => (isSearchSpace_iff _ _ _).1 (h𝒳 k ω)
  refine Filter.Tendsto.congr (fun k => ?_) h
  congr 1
  ext ω
  exact (returns_iff _ _ _).symm

/-- A compared theorem: for every species tree, some probability space carries a sample of
independent gene trees from the multispecies coalescent on it, so that Theorems 1 and 3 are not
vacuous. -/
theorem exists_isMSCSample {X : Type u} [Fintype X] [DecidableEq X] (σ : SpeciesTree X) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : ℕ → Ω → Finset (Finset X)), IsMSCSample σ P G := by
  obtain ⟨Ω, mΩ, P, hP, G, hG⟩ := Astral.exists_isMSCSample σ.toRoot
  exact ⟨Ω, mΩ, P, hP, G, (isMSCSample_iff σ P G).2 hG⟩

/-- A compared theorem: Algorithm 1 on the gene tree `((a,b),(c,d))` and the tripartition
`({a, b}|{c}|{d})`, with `a, b, c, d = 0, 1, 2, 3`, gives `1`: the tripartition has one quartet tree,
`ab|cd`, which the gene tree induces. -/
theorem weight_example :
    weight (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3)) : GeneTree (Fin 4))
      {0, 1} {2} {3} = 1 := by
  decide

/-- A compared theorem: the example of Table S3, `pectinate(a, d, e, c, b) = (a, (d, (e, (c, b))))`. -/
theorem pectinate_example {Y : Type*} (a b c d e : Y) :
    pectinate a [d, e, c, b] =
      .node (.leaf a) (.node (.leaf d) (.node (.leaf e) (.node (.leaf c) (.leaf b)))) := by
  rfl

end AstralIIChallenge
