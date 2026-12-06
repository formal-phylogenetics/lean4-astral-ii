module

public import Astral.Approach.Theorem2
public import Astral.Approach.RunningTime
public import AstralII.External.Allman2011.FourTaxa

/-!
# Mirarab et al. 2014: the recursion, Theorems 1 and 2

The results of ASTRAL (Mirarab et al., Bioinformatics 30(17) 2014, i541-i548, Section 2 and
Supplement, Section 1) on its dynamic program, its running time and its statistical consistency
that ASTRAL-II's proofs use, in that paper's terms: the results on the dynamic program and the
running time are proved from lean4-astral's theorems, and those on consistency by its argument
(below). Each carries the label of its row in lean4-astral's routes file, prefixed with `astral:`.

* `astralValue_eq_sup_nodeCount`: what the recursion computes (`astral:C-meaning`).
* `final_score`: the total support of a rooted binary tree is twice its score
  (`astral:final-score`).
* `theorem1`: ASTRAL solves MQSST (`astral:thm1`).
* `supp_theorem1`, `theorem1_time`: ASTRAL's operation counts (`astral:supp:thm1`,
  `astral:thm1:time`).
* `quartet_prob_lt`: the quartet trees of the species tree are the most probable
  (`astral:thm2:quartet`), for every species tree.
* `unique_max`, `gene_tree_eq`: the two steps of the proof of Theorem 2 (`astral:thm2:unique`,
  `astral:thm2:gene-tree`), for every species tree whose unrooted tree is binary.
* `theorem2_default`: Theorem 2 in default mode (`astral:thm2`), for the same species trees.

lean4-astral proves Theorem 2 and its two steps for a binary rooted species tree. ASTRAL-II's
Theorem 1 needs them for every species tree whose unrooted tree is binary, rooted binary or with
three children at its root. They are proved here by ASTRAL-I's argument, from lean4-astral's lemmas,
with two changes of source:

* the four-taxon comparison: a species tree whose root has three children may restrict to four
  taxa as the nonbinary tree `((a,b),c,d)`, to which lean4-astral's form of Degnan's statement
  (`External.Degnan2013.unrootedDist_lt_matching`, for binary species trees) does not apply. The
  probabilities `1 - (2/3) e^{-t}` and `(1/3) e^{-t}` of the unrooted gene trees
  hold for every species tree on four taxa whose unrooted tree is resolved, binary as a rooted tree
  or not (`External.Allman2011.four_taxon_probs`), and give the comparison as lean4-astral's proof of
  Degnan's statement does (`External.Mirarab2014.quartet_prob_lt`);
* the matching gene tree: a binary rooting of the unrooted species tree is a binary rooted gene tree,
  and every binary rooted gene tree has positive probability under the multispecies coalescent
  (`Phylogenetics.geneTreeDist_pos`), where lean4-astral uses the species tree itself as the gene
  tree (`Astral.pos_prob_matching`).
-/

@[expose] public noncomputable section

namespace External.Mirarab2014

open Finset Phylogenetics Phylogenetics.TreeMetric Astral MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **What the recursion computes** (`astral:C-meaning`, Mirarab et al. 2014, Section 2). If `A`
has a rooted binary tree with clusters in `X*`, then `C(A)` is the largest total support
`∑_q m(q, T_A) · weight(q)` of such a tree, and a tree that backtracking produces attains it. -/
theorem astralValue_eq_sup_nodeCount (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X))
    {A : Finset X} (h : ∃ R, IsBinaryClusterTree 𝒞 A R) :
    (∃ R, IsBinaryClusterTree 𝒞 A R ∧
        astralValue w 𝒞 A = ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ)) ∧
      ∀ R, IsBinaryClusterTree 𝒞 A R →
        ((∑ s, (nodeCount R s : ℝ) * w s : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 A :=
  Astral.astralValue_eq_sup_nodeCount w 𝒞 h

/-- **The final score** (`astral:final-score`, Mirarab et al. 2014, Section 2). A rooted binary
tree on all the species has total support twice its score, and the value `C(S)` of the recursion is
twice the score of a tree that backtracking produces. -/
theorem final_score (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) :
    (∀ R, IsBinaryClusterTree 𝒞 univ R →
      ∑ s, (nodeCount R s : ℝ) * w s = 2 * quartetSupport w (unroot R)) ∧
    ∀ R, IsTraceback w 𝒞 univ R →
      astralValue w 𝒞 univ = ((2 * quartetSupport w (unroot R) : ℝ) : WithBot ℝ) :=
  Astral.final_score w 𝒞

/-- **Theorem 1** (`astral:thm1`, Mirarab et al. 2014, Section 2). If some binary tree draws its
bipartitions from `𝒳`, ASTRAL returns a tree, and every tree it can return is an optimal solution of
MQSST. -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) (hfeas : ∃ T, IsBinaryTree T ∧ DrawsFrom T 𝒳) :
    (∃ T, IsAstralOutput 𝒯 𝒳 T) ∧ ∀ T, IsAstralOutput 𝒯 𝒳 T → IsMQSSTOptimal 𝒯 𝒳 T :=
  Astral.theorem1 𝒯 h𝒳 hfeas

/-- **Theorem 1 of the supplement** (`astral:supp:thm1`, Mirarab et al. 2014, Supplement,
Section 1). With `x` bipartitions in `𝒳`, `k ≥ 1` binary gene trees and `n` species: step 1 takes
at most `6nx²` operations and yields at most `6x²` allowed tripartitions, the gene trees have at most
`kn` nodes, step 3 takes at most `6x²` operations, and the total is at most `18 n² k x²`. -/
theorem supp_theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    tripartitionOperations (sides 𝒳) ≤ 6 * Fintype.card X * #𝒳 ^ 2 ∧
      #(allowedTripartitions (sides 𝒳)) ≤ 6 * #𝒳 ^ 2 ∧
      ∑ i, #(vertices (𝒯 i)) ≤ k * Fintype.card X ∧
      recursionOperations (sides 𝒳) ≤ 6 * #𝒳 ^ 2 ∧
      astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * k * #𝒳 ^ 2 :=
  Astral.supp_theorem1 𝒯 h𝒯 hk h𝒳

/-- **Theorem 1, its running time** (`astral:thm1:time`, Mirarab et al. 2014, Section 2). ASTRAL
runs in `O(n²x²k)` time: at most `18 n² x² k` operations, for `k ≥ 1` binary gene trees. -/
theorem theorem1_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * #𝒳 ^ 2 * k :=
  Astral.theorem1_time 𝒯 h𝒯 hk h𝒳

/-! ### The two steps of Theorem 2, for a species tree whose unrooted tree is binary -/

/-- On four taxa, a family of sides closed under complement displays the quartet tree with the
cherry `C` exactly when it contains `C`. -/
theorem displays_iff_mem_of_card_four {Y : Type*} [Fintype Y] [DecidableEq Y]
    (hY : Fintype.card Y = 4) {T : Finset (Finset Y)} (hT : ∀ D, D ∈ T ↔ Dᶜ ∈ T)
    (y : QuartetTree Y) {C : Finset Y} (hC : C ∈ y.val) : Displays T y ↔ C ∈ T := by
  have htaxa : y.taxa = univ := eq_univ_of_card _ (by rw [y.card_taxa, hY])
  have hval : y.val = {C, Cᶜ} := by rw [y.eq_pair_of_mem hC, htaxa, ← compl_eq_univ_sdiff]
  constructor
  · rintro ⟨D, hD, hDy⟩
    rw [htaxa, inter_univ, hval, mem_insert, mem_singleton] at hDy
    rcases hDy with rfl | rfl
    · exact hD
    · exact (hT C).2 hD
  · intro h
    exact ⟨C, h, by rw [htaxa, inter_univ, hval]; exact mem_insert_self _ _⟩

/-- **The quartet trees of the species tree are the most probable** (`astral:thm2:quartet`, Mirarab et
al. 2014, proof of Theorem 2), for every species tree. Each
quartet tree induced by the unrooted species tree has higher probability, as a quartet tree of a gene
tree, than either of its two alternatives. The argument of lean4-astral's `Astral.quartet_prob_lt`:
restrict the species tree to the four species (Lemma 5 of Allman, Degnan, Rhodes 2011, through
`Astral.sum_displays_eq_restrict`) and compare the four-taxon probabilities `1 - (2/3) e^{-t}` and
`(1/3) e^{-t}`, with `t > 0`; these hold for the restricted tree, whose unrooted tree resolves the
quartet, whether it is binary as a rooted tree or not (`External.Allman2011.four_taxon_probs`). -/
theorem quartet_prob_lt {σ : SpeciesTree X} {s r : QuartetTree X}
    (hs : Displays (unroot σ.clusters) s) (hr : r ∈ s.alternatives) :
    displayCF (σ.rootedDist id) unroot r < displayCF (σ.rootedDist id) unroot s := by
  set S := s.taxa with hSdef
  have hS4 : #S = 4 := s.card_taxa
  have hSne : S.Nonempty := card_pos.1 (by omega)
  have hrS : r.taxa = S := (QuartetTree.mem_alternatives.1 hr).1
  have hrs : r ≠ s := (QuartetTree.mem_alternatives.1 hr).2
  obtain ⟨P, Q, hsv, -, -, -, -⟩ := s.exists_eq_pair
  have hP : P ∈ s.val := by rw [hsv]; simp
  obtain ⟨Pr, Qr, hrv, -, -, -, -⟩ := r.exists_eq_pair
  have hPr : Pr ∈ r.val := by rw [hrv]; simp
  have hY : Fintype.card S = 4 := by rw [Fintype.card_coe, hS4]
  have hcomp : ∀ D : Finset S, D ∈ unroot (σ.restrict S hSne).clusters ↔
      Dᶜ ∈ unroot (σ.restrict S hSne).clusters := fun _ => compl_mem_unroot.symm
  have hAs : P.subtype (· ∈ S) ∈ (toSubtype S hS4 P (s.subset_taxa hP) (s.card_of_mem hP)).val := by
    simp [toSubtype]
  have hBr : Pr.subtype (· ∈ S) ∈
      (toSubtype S hS4 Pr (hrS ▸ r.subset_taxa hPr) (r.card_of_mem hPr)).val := by
    simp [toSubtype]
  have hA2 : #(P.subtype (· ∈ S)) = 2 := by
    rw [card_subtype, filter_mem_eq_inter, inter_eq_left.2 (s.subset_taxa hP), s.card_of_mem hP]
  have hB2 : #(Pr.subtype (· ∈ S)) = 2 := by
    rw [card_subtype, filter_mem_eq_inter, inter_eq_left.2 (hrS ▸ r.subset_taxa hPr),
      r.card_of_mem hPr]
  -- the cherry of `s` is a side of a split of the species tree restricted to `S`
  have hA : P.subtype (· ∈ S) ∈ unroot (σ.restrict S hSne).clusters := by
    refine (displays_iff_mem_of_card_four hY hcomp _ hAs).1 ?_
    rw [SpeciesTree.restrict_unroot]
    exact (displays_restrictSplits_iff hS4 _ rfl hP).2 hs
  -- the cherry of `r` is not: otherwise the species tree would display `r` too
  have hB : Pr.subtype (· ∈ S) ∉ unroot (σ.restrict S hSne).clusters := by
    intro hB
    have hd := (displays_iff_mem_of_card_four hY hcomp _ hBr).2 hB
    rw [SpeciesTree.restrict_unroot] at hd
    have hdr := (displays_restrictSplits_iff hS4 _ hrS hPr).1 hd
    exact hrs (IsUnrootedTree.displays_unique ⟨σ.clusters, σ.isHierarchy, rfl⟩ hdr hs
      (by rw [hrS]))
  have hBA : Pr.subtype (· ∈ S) ≠ P.subtype (· ∈ S) := fun e => hB (e ▸ hA)
  have hBA' : Pr.subtype (· ∈ S) ≠ (P.subtype (· ∈ S))ᶜ := fun e => hB (e ▸ (hcomp _).1 hA)
  obtain ⟨hps, hpr⟩ := External.Allman2011.four_taxon_probs hY _ hA hA2
  have hr_eq : displayCF (σ.rootedDist id) unroot r = (σ.restrict S hSne).unrootedDist id
      (treeOfClusters {Pr.subtype (· ∈ S)}) := by
    rw [displayCF_eq_sum, sum_displays_eq_restrict σ hS4 hSne hrS hPr, four_sum_displays hY _ _ hBr]
  have hs_eq : displayCF (σ.rootedDist id) unroot s = (σ.restrict S hSne).unrootedDist id
      (treeOfClusters {P.subtype (· ∈ S)}) := by
    rw [displayCF_eq_sum, sum_displays_eq_restrict σ hS4 hSne rfl hP, four_sum_displays hY _ _ hAs]
  rw [hr_eq, hs_eq, hpr _ hB2 hBA hBA', hps]
  have ht := _root_.Allman2011.four_unrootedLength_pos _ hA
  have he : Real.exp (-(σ.restrict S hSne).unrootedLength (P.subtype (· ∈ S))) < 1 :=
    Real.exp_lt_one_iff.2 (by linarith)
  linarith

/-- **The quartet trees of the species tree are the most frequent**, for every species tree (the
argument of lean4-astral's `Astral.ae_eventually_margin`). Almost surely, for all large `k`, each
quartet tree of the unrooted species tree is displayed by more of the first `k` gene trees than either
of its alternatives. -/
theorem ae_eventually_margin {σ : SpeciesTree X} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ s r : QuartetTree X, Displays (unroot σ.clusters) s →
      r ∈ s.alternatives → geneWeight (geneTrees G k ω) r < geneWeight (geneTrees G k ω) s := by
  have hall : ∀ᵐ ω ∂P, ∀ q : QuartetTree X, Tendsto (fun k : ℕ =>
      (#((range k).filter fun i => Displays (unroot (G i ω)) q) : ℝ) / k) atTop
        (𝓝 (displayCF (σ.rootedDist id) unroot q)) :=
    ae_all_iff.2 fun q => ae_tendsto_freq hG (fun g => Displays (unroot g) q)
  filter_upwards [hall] with ω hω
  refine eventually_all.2 fun s => eventually_all.2 fun r => ?_
  by_cases hs : Displays (unroot σ.clusters) s
  · by_cases hr : r ∈ s.alternatives
    · have hlt := External.Mirarab2014.quartet_prob_lt hs hr
      have hev := ((hω s).sub (hω r)).eventually (lt_mem_nhds (sub_pos.2 hlt))
      filter_upwards [hev, eventually_gt_atTop 0] with k hk hk0
      intro _ _
      rw [geneWeight_geneTrees, geneWeight_geneTrees]
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
      rw [sub_pos, div_lt_div_iff_of_pos_right hkpos] at hk
      exact hk
    · exact Eventually.of_forall fun _ _ h => absurd h hr
  · exact Eventually.of_forall fun _ h => absurd h hs

/-- The unrooted topology of the species tree has positive probability as a gene tree, when it is
binary: a binary rooting of it is a binary rooted gene tree, which has positive probability under the
multispecies coalescent (`Phylogenetics.geneTreeDist_pos`). -/
theorem pos_prob_matching {σ : SpeciesTree X} (hσ : IsBinaryTree (unroot σ.clusters)) :
    0 < ∑ g, if unroot g = unroot σ.clusters then σ.rootedDist id g else 0 := by
  have hne : Nonempty X := by
    obtain ⟨x, -⟩ := σ.nonempty_of_mem univ σ.univ_mem
    exact ⟨x⟩
  have hnn : ∀ g, 0 ≤ (if unroot g = unroot σ.clusters then σ.rootedDist id g else 0) := fun g => by
    split_ifs
    · exact _root_.Allman2011.rootedDist_nonneg σ id g
    · exact le_rfl
  obtain ⟨H, hH, hHu⟩ := isBinaryTree_iff.1 hσ
  by_cases hX : 2 ≤ Fintype.card X
  · have hpos : 0 < σ.rootedDist id H := by
      rw [σ.rootedDist_eq_geneTreeDist (le_refl 0)]
      exact geneTreeDist_pos (hierarchyNetwork_isPhylogenetic σ.clusters σ.isHierarchy hX)
        σ.isMetric_hierarchyMetric ⟨le_rfl, zero_le_one⟩ hH
    calc (0 : ℝ) < σ.rootedDist id H := hpos
      _ = if unroot H = unroot σ.clusters then σ.rootedDist id H else 0 := by simp [hHu]
      _ ≤ _ := single_le_sum (fun g _ => hnn g) (mem_univ H)
  · -- one species: every gene tree has the empty unrooted tree
    have hempty : ∀ g, σ.rootedDist id g ≠ 0 → unroot g = unroot σ.clusters := by
      intro g hg
      obtain ⟨hgH, -⟩ := model_rootedDist_support σ id hg
      rw [eq_empty_of_card_lt_two (by omega) ⟨g, hgH, rfl⟩,
        eq_empty_of_card_lt_two (by omega) ⟨σ.clusters, σ.isHierarchy, rfl⟩]
    have : (∑ g, if unroot g = unroot σ.clusters then σ.rootedDist id g else 0) =
        ∑ g, σ.rootedDist id g := by
      refine sum_congr rfl fun g _ => ?_
      by_cases hg : σ.rootedDist id g = 0
      · simp [hg]
      · simp [hempty g hg]
    rw [this, _root_.Allman2011.rootedDist_sum]
    exact one_pos

/-- A gene tree with the unrooted topology of the species tree, almost surely for all large `k`, when
that topology is binary (the argument of lean4-astral's `Astral.ae_eventually_gene_tree`). -/
theorem ae_eventually_gene_tree {σ : SpeciesTree X} (hσ : IsBinaryTree (unroot σ.clusters))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → Ω → Finset (Finset X)} (hG : IsMSCSample σ P G) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ i < k, unroot (G i ω) = unroot σ.clusters := by
  filter_upwards [ae_tendsto_freq hG (fun g => unroot g = unroot σ.clusters)] with ω hω
  filter_upwards [hω.eventually (lt_mem_nhds (External.Mirarab2014.pos_prob_matching hσ))]
    with k hk
  rcases div_pos_iff.1 hk with ⟨h, -⟩ | ⟨h, -⟩
  · obtain ⟨i, hi⟩ := card_pos.1 (by exact_mod_cast h)
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    exact ⟨i, mem_range.1 hi1, hi2⟩
  · exact absurd h (not_lt.2 (Nat.cast_nonneg _))

/-- **The unique maximum** (`astral:thm2:unique`, Mirarab et al. 2014, proof of Theorem 2). For a
species tree whose unrooted tree is binary, with probability tending to one (almost surely, for all
large `k`), the unrooted species tree has a larger score than every other binary tree. The argument of
lean4-astral's `Astral.unique_max`: the margins of the quartet trees of the species tree
(`ae_eventually_margin`) give the unique maximum among binary trees (`Astral.score_lt_of_margin`). -/
theorem unique_max {σ : SpeciesTree X} (hσ : IsBinaryTree (unroot σ.clusters)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    (∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
      score (geneTrees G k ω) T < score (geneTrees G k ω) (unroot σ.clusters)) ∧
    Tendsto (fun k => P {ω | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
      score (geneTrees G k ω) T < score (geneTrees G k ω) (unroot σ.clusters)}) atTop (𝓝 1) := by
  have h : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
      score (geneTrees G k ω) T < score (geneTrees G k ω) (unroot σ.clusters) := by
    filter_upwards [External.Mirarab2014.ae_eventually_margin hG] with ω hω
    filter_upwards [hω] with k hk
    exact fun T hT hne => score_lt_of_margin hσ hk hT hne
  exact ⟨h, tendsto_measure_of_ae_eventually h⟩

/-- **A gene tree with the topology of the species tree** (`astral:thm2:gene-tree`, Mirarab et al.
2014, proof of Theorem 2). For a species tree whose unrooted tree is binary, almost surely, for all
large `k`, one of the first `k` gene trees has the unrooted topology of the species tree, so that the
bipartitions of the gene trees hold all of its bipartitions (the argument of lean4-astral's
`Astral.gene_tree_eq`). -/
theorem gene_tree_eq {σ : SpeciesTree X} (hσ : IsBinaryTree (unroot σ.clusters)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    (∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∃ i < k, unroot (G i ω) = unroot σ.clusters) ∧
    Tendsto (fun k => P {ω | ∃ i < k, unroot (G i ω) = unroot σ.clusters}) atTop (𝓝 1) ∧
      ∀ k ω, (∃ i < k, unroot (G i ω) = unroot σ.clusters) →
        DrawsFrom (unroot σ.clusters) (defaultBipartitions (geneTrees G k ω)) := by
  refine ⟨External.Mirarab2014.ae_eventually_gene_tree hσ hG,
    tendsto_measure_of_ae_eventually (External.Mirarab2014.ae_eventually_gene_tree hσ hG), ?_⟩
  rintro k ω ⟨i, hi, he⟩ A hA
  exact mem_image.2 ⟨A, mem_biUnion.2 ⟨⟨i, hi⟩, mem_univ _, by simp only [geneTrees]; rw [he]; exact hA⟩,
    rfl⟩

/-- **Theorem 2, the default mode** (`astral:thm2`, Mirarab et al. 2014, Section 2). ASTRAL run with
the bipartitions of the input gene trees is a statistically consistent estimator of the unrooted
species tree topology under the multispecies coalescent, for a species tree whose unrooted tree is
binary. The argument of lean4-astral's `Astral.theorem2_default`, from the two steps above. -/
theorem theorem2_default {σ : SpeciesTree X} (hσ : IsBinaryTree (unroot σ.clusters)) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (defaultBipartitions (geneTrees G k ω))
      (unroot σ.clusters)}) atTop (𝓝 1) := by
  refine tendsto_measure_of_ae_eventually ?_
  filter_upwards [(External.Mirarab2014.unique_max hσ hG).1,
    (External.Mirarab2014.gene_tree_eq hσ hG).1, ae_isBinaryHierarchy hG] with ω hω hω' hH
  filter_upwards [hω, hω'] with k hk hk'
  have hU : ∀ i : Fin k, IsUnrootedTree (geneTrees G k ω i) := fun i => ⟨G i ω, (hH i).1, rfl⟩
  have hdraw := (External.Mirarab2014.gene_tree_eq hσ hG).2.2 k ω hk'
  obtain ⟨hex, hopt⟩ := Astral.theorem1 (geneTrees G k ω)
    (isBipartition_of_mem_defaultBipartitions hU) ⟨_, hσ, hdraw⟩
  refine ⟨hex, fun T hT => ?_⟩
  by_contra hne'
  have hO := hopt T hT
  have hlt := hk T hO.isBinaryTree hne'
  have hle := hO.le _ hσ hdraw
  linarith

end External.Mirarab2014
