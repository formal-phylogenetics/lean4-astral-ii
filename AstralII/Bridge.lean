module

public import AstralII.Defs
public import AstralII.Method.Consistency
public import AstralII.Method.Polytomies

/-!
# The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `AstralII.Defs`, in the namespace
`AstralIIChallenge`, which import only Mathlib. The library states the paper's results with the
definitions of `Phylogenetics`, of lean4-astral and of its own modules, which have the same text.
This module proves that the two agree, so that the Solution can apply the library's theorems to the
Challenge's statements.

The bridges of the multispecies coalescent, of trees and of ASTRAL's dynamic program are adapted from
`Astral/Bridge.lean` of lean4-astral (commit `c111153`, Apache-2.0), itself adapted from
`Allman2011/Bridge.lean` of lean4-allman2011.

* `SpeciesTree.toRoot`, `forestDist_eq`, `isMSCSample_iff`: the two multispecies coalescents agree.
* `astralValue_eq`, `isTraceback_iff`, `returns_iff`: the two recursions and backtrackings agree.
* `GeneTree.toLib`, `weight_eq`, `astralIIOperations_eq`: rooted gene trees, Algorithm 1 and the
  counts of operations.
* `isGreedyConsensus_iff`, `isUpgmaTree_iff`, `alg3Tree_iff`, `addedTree_iff`,
  `isSearchSpace_iff`: the heuristics of Section 3.2.
-/

@[expose] public noncomputable section

namespace AstralIIChallenge

open Finset MeasureTheory
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

/-! ### The multispecies coalescent -/

theorem childClusters_eq (H : Finset (Finset X)) (A : Finset X) :
    childClusters H A = Phylogenetics.childClusters H A := rfl

theorem unroot_eq (G : Finset (Finset L)) : unroot G = Phylogenetics.unroot G := rfl

/-- The multispecies coalescent of the Challenge is that of `Phylogenetics`. -/
theorem forestDist_eq (H : Finset (Finset X)) (len : Finset X → ℝ) (s : L → X) (A : Finset X)
    (G : Finset (Finset L)) : forestDist H len s A G = Phylogenetics.forestDist H len s A G := by
  induction h : #A using Nat.strong_induction_on generalizing A G with
  | _ n ih =>
    rw [forestDist, Phylogenetics.forestDist]
    refine sum_congr rfl fun f _ => ?_
    congr 1
    refine prod_congr rfl fun B _ => ih #B.1 ?_ B.1 (f B) rfl
    exact h ▸ card_lt_card (mem_filter.1 B.2).2.1

namespace SpeciesTree

/-- The species tree of `Phylogenetics` with the same clusters and lengths. -/
def toRoot (σ : SpeciesTree X) : Phylogenetics.SpeciesTree X where
  clusters := σ.clusters
  univ_mem := σ.univ_mem
  singleton_mem := σ.singleton_mem
  nonempty_of_mem := σ.nonempty_of_mem
  laminar := σ.laminar
  length := σ.length
  length_pos := σ.length_pos

@[simp] theorem toRoot_clusters (σ : SpeciesTree X) : σ.toRoot.clusters = σ.clusters := rfl

@[simp] theorem toRoot_length (σ : SpeciesTree X) : σ.toRoot.length = σ.length := rfl

theorem isBinary_toRoot (σ : SpeciesTree X) : σ.toRoot.IsBinary ↔ σ.IsBinary := Iff.rfl

theorem rootedDist_toRoot (σ : SpeciesTree X) (s : L → X) :
    σ.toRoot.rootedDist s = σ.rootedDist s :=
  funext fun G => (forestDist_eq σ.clusters σ.length s univ G).symm

end SpeciesTree

theorem isMSCSample_iff (σ : SpeciesTree X) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : ℕ → Ω → Finset (Finset X)) : IsMSCSample σ P G ↔ Astral.IsMSCSample σ.toRoot P G := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i g => by rw [h3, σ.rootedDist_toRoot]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i g => by rw [h3, σ.rootedDist_toRoot]⟩

theorem geneTrees_eq {Ω : Type*} (G : ℕ → Ω → Finset (Finset X)) (k : ℕ) (ω : Ω) :
    geneTrees G k ω = Astral.geneTrees G k ω := rfl

/-! ### Trees, quartet trees and MQSST -/

omit [DecidableEq X] in
theorem isHierarchy_iff (H : Finset (Finset X)) : IsHierarchy H ↔ Phylogenetics.IsHierarchy H :=
  Iff.rfl

theorem isBinaryTree_iff (T : Finset (Finset X)) : IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T :=
  Iff.rfl

omit [Fintype X] in
theorem quartetTree_eq : QuartetTree X = Phylogenetics.QuartetTree X := rfl

omit [Fintype X] in
theorem displays_iff (T : Finset (Finset X)) (s : QuartetTree X) :
    Displays T s ↔ Phylogenetics.Displays T s := Iff.rfl

omit [Fintype X] in
theorem geneWeight_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) :
    geneWeight 𝒯 = Astral.geneWeight 𝒯 := rfl

theorem isBipartition_iff (b : Finset (Finset X)) : IsBipartition b ↔ Astral.IsBipartition b :=
  Iff.rfl

omit [Fintype X] in
theorem sides_eq (𝒳 : Finset (Finset (Finset X))) : sides 𝒳 = Astral.sides 𝒳 := rfl

theorem defaultBipartitions_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) :
    defaultBipartitions 𝒯 = Astral.defaultBipartitions 𝒯 := rfl

/-! ### The dynamic program -/

theorem tripartitionWeight_eq (w : QuartetTree X → ℝ) (A B C : Finset X) :
    tripartitionWeight w A B C = Phylogenetics.tripartitionWeight w A B C := by
  unfold tripartitionWeight Phylogenetics.tripartitionWeight
  congr 1

omit [Fintype X] in
theorem astralSplits_eq (𝒞 : Finset (Finset X)) (C : Finset X) :
    astralSplits 𝒞 C = Phylogenetics.astralSplits 𝒞 C := rfl

/-- The recursion of the Challenge is that of `Phylogenetics`. -/
theorem astralValue_eq (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    astralValue w 𝒞 C = Phylogenetics.astralValue w 𝒞 C := by
  induction h : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h1 : C.card = 1
    · rw [astralValue, ite_eq_left h1, Phylogenetics.astralValue_of_card_eq_one w 𝒞 h1]
    · rw [astralValue, ite_eq_right h1, Phylogenetics.astralValue_of_card_ne_one w 𝒞 h1,
        ← Finset.sup_attach (Phylogenetics.astralSplits 𝒞 C) (fun A =>
          Phylogenetics.astralValue w 𝒞 A + Phylogenetics.astralValue w 𝒞 (C \ A) +
            ((Phylogenetics.tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ))]
      refine Finset.sup_congr rfl fun A _ => ?_
      have hA' := (mem_filter.1 A.2)
      rw [ih #A.1 (h ▸ card_lt_card hA'.2.2.1) A.1 rfl,
        ih #(C \ A.1) (h ▸ card_lt_card (sdiff_ssubset hA'.2.2.1.subset hA'.2.1)) _ rfl,
        tripartitionWeight_eq]

theorem optimalSplits_eq (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) :
    optimalSplits w 𝒞 C = Phylogenetics.optimalSplits w 𝒞 C := by
  unfold optimalSplits Phylogenetics.optimalSplits
  refine filter_congr fun A _ => ?_
  rw [astralValue_eq, astralValue_eq, astralValue_eq, tripartitionWeight_eq]

/-- Backtracking in the Challenge is backtracking in `Phylogenetics`. -/
theorem isTraceback_iff (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X)
    (R : Finset (Finset X)) : IsTraceback w 𝒞 C R ↔ Phylogenetics.IsTraceback w 𝒞 C R := by
  constructor
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA _ _ ih₁ ih₂ => exact .node (optimalSplits_eq w 𝒞 _ ▸ hA) ih₁ ih₂
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA _ _ ih₁ ih₂ => exact .node ((optimalSplits_eq w 𝒞 _).symm ▸ hA) ih₁ ih₂

theorem isAstralOutput_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X))
    (𝒳 : Finset (Finset (Finset X))) (T : Finset (Finset X)) :
    IsAstralOutput 𝒯 𝒳 T ↔ Astral.IsAstralOutput 𝒯 𝒳 T := by
  unfold IsAstralOutput Astral.IsAstralOutput
  exact exists_congr fun R => and_congr_left fun _ => isTraceback_iff _ _ _ _

theorem returns_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Returns 𝒯 𝒳 T ↔ Astral.Returns 𝒯 𝒳 T := by
  unfold Returns Astral.Returns
  simp only [isAstralOutput_iff]

/-! ### The counts of operations -/

theorem isVertexPartition_iff (T P : Finset (Finset X)) :
    IsVertexPartition T P ↔ Phylogenetics.IsVertexPartition T P := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩

theorem vertices_eq (T : Finset (Finset X)) : vertices T = Astral.vertices T := by
  unfold vertices Astral.vertices
  exact filter_congr fun P _ => isVertexPartition_iff T P

theorem isUnrootedTree_iff (T : Finset (Finset X)) :
    IsUnrootedTree T ↔ Phylogenetics.IsUnrootedTree T := Iff.rfl

theorem allowedTripartitions_eq (𝒞 : Finset (Finset X)) :
    allowedTripartitions 𝒞 = Astral.allowedTripartitions 𝒞 := rfl

theorem tripartitionOperations_eq (𝒞 : Finset (Finset X)) :
    tripartitionOperations 𝒞 = Astral.tripartitionOperations 𝒞 := rfl

theorem recursionOperations_eq (𝒞 : Finset (Finset X)) :
    recursionOperations 𝒞 = Astral.recursionOperations 𝒞 := rfl

/-! ### Equations (1) and (3) -/

theorem F_eq : F = Astral.F := rfl

omit [Fintype X] in
theorem orderings_eq (P : Finset (Finset X)) : orderings P = Astral.orderings P := rfl

omit [Fintype X] in
theorem qiNode_eq (A₁ A₂ A₃ : Finset X) (P : Finset (Finset X)) :
    qiNode A₁ A₂ A₃ P = Astral.qiNode A₁ A₂ A₃ P := rfl

theorem QI1_eq' (C : Fin 3 → Fin 3 → ℕ) : QI1 C = AstralII.QI1 C := rfl

/-! ### Rooted gene trees and Algorithm 1 -/

/-- The gene tree of `Phylogenetics` with the same shape and labels. -/
def GeneTree.toLib {Y : Type*} : GeneTree Y → Phylogenetics.GeneTree Y
  | .leaf x => .leaf x
  | .node l r => .node l.toLib r.toLib

omit [Fintype X] [DecidableEq X] in
theorem GeneTree.leaves_toLib (t : GeneTree X) : t.toLib.leaves = t.leaves := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
    simp only [GeneTree.toLib, Phylogenetics.GeneTree.leaves, GeneTree.leaves, ihl, ihr]

omit [Fintype X] in
theorem GeneTree.leafSet_toLib (t : GeneTree X) : t.toLib.leafSet = t.leafSet := by
  simp only [Phylogenetics.GeneTree.leafSet, GeneTree.leafSet, GeneTree.leaves_toLib]

omit [Fintype X] in
theorem GeneTree.clusters_toLib (t : GeneTree X) : t.toLib.clusters = t.clusters := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
    simp only [GeneTree.toLib, Phylogenetics.GeneTree.clusters, GeneTree.clusters, ihl, ihr,
      GeneTree.leafSet_toLib]

omit [Fintype X] [DecidableEq X] in
theorem postOrder_toLib (t : GeneTree X) : AstralII.postOrder t.toLib = (postOrder t).map GeneTree.toLib := by
  induction t with
  | leaf x => rfl
  | node l r ihl ihr =>
    simp only [GeneTree.toLib, AstralII.postOrder, postOrder, ihl, ihr, List.map_append,
      List.map_cons, List.map_nil]

omit [Fintype X] in
theorem weightStep_toLib (A₁ A₂ A₃ : Finset X) (st : ℕ × List (ℕ × ℕ × ℕ)) (u : GeneTree X) :
    AstralII.weightStep A₁ A₂ A₃ st u.toLib = weightStep A₁ A₂ A₃ st u := by
  cases u <;> rfl

omit [Fintype X] in
/-- Algorithm 1 of the Challenge is that of the library. -/
theorem weight_eq (g : GeneTree X) (A₁ A₂ A₃ : Finset X) :
    weight g A₁ A₂ A₃ = AstralII.weight g.toLib A₁ A₂ A₃ := by
  unfold weight AstralII.weight
  rw [postOrder_toLib, List.foldl_map]
  congr 1
  congr 1
  funext st u
  exact (weightStep_toLib A₁ A₂ A₃ st u).symm

theorem astralIIOperations_eq {k : ℕ} (G : Fin k → GeneTree X) (𝒞 : Finset (Finset X)) :
    astralIIOperations G 𝒞 = AstralII.astralIIOperations (fun i => (G i).toLib) 𝒞 := by
  unfold astralIIOperations AstralII.astralIIOperations
  simp only [postOrder_toLib, List.length_map]
  rfl

/-! ### The heuristics -/

theorem multifurcations_eq (T : Finset (Finset X)) :
    multifurcations T = Phylogenetics.multifurcations T := by
  unfold multifurcations Phylogenetics.multifurcations
  exact filter_congr fun P _ => and_congr_left fun _ => isVertexPartition_iff T P

theorem isGreedyOrder_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (t : ℝ) (L : List (Finset X)) :
    IsGreedyOrder 𝒯 t L ↔ AstralII.IsGreedyOrder 𝒯 t L :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem isGreedyConsensus_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (t : ℝ) (b : Bool)
    (gc : Finset (Finset X)) : IsGreedyConsensus 𝒯 t b gc ↔ AstralII.IsGreedyConsensus 𝒯 t b gc := by
  unfold IsGreedyConsensus AstralII.IsGreedyConsensus
  exact exists_congr fun L => and_congr_left fun _ => isGreedyOrder_iff 𝒯 t L

omit [Fintype X] in
theorem upgmaRun_iff (S : X → X → ℝ) (C H : Finset (Finset X)) :
    UpgmaRun S C H ↔ AstralII.UpgmaRun S C H := by
  constructor
  · intro h
    induction h with
    | done hC => exact .done hC
    | merge hA hB hAB hmax _ ih => exact .merge hA hB hAB hmax ih
  · intro h
    induction h with
    | done hC => exact .done hC
    | merge hA hB hAB hmax _ ih => exact .merge hA hB hAB hmax ih

theorem isUpgmaTree_iff (S : X → X → ℝ) (C H : Finset (Finset X)) :
    IsUpgmaTree S C H ↔ AstralII.IsUpgmaTree S C H := by
  unfold IsUpgmaTree AstralII.IsUpgmaTree
  exact exists_congr fun H₀ => and_congr_left fun _ => upgmaRun_iff S C H₀

omit [DecidableEq X] in
theorem pectinate_toLib {Y : Type*} (x : Y) (xs : List Y) :
    (pectinate x xs).toLib = AstralII.pectinate x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [pectinate, AstralII.pectinate, GeneTree.toLib, ih]

theorem alg3Tree_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (S : X → X → ℝ)
    (T : Finset (Finset X)) : Alg3Tree 𝒯 S T ↔ AstralII.Alg3Tree 𝒯 S T := by
  constructor
  · intro h
    cases h with
    | upgma ht hgc hP hH =>
      exact .upgma ht ((isGreedyConsensus_iff _ _ _ _).1 hgc) (by rw [← multifurcations_eq]; exact hP)
        ((isUpgmaTree_iff _ _ _).1 hH)
    | greedySample ht hgc hP hL₀ hr =>
      exact .greedySample ht ((isGreedyConsensus_iff _ _ _ _).1 hgc) (by rw [← multifurcations_eq]; exact hP)
        hL₀ ((isGreedyConsensus_iff _ _ _ _).1 hr)
    | upgmaSample ht hgc hP hL₀ hH =>
      exact .upgmaSample ht ((isGreedyConsensus_iff _ _ _ _).1 hgc) (by rw [← multifurcations_eq]; exact hP)
        hL₀ ((isUpgmaTree_iff _ _ _).1 hH)
    | pectinate ht hgc hP hL₀ hlt hO =>
      rw [← GeneTree.clusters_toLib, pectinate_toLib]
      exact .pectinate ht ((isGreedyConsensus_iff _ _ _ _).1 hgc) (by rw [← multifurcations_eq]; exact hP)
        hL₀ hlt hO
  · intro h
    cases h with
    | upgma ht hgc hP hH =>
      exact .upgma ht ((isGreedyConsensus_iff _ _ _ _).2 hgc) (by rw [multifurcations_eq]; exact hP)
        ((isUpgmaTree_iff _ _ _).2 hH)
    | greedySample ht hgc hP hL₀ hr =>
      exact .greedySample ht ((isGreedyConsensus_iff _ _ _ _).2 hgc)
        (by rw [multifurcations_eq]; exact hP) hL₀ ((isGreedyConsensus_iff _ _ _ _).2 hr)
    | upgmaSample ht hgc hP hL₀ hH =>
      exact .upgmaSample ht ((isGreedyConsensus_iff _ _ _ _).2 hgc)
        (by rw [multifurcations_eq]; exact hP) hL₀ ((isUpgmaTree_iff _ _ _).2 hH)
    | pectinate ht hgc hP hL₀ hlt hO =>
      have := Alg3Tree.pectinate (S := S) ht ((isGreedyConsensus_iff _ _ _ _).2 hgc)
        (by rw [multifurcations_eq]; exact hP) hL₀ hlt hO
      rwa [← GeneTree.clusters_toLib, pectinate_toLib] at this

theorem addedTree_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (S : X → X → ℝ)
    (T : Finset (Finset X)) : AddedTree 𝒯 S T ↔ AstralII.AddedTree 𝒯 S T := by
  constructor
  · intro h
    cases h with
    | similarity hH => exact .similarity ((isUpgmaTree_iff _ _ _).1 hH)
    | greedy h => exact .greedy ((alg3Tree_iff _ _ _).1 h)
    | genePolytomy hrgc hP hL₀ =>
      exact .genePolytomy ((isGreedyConsensus_iff _ _ _ _).1 hrgc) (by rw [← multifurcations_eq]; exact hP) hL₀
  · intro h
    cases h with
    | similarity hH => exact .similarity ((isUpgmaTree_iff _ _ _).2 hH)
    | greedy h => exact .greedy ((alg3Tree_iff _ _ _).2 h)
    | genePolytomy hrgc hP hL₀ =>
      exact .genePolytomy ((isGreedyConsensus_iff _ _ _ _).2 hrgc)
        (by rw [multifurcations_eq]; exact hP) hL₀

theorem isSearchSpace_iff {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (S : X → X → ℝ)
    (𝒳 : Finset (Finset (Finset X))) : IsSearchSpace 𝒯 S 𝒳 ↔ AstralII.IsSearchSpace 𝒯 S 𝒳 := by
  unfold IsSearchSpace AstralII.IsSearchSpace
  refine and_congr Iff.rfl (forall₂_congr fun b _ => imp_congr_right fun _ => ?_)
  exact exists_congr fun T => and_congr_left fun _ => addedTree_iff 𝒯 S T

end AstralIIChallenge
