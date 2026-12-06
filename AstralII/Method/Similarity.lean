module

public import AstralII.Method.Weight
import Mathlib.Algebra.BigOperators.Fin

/-!
# Section 3.2.1: the similarity matrix, Algorithm 2

Mirarab, Warnow 2015, Section 3.2.1 and Algorithm 2. "We define the similarity between a pair of
taxa as the number of quartet trees induced by gene trees where the pair appear on the same side of
the quartet. We compute a similarity matrix by traversing all nodes of input gene trees, rooted
arbitrarily (Algorithm 2). For each node `u`, we look at all pairs of leaves chosen each from one of
the children of `u`. For each such pair, we add `C(y, 2)` to their similarity score, where `y` is
the number of leaves outside the subtree below `u`. This will process each pair of nodes in each of
the input `k` genes exactly once and would therefore require `O(n²k)` computations."

## Main results

* `alg2_once`: each pair of distinct leaves is processed at exactly one node, its least common
  ancestor (`alg2:once`).
* `alg2_time`: one gene tree on `m` leaves makes `C(m, 2)` updates (`alg2:time`).
* `alg2`: what Algorithm 2 computes: the quartet trees `lr|xy` induced by a gene tree with `x` and
  `y` outside the smallest cluster of the rooted gene tree that holds `l` and `r` (`alg2`).
* `alg2_le`, `alg2_counterexample`: this is at most the similarity, and can be smaller, and depends on
  the rooting: on the caterpillar `((a,b),c,(d,e))` rooted on the edge of `a`, Algorithm 2 gives
  `S[a, c] = 0`, while the similarity of `a` and `c` is `1`, which the rooting on the edge between
  `c` and `(d, e)` gives (`alg2:counterexample`).

## Conventions

* `similarity 𝒯 l r` is the paper's similarity, before the normalization it mentions ("not shown").
* GETSIMILARITY loops over the gene trees and the nodes `u` of each in post-order, and for
  `l ∈ Left(u)` and `r ∈ Right(u)` sets `S[l, r] = S[r, l] = S[r, l] + C(n - leafCount(u), 2)`: the
  update `simUpdate` adds this to both entries of each pair split by the children of `u`.
-/

@[expose] public noncomputable section

namespace AstralII

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The similarity** (`sim`, Section 3.2.1) of the taxa `l` and `r`: the number of quartet trees
induced by the gene trees in which `l` and `r` form a cherry, counted with multiplicity. -/
def similarity {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (l r : X) : ℕ :=
  ∑ i, #(univ.filter fun s : QuartetTree X => Displays (𝒯 i) s ∧ ({l, r} : Finset X) ∈ s.val)

/-- The pair `l, r` is split by the children of an internal node with subtrees `a` and `b`. -/
def SplitAt (a b : GeneTree X) (l r : X) : Prop :=
  (l ∈ a.leaves ∧ r ∈ b.leaves) ∨ (r ∈ a.leaves ∧ l ∈ b.leaves)

/-- The update of Algorithm 2 at the node `u`: at an internal node with subtrees `a` and `b`, add
`C(n - leafCount(u), 2)` to `S[l, r]` and `S[r, l]` for each pair split by its children. -/
def simUpdate (S : X → X → ℕ) : GeneTree X → X → X → ℕ
  | .leaf _ => S
  | .node a b => fun l r =>
      if SplitAt a b l r then S l r + (Fintype.card X - (a.leaves.length + b.leaves.length)).choose 2
      else S l r

/-- **GETSIMILARITY(G)** (Algorithm 2): from the zero matrix, the updates at every node of every
rooted gene tree, in post-order. -/
def getSimilarity {k : ℕ} (G : Fin k → GeneTree X) : X → X → ℕ :=
  (List.finRange k).foldl (fun S i => (postOrder (G i)).foldl simUpdate S) fun _ _ => 0

/-! ### The pair split at each node -/

omit [Fintype X] [DecidableEq X] in
/-- No internal node of a gene tree splits a pair one of whose taxa is not a leaf of it. -/
theorem filter_splitAt_eq_nil {t : GeneTree X} {l r : X} (h : l ∉ t.leaves ∨ r ∉ t.leaves) :
    t.internalNodes.filter (fun v => decide (SplitAt v.1 v.2 l r)) = [] := by
  refine List.filter_eq_nil_iff.2 fun v hv hs => ?_
  have hsub := (GeneTree.leaves_infix_of_mem_internalNodes hv).subset
  have h1 : ∀ x ∈ v.1.leaves, x ∈ t.leaves := fun x hx => hsub (List.mem_append_left _ hx)
  have h2 : ∀ x ∈ v.2.leaves, x ∈ t.leaves := fun x hx => hsub (List.mem_append_right _ hx)
  rw [decide_eq_true_iff, SplitAt] at hs
  rcases hs with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact h.elim (· (h1 l hl)) (· (h2 r hr))
  · exact h.elim (· (h2 l hl)) (· (h1 r hr))

omit [Fintype X] in
/-- **The least common ancestor.** In a gene tree with distinct leaf labels, two distinct leaves are
split by the children of exactly one internal node `v`; the taxa below `v` form a cluster, contained
in every cluster that holds the two leaves. -/
theorem exists_splitAt {g : GeneTree X} (hnd : g.leaves.Nodup) {l r : X} (hl : l ∈ g.leaves)
    (hr : r ∈ g.leaves) (hlr : l ≠ r) :
    ∃ v, g.internalNodes.filter (fun w => decide (SplitAt w.1 w.2 l r)) = [v] ∧
      v.1.leafSet ∪ v.2.leafSet ∈ g.clusters ∧
      ∀ K ∈ g.clusters, l ∈ K → r ∈ K → v.1.leafSet ∪ v.2.leafSet ⊆ K := by
  induction g with
  | leaf x =>
    simp only [GeneTree.leaves, List.mem_singleton] at hl hr
    exact absurd (hl.trans hr.symm) hlr
  | node a b iha ihb =>
    simp only [GeneTree.leaves, List.nodup_append] at hnd
    obtain ⟨hna, hnb, hab⟩ := hnd
    have hab' : ∀ x, x ∈ a.leaves → x ∉ b.leaves := fun x hxa hxb => hab x hxa x hxb rfl
    have hsa : ∀ K ∈ a.clusters, ∀ x ∈ K, x ∈ a.leaves := fun K hK x hx =>
      GeneTree.mem_leafSet.1 (GeneTree.subset_leafSet_of_mem_clusters hK hx)
    have hsb : ∀ K ∈ b.clusters, ∀ x ∈ K, x ∈ b.leaves := fun K hK x hx =>
      GeneTree.mem_leafSet.1 (GeneTree.subset_leafSet_of_mem_clusters hK hx)
    simp only [GeneTree.leaves, List.mem_append] at hl hr
    simp only [GeneTree.internalNodes, List.filter_append, GeneTree.clusters, mem_insert,
      mem_union]
    rcases hl with hla | hlb <;> rcases hr with hra | hrb
    · -- both in `a`
      obtain ⟨v, hv, hc, hmin⟩ := iha hna hla hra
      refine ⟨v, ?_, Or.inr (Or.inl hc), ?_⟩
      · rw [hv, filter_splitAt_eq_nil (Or.inl (hab' l hla))]
        simp [SplitAt, hab' l hla, hab' r hra]
      · rintro K (rfl | hK | hK) hlK hrK
        · exact (GeneTree.subset_leafSet_of_mem_clusters hc).trans subset_union_left
        · exact hmin K hK hlK hrK
        · exact absurd (hsb K hK l hlK) (hab' l hla)
    · -- `l` in `a`, `r` in `b`
      refine ⟨(a, b), ?_, Or.inl rfl, ?_⟩
      · rw [filter_splitAt_eq_nil (Or.inr fun h => hab' r h hrb),
          filter_splitAt_eq_nil (Or.inl (hab' l hla))]
        simp [SplitAt, hla, hrb]
      · rintro K (rfl | hK | hK) hlK hrK
        · exact subset_rfl
        · exact absurd hrb (hab' r (hsa K hK r hrK))
        · exact absurd (hsb K hK l hlK) (hab' l hla)
    · -- `l` in `b`, `r` in `a`
      refine ⟨(a, b), ?_, Or.inl rfl, ?_⟩
      · rw [filter_splitAt_eq_nil (Or.inl fun h => hab' l h hlb),
          filter_splitAt_eq_nil (Or.inr (hab' r hra))]
        simp [SplitAt, hlb, hra]
      · rintro K (rfl | hK | hK) hlK hrK
        · exact subset_rfl
        · exact absurd hlb (hab' l (hsa K hK l hlK))
        · exact absurd (hsb K hK r hrK) (hab' r hra)
    · -- both in `b`
      obtain ⟨v, hv, hc, hmin⟩ := ihb hnb hlb hrb
      refine ⟨v, ?_, Or.inr (Or.inr hc), ?_⟩
      · rw [hv, filter_splitAt_eq_nil (Or.inl fun h => hab' l h hlb)]
        have hla : l ∉ a.leaves := fun h => hab' l h hlb
        have hra : r ∉ a.leaves := fun h => hab' r h hrb
        simp [SplitAt, hla, hra]
      · rintro K (rfl | hK | hK) hlK hrK
        · exact (GeneTree.subset_leafSet_of_mem_clusters hc).trans subset_union_right
        · exact absurd hlb (hab' l (hsa K hK l hlK))
        · exact hmin K hK hlK hrK

/-- `C(a + b, 2) = C(a, 2) + C(b, 2) + ab`: a pair of `a + b` elements is in the first `a`, in the
last `b`, or one in each. -/
theorem choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, ih, Nat.choose_succ_succ,
      Nat.choose_one_right]
    ring

set_option linter.unusedSectionVars false in
/-- **Each pair once** (`alg2:once`, Section 3.2.1: "This will process each pair of nodes in each of
the input `k` genes exactly once"). In a rooted gene tree with distinct leaf labels, two distinct
leaves are split by the children of exactly one internal node. -/
theorem alg2_once {g : GeneTree X} (hnd : g.leaves.Nodup) {l r : X} (hl : l ∈ g.leaves)
    (hr : r ∈ g.leaves) (hlr : l ≠ r) :
    (g.internalNodes.filter fun v => decide (SplitAt v.1 v.2 l r)).length = 1 := by
  obtain ⟨v, hv, -⟩ := exists_splitAt hnd hl hr hlr
  rw [hv, List.length_singleton]

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- **The number of updates** (`alg2:time`, Section 3.2.1: "would therefore require `O(n²k)`
computations"). A rooted gene tree on `m` distinct leaves makes `C(m, 2)` updates, one for each pair
of leaves. -/
theorem alg2_time {g : GeneTree X} (hnd : g.leaves.Nodup) :
    (g.internalNodes.map fun v => v.1.leaves.length * v.2.leaves.length).sum =
      g.leaves.length.choose 2 := by
  clear hnd
  induction g with
  | leaf x => simp [GeneTree.internalNodes, GeneTree.leaves]
  | node a b iha ihb =>
    simp only [GeneTree.internalNodes, List.map_append, List.sum_append, iha, ihb,
      List.map_singleton, List.sum_singleton, GeneTree.leaves, List.length_append]
    exact (choose_two_add _ _).symm

/-! ### The entries of the matrix -/

omit [DecidableEq X] in
/-- The update at a node adds to `S[l, r]` the update of the zero matrix. -/
theorem simUpdate_apply (S : X → X → ℕ) (t : GeneTree X) (l r : X) :
    simUpdate S t l r = S l r + simUpdate (fun _ _ => 0) t l r := by
  cases t with
  | leaf x => simp [simUpdate]
  | node a b => by_cases h : SplitAt a b l r <;> simp [simUpdate, h]

omit [DecidableEq X] in
/-- The updates at a list of nodes add to `S[l, r]` the sum of their updates of the zero matrix. -/
theorem foldl_simUpdate_apply (L : List (GeneTree X)) (S : X → X → ℕ) (l r : X) :
    L.foldl simUpdate S l r = S l r + (L.map fun t => simUpdate (fun _ _ => 0) t l r).sum := by
  induction L generalizing S with
  | nil => simp
  | cons t L ih =>
    rw [List.foldl_cons, ih, simUpdate_apply, List.map_cons, List.sum_cons, add_assoc]

omit [DecidableEq X] in
/-- The updates at the nodes of a gene tree add to `S[l, r]`, at each internal node splitting `l`
and `r`, `C(n - m, 2)` for the number `m` of leaves below it. -/
theorem sum_simUpdate_postOrder (g : GeneTree X) (l r : X) :
    ((postOrder g).map fun t => simUpdate (fun _ _ => 0) t l r).sum =
      (g.internalNodes.map fun v => if SplitAt v.1 v.2 l r then
        (Fintype.card X - (v.1.leaves.length + v.2.leaves.length)).choose 2 else 0).sum := by
  induction g with
  | leaf x => simp [postOrder, simUpdate, GeneTree.internalNodes]
  | node a b iha ihb =>
    simp only [postOrder, GeneTree.internalNodes, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    rw [iha, ihb]
    simp only [simUpdate, zero_add]

omit [DecidableEq X] in
/-- **The entries of GETSIMILARITY**: `S[l, r]` is the sum, over the gene trees and their internal
nodes splitting `l` and `r`, of `C(n - m, 2)` for the number `m` of leaves below the node. -/
theorem getSimilarity_apply {k : ℕ} (G : Fin k → GeneTree X) (l r : X) :
    getSimilarity G l r = ∑ i, ((G i).internalNodes.map fun v => if SplitAt v.1 v.2 l r then
      (Fintype.card X - (v.1.leaves.length + v.2.leaves.length)).choose 2 else 0).sum := by
  have key : ∀ (L : List (Fin k)) (S : X → X → ℕ),
      L.foldl (fun S i => (postOrder (G i)).foldl simUpdate S) S l r = S l r + (L.map fun i =>
        ((postOrder (G i)).map fun t => simUpdate (fun _ _ => 0) t l r).sum).sum := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      intro S
      rw [List.foldl_cons, ih, foldl_simUpdate_apply, List.map_cons, List.sum_cons, add_assoc]
  rw [getSimilarity, key, Fin.sum_univ_def, zero_add]
  simp only [sum_simUpdate_postOrder]

/-! ### Quartet trees with a given cherry -/

/-- The quartet trees `lr|D` are in bijection with the pairs `D` of taxa other than `l` and `r`:
those satisfying a property `P` of `D` are as many as the pairs satisfying it. -/
theorem card_filter_cherry {l r : X} (hlr : l ≠ r) (P : Finset X → Prop) [DecidablePred P] :
    #(univ.filter fun s : QuartetTree X => ({l, r} : Finset X) ∈ s.val ∧ P (s.taxa \ {l, r})) =
      #((powersetCard 2 ({l, r} : Finset X)ᶜ).filter P) := by
  refine card_bij (fun s _ => s.taxa \ {l, r}) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨fun x hx => ?_, s.card_of_mem (s.sdiff_mem hs.1)⟩,
      hs.2⟩
    exact mem_compl.2 (mem_sdiff.1 hx).2
  · intro s hs t ht hst
    simp only [mem_filter, mem_univ, true_and] at hs ht
    exact Subtype.ext (by rw [s.eq_pair_of_mem hs.1, t.eq_pair_of_mem ht.1, hst])
  · intro D hD
    simp only [mem_filter, mem_powersetCard] at hD
    obtain ⟨⟨hDc, hD2⟩, hP⟩ := hD
    have hdisj : Disjoint ({l, r} : Finset X) D :=
      disjoint_left.2 fun x hx hxD => mem_compl.1 (hDc hxD) hx
    have h4 : #({l, r} ∪ D) = 4 := by rw [card_union_of_disjoint hdisj, card_pair hlr, hD2]
    have hD' : ({l, r} ∪ D) \ {l, r} = D := union_sdiff_cancel_left hdisj
    refine ⟨quartetOfCherry ({l, r} ∪ D) {l, r} h4 subset_union_left (card_pair hlr), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, quartetOfCherry_val, quartetOfCherry_taxa, hD']
      exact ⟨mem_insert_self _ _, hP⟩
    · simp only [quartetOfCherry_taxa, hD']

omit [Fintype X] in
/-- A quartet tree `lr|D` is displayed by a tree exactly when some side `A` of it meets
`{l, r} ∪ D` in `{l, r}` or in `D`. -/
theorem displays_iff_of_mem {T : Finset (Finset X)} {s : QuartetTree X} {l r : X}
    (h : ({l, r} : Finset X) ∈ s.val) :
    Displays T s ↔ ∃ A ∈ T, A ∩ ({l, r} ∪ (s.taxa \ {l, r})) = {l, r} ∨
      A ∩ ({l, r} ∪ (s.taxa \ {l, r})) = s.taxa \ {l, r} := by
  rw [Displays, union_sdiff_of_subset (s.subset_taxa h), s.eq_pair_of_mem h]
  simp only [mem_insert, mem_singleton]

/-- The quartet trees with the cherry `{l, r}` that a tree displays are as many as the pairs `D` of
taxa other than `l` and `r` such that some side `A` of the tree meets `{l, r} ∪ D` in `{l, r}` or in
`D`. -/
theorem card_displays_cherry {T : Finset (Finset X)} {l r : X} (hlr : l ≠ r) :
    #(univ.filter fun s : QuartetTree X => Displays T s ∧ ({l, r} : Finset X) ∈ s.val) =
      #((powersetCard 2 ({l, r} : Finset X)ᶜ).filter fun D =>
        ∃ A ∈ T, A ∩ ({l, r} ∪ D) = {l, r} ∨ A ∩ ({l, r} ∪ D) = D) := by
  rw [← card_filter_cherry hlr]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hd, hs⟩
    exact ⟨hs, (displays_iff_of_mem hs).1 hd⟩
  · rintro ⟨hs, hd⟩
    exact ⟨(displays_iff_of_mem hs).2 hd, hs⟩

/-- **What Algorithm 2 computes** (`alg2`, Section 3.2.1, Algorithm 2). For rooted gene trees whose
leaves are the taxa, each once, and distinct taxa `l` and `r`, `S[l, r]` counts, over the gene
trees, the quartet trees `lr|xy` whose taxa `x`, `y` lie outside some cluster of the rooted gene tree
that holds `l` and `r`. -/
theorem alg2 {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) {l r : X} (hlr : l ≠ r) :
    getSimilarity G l r =
      ∑ i, #(univ.filter fun s : QuartetTree X => ({l, r} : Finset X) ∈ s.val ∧
        ∃ K ∈ (G i).clusters, l ∈ K ∧ r ∈ K ∧ Disjoint K (s.taxa \ {l, r})) := by
  rw [getSimilarity_apply]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hnd, hcov⟩ := hG i
  have hl : l ∈ (G i).leaves := GeneTree.mem_leafSet.1 (hcov ▸ mem_univ l)
  have hr : r ∈ (G i).leaves := GeneTree.mem_leafSet.1 (hcov ▸ mem_univ r)
  obtain ⟨v, hv, hc, hmin⟩ := exists_splitAt hnd hl hr hlr
  have hvf : v ∈ (G i).internalNodes.filter fun w => decide (SplitAt w.1 w.2 l r) :=
    hv ▸ List.mem_singleton_self v
  have hvmem : v ∈ (G i).internalNodes := List.mem_of_mem_filter hvf
  have hsplit : SplitAt v.1 v.2 l r := by simpa using (List.mem_filter.1 hvf).2
  have hlK : l ∈ v.1.leafSet ∪ v.2.leafSet ∧ r ∈ v.1.leafSet ∪ v.2.leafSet := by
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hcard : #(v.1.leafSet ∪ v.2.leafSet) = v.1.leaves.length + v.2.leaves.length := by
    have hnd' := (GeneTree.leaves_infix_of_mem_internalNodes hvmem).nodup hnd
    rw [GeneTree.leafSet, GeneTree.leafSet, ← List.toFinset_append,
      List.toFinset_card_of_nodup hnd', List.length_append]
  have hfilt : (powersetCard 2 ({l, r} : Finset X)ᶜ).filter
      (fun D => ∃ K ∈ (G i).clusters, l ∈ K ∧ r ∈ K ∧ Disjoint K D) =
      powersetCard 2 (v.1.leafSet ∪ v.2.leafSet)ᶜ := by
    ext D
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨-, h2⟩, K, hK, hlK', hrK', hKD⟩
      exact ⟨fun x hx => mem_compl.2 fun hx' =>
        disjoint_left.1 hKD (hmin K hK hlK' hrK' hx') hx, h2⟩
    · rintro ⟨hD, h2⟩
      refine ⟨⟨fun x hx => mem_compl.2 ?_, h2⟩, _, hc, hlK.1, hlK.2, ?_⟩
      · have hx' := mem_compl.1 (hD hx)
        simp only [mem_insert, mem_singleton]
        rintro (rfl | rfl)
        · exact hx' hlK.1
        · exact hx' hlK.2
      · exact disjoint_left.2 fun x hx hxD => mem_compl.1 (hD hxD) hx
  rw [card_filter_cherry hlr (fun D => ∃ K ∈ (G i).clusters, l ∈ K ∧ r ∈ K ∧ Disjoint K D),
    hfilt, card_powersetCard, card_compl, hcard, List.sum_map_ite, hv]
  simp

/-- Algorithm 2 gives at most the similarity: every quartet tree that it counts is induced by the
gene tree, with `l` and `r` on the same side. -/
theorem alg2_le {k : ℕ} (G : Fin k → GeneTree X)
    (hG : ∀ i, (G i).leaves.Nodup ∧ (G i).leafSet = univ) {l r : X} (hlr : l ≠ r) :
    getSimilarity G l r ≤ similarity (fun i => unroot (G i).clusters) l r := by
  rw [alg2 G hG hlr, similarity]
  refine sum_le_sum fun i _ => card_le_card fun s hs => ?_
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  obtain ⟨hs, K, hK, hlK, hrK, hKD⟩ := hs
  refine ⟨⟨K, ?_, ?_⟩, hs⟩
  · -- `K` is not the root cluster: it misses the other cherry
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [s.card_of_mem (s.sdiff_mem hs)]; norm_num)
    have hxK : x ∉ K := disjoint_right.1 hKD hx
    rw [unroot]
    exact mem_union_left _ (mem_erase.2 ⟨fun h => hxK (h ▸ mem_univ x), hK⟩)
  · have hlr' : ({l, r} : Finset X) ⊆ K := insert_subset hlK (singleton_subset_iff.2 hrK)
    rw [← union_sdiff_of_subset (s.subset_taxa hs), inter_union_distrib_left,
      inter_eq_right.2 hlr', disjoint_iff_inter_eq_empty.1 hKD, union_empty]
    exact hs

/-- The caterpillar `((a,b),c,(d,e))` on `a, b, c, d, e = 0, …, 4` rooted on the pendant edge of `a`:
`(a,(b,(c,(d,e))))`. -/
def caterpillarAtA : GeneTree (Fin 5) :=
  .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.node (.leaf 3) (.leaf 4))))

/-- The same unrooted tree rooted on the edge between `c` and `(d, e)`: `(((a,b),c),(d,e))`. -/
def caterpillarAtDE : GeneTree (Fin 5) :=
  .node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.node (.leaf 3) (.leaf 4))

/-- **Algorithm 2 depends on the rooting** (`alg2:counterexample`; Section 3.2.1 computes the
similarity matrix from the gene trees "rooted arbitrarily"). The two rootings have the same unrooted
tree, the caterpillar `ab|cde, abc|de`; in it the similarity of `a` and `c` is `1` (the quartet tree
`ac|de`), but Algorithm 2 gives `S[a, c] = 0` on the first rooting and `1` on the second. -/
theorem alg2_counterexample :
    unroot caterpillarAtA.clusters = unroot caterpillarAtDE.clusters ∧
      similarity (fun _ : Fin 1 => unroot caterpillarAtA.clusters) 0 2 = 1 ∧
      getSimilarity (fun _ : Fin 1 => caterpillarAtA) 0 2 = 0 ∧
      getSimilarity (fun _ : Fin 1 => caterpillarAtDE) 0 2 = 1 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [similarity, Fin.sum_univ_one, card_displays_cherry (by decide)]
    decide
  · rw [getSimilarity_apply]
    simp [caterpillarAtA, GeneTree.internalNodes, SplitAt, GeneTree.leaves]
  · rw [getSimilarity_apply]
    simp [caterpillarAtDE, GeneTree.internalNodes, SplitAt, GeneTree.leaves]

end AstralII
