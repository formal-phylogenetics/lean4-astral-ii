module

public import Allman2011.Nonbinary.FourTaxa

/-!
# Allman, Degnan, Rhodes 2011: the unrooted gene trees on four taxa

The probabilities of the unrooted gene trees on four taxa under the multispecies coalescent, for a
species tree that may be binary or not (Allman, Degnan, Rhodes, J. Math. Biol. 62 (2011) 833-862,
Section 4.1 for binary species trees, and Section 5 before Proposition 11 for the others: the
computation behind its case of Proposition 3), in that paper's terms, proved from lean4-allman2011's
theorems. The statement carries the label of the row of Proposition 11 in lean4-allman2011's routes
file, prefixed with `allman2011:`.

* `four_taxon_probs`: if `A | Aᶜ` is a split of the unrooted species tree with `#A = 2`, the quartet
  tree with the cherry `A` has probability `1 - (2/3) e^{-t}` and each of the other two
  `(1/3) e^{-t}`, where `t` is the length of the internal edge (`allman2011:prop:nonbinary`).
-/

@[expose] public section

namespace External.Allman2011

open Finset Phylogenetics Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The unrooted gene trees on four taxa** (`allman2011:prop:nonbinary`, Allman, Degnan, Rhodes
2011, Section 4.1, and Section 5 before Proposition 11, for its case of Proposition 3). For a species
tree on four taxa, binary or not, and a split `A | Aᶜ` of its unrooted tree with `#A = 2` and
internal edge of length `t`, the quartet tree with the cherry `A` has probability `1 - (2/3) e^{-t}` and each of the other two
quartet trees has probability `(1/3) e^{-t}`. -/
theorem four_taxon_probs (hX : Fintype.card X = 4) (σ : SpeciesTree X) {A : Finset X}
    (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) :
    σ.unrootedDist id (treeOfClusters {A}) = 1 - 2 / 3 * exp (-σ.unrootedLength A) ∧
      ∀ B : Finset X, #B = 2 → B ≠ A → B ≠ Aᶜ →
        σ.unrootedDist id (treeOfClusters {B}) = 1 / 3 * exp (-σ.unrootedLength A) :=
  ⟨_root_.Allman2011.n4_unrootedDist_of_mem hX σ hA hA2,
    fun _ hB2 hBA hBA' => _root_.Allman2011.n4_unrootedDist_of_ne hX σ hA hA2 hB2 hBA hBA'⟩

end External.Allman2011
