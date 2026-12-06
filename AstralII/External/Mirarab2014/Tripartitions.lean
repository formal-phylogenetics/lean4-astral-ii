module

public import Astral.Approach.Weights

/-!
# Mirarab et al. 2014: tripartitions, `F`, `QI` and the weights

The results of ASTRAL (Mirarab et al., Bioinformatics 30(17) 2014, i541-i548, Section 2 and
Supplement, Section 1) on the tripartitions of trees that ASTRAL-II's proofs use, in that paper's
terms. lean4-astral formalizes the paper; each statement here is proved from its theorem, and carries
the label of that theorem's row in lean4-astral's routes file, prefixed with `astral:`.

* `lemma1`: each quartet tree induced by an unrooted tree maps to exactly two of its nodes
  (`Astral.lemma1`).
* `node_count`, `two_mul_F`: the quartet trees of a node number `F(a, b, c) = abc(a + b + c - 3)/2`
  (`Astral.node_count`, `Astral.two_mul_F`).
* `qi_eq_card`, `qi_ne_card_anchoredAt_both`: what `QI` counts, and what it does not
  (`Astral.qi_eq_card`, `Astral.qi_ne_card_anchoredAt_both`).
* `supp_W`: the weight of a tripartition from the nodes of binary gene trees (`Astral.supp_W`).
-/

@[expose] public noncomputable section

namespace External.Mirarab2014

open Finset Phylogenetics Astral
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Lemma 1** (`astral:supp:lemma1`, Mirarab et al. 2014, Supplement, Section 1). For each quartet
tree `x₁x₂|y₁y₂` induced by an unrooted tree, there are exactly two nodes `u` and `v` where the
quartet tree maps: `u` has `x₁` and `x₂` on two sides and `y₁, y₂` on a third, `v` the reverse.
lean4-astral proves it for every unrooted tree, at its nodes of degree three or more. -/
theorem lemma1 {T : Finset (Finset X)} (hU : IsUnrootedTree T) {s : QuartetTree X}
    (hs : Displays T s) {x₁ x₂ y₁ y₂ : X} (hx : ({x₁, x₂} : Finset X) ∈ s.val)
    (hy : ({y₁, y₂} : Finset X) ∈ s.val) (hxy : ({x₁, x₂} : Finset X) ≠ {y₁, y₂}) :
    ∃ u v, u ≠ v ∧ (vertices T).filter (fun P => IsAnchoredAtVertex P s) = {u, v} ∧
      Separates u x₁ x₂ {y₁, y₂} ∧ Separates v y₁ y₂ {x₁, x₂} :=
  Astral.lemma1 hU hs hx hy hxy

/-- **The quartets of a node** (`astral:node-count`, Mirarab et al. 2014, Section 2; Supplement,
Section 1). The quartet trees induced by a tree and associated with its node `(A|B|C)` number
`F(|A|, |B|, |C|) = C(a,2) b c + a C(b,2) c + a b C(c,2)`, and `2 F(a, b, c) = abc(a + b + c - 3)`. -/
theorem node_count {T : Finset (Finset X)} {A B C : Finset X}
    (hP : ({A, B, C} : Finset (Finset X)) ∈ vertices T) (hAB : A ≠ B) (hAC : A ≠ C)
    (hBC : B ≠ C) :
    #(univ.filter fun s : QuartetTree X => Displays T s ∧ IsAnchoredAt A B C s) = F #A #B #C ∧
      2 * F #A #B #C = #A * #B * #C * (#A + #B + #C - 3) :=
  Astral.node_count hP hAB hAC hBC

/-- **`F` in closed form** (`astral:node-count`, Mirarab et al. 2014, Section 2):
`2 F(a, b, c) = abc(a + b + c - 3)`. -/
theorem two_mul_F (a b c : ℕ) : 2 * F a b c = a * b * c * (a + b + c - 3) :=
  Astral.two_mul_F a b c

/-- **What `QI` counts** (`astral:supp:QI`, Mirarab et al. 2014, Supplement, Section 1). For three
pairwise disjoint sets `(A₁|A₂|A₃)` and a partition `(B₁|B₂|B₃)` of the species into three nonempty
parts, `QI` is the number of quartet trees associated with both with the same cherry inside a part
of each. -/
theorem qi_eq_card {A₁ A₂ A₃ B₁ B₂ B₃ : Finset X} (hA₁₂ : Disjoint A₁ A₂) (hA₁₃ : Disjoint A₁ A₃)
    (hA₂₃ : Disjoint A₂ A₃) (hB₁₂ : Disjoint B₁ B₂)
    (hB₁₃ : Disjoint B₁ B₃) (hB₂₃ : Disjoint B₂ B₃) (hB : B₁ ∪ B₂ ∪ B₃ = univ)
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hB₃ : B₃.Nonempty) :
    QI A₁ A₂ A₃ B₁ B₂ B₃ =
      #(univ.filter fun s : QuartetTree X =>
        ∃ Q, IsAnchoredWith A₁ A₂ A₃ Q s ∧ IsAnchoredWith B₁ B₂ B₃ Q s) :=
  Astral.qi_eq_card hA₁₂ hA₁₃ hA₂₃ hB₁₂ hB₁₃ hB₂₃ hB hB₁ hB₂ hB₃

/-- **`QI` is not the number of quartet trees mapped to both** (`astral:supp:QI:counterexample`,
Mirarab et al. 2014, Supplement, Section 1). For the nodes `({a, b}|{c}|{d})` and `({a}|{b}|{c, d})`
of the tree `ab|cd`, the quartet tree `ab|cd` is associated with both, and `QI` is `0`. -/
theorem qi_ne_card_anchoredAt_both :
    QI ({0, 1} : Finset (Fin 4)) {2} {3} {0} {1} {2, 3} = 0 ∧
      ∃ s : QuartetTree (Fin 4), IsAnchoredAt {0, 1} {2} {3} s ∧ IsAnchoredAt {0} {1} {2, 3} s :=
  Astral.qi_ne_card_anchoredAt_both

/-- **The weight of a tripartition from the gene trees** (`astral:supp:W`, Mirarab et al. 2014,
Supplement, Section 1). For binary gene trees and three pairwise disjoint sets of species
`N = (A₁|A₂|A₃)`, the total weight `W(N)` of the quartet trees associated with `N` is
`∑_{g ∈ G} ∑_{M ∈ Tri(g)} QI(N, M)`. -/
theorem supp_W {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, ∑ P ∈ vertices (𝒯 i), (qiNode A₁ A₂ A₃ P : ℝ) :=
  Astral.supp_W 𝒯 h𝒯 h₁₂ h₁₃ h₂₃

end External.Mirarab2014
