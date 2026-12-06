# Allman, Degnan, Rhodes 2011: the unrooted gene trees on four taxa

E. S. Allman, J. H. Degnan, J. A. Rhodes, *Identifying the rooted species tree from the distribution
of unrooted gene trees under the coalescent*, J. Math. Biol. 62 (2011) 833-862,
[doi:10.1007/s00285-010-0355-7](https://doi.org/10.1007/s00285-010-0355-7).

## The statement

[`External.Allman2011.four_taxon_probs`](FourTaxa.lean#L33) (Section 4.1, and, for species trees
that are not binary, Section 5 before Proposition 11: the computation behind its case of
Proposition 3; the label is that of the row of Proposition 11 in lean4-allman2011's routes file): on
four taxa, if `A | Aᶜ` is a split of the unrooted species tree with
`#A = 2` and an internal edge of length `t`, the unrooted gene tree with the cherry `A` has
probability `1 - (2/3) e^{-t}`, and each of the other two quartet trees has probability
`(1/3) e^{-t}`, whether the species tree is binary or not.

## How the paper uses it

ASTRAL-II's Theorem 1 reruns the proof of ASTRAL-I's Theorem 2 ([`AstralII/External/Mirarab2014/`](../Mirarab2014)),
whose first step is that each quartet tree of the species tree is more probable than its two
alternatives. For a species tree whose root has three children, the species tree restricted to four
taxa may be the nonbinary rooted tree `((a,b),c,d)`; these probabilities give the comparison for it
([`External.Mirarab2014.quartet_prob_lt`](../Mirarab2014/Theorems.lean#L130)).

## The proof

The theorems [`Allman2011.n4_unrootedDist_of_mem`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78/Allman2011/Nonbinary/FourTaxa.lean#L186) and [`Allman2011.n4_unrootedDist_of_ne`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/d4ada2c6cbbb5b8629eb9740dc5d5a9984a06a78/Allman2011/Nonbinary/FourTaxa.lean#L198) of
[lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011), which this repository
requires at commit `d4ada2c`, by the source's arguments: Section 4.1 for a binary species tree, and
the four-taxon computation of Section 5 for the others.
