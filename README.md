# ASTRAL-II (Mirarab, Warnow 2015), in Lean

A Lean 4 formalization, in progress, of Mirarab, Warnow (2015), "ASTRAL-II: Coalescent-Based Species Tree Estimation with Many Hundreds of Taxa and Thousands of Genes", <https://doi.org/10.1093/bioinformatics/btv234>.

This paper belongs to the hub [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) (Species tree estimation), in the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
