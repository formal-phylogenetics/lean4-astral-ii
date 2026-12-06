# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of ASTRAL-II, as a paper of the
  ASTRAL family, while the formalization of ASTRAL-I was being completed.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code 2.1.337 (the VS Code extension,
  on the Claude Agent SDK): one main session and its sub-agents, all on the same model.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill (a
  local copy, without a recorded revision), with the conventions of the collection of
  [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).
- Review: no person has reviewed the formalization. Sub-agents other than the writers reviewed every
  statement against the paper before the proofs, compared the formal proofs with the paper's
  arguments, and checked the report's findings and its account of the literature against the sources.

## First formalization (2026-12-05 to 2026-12-06)

The maintainer asked for the formalization and then asked that the work go on without questions; the
decisions on the reading of the paper were taken by the main session and are recorded in the report
(Section 6).

How it was made:

- The main session read the paper, its supplement and the PubMed Central XML for the formulas, made
  the inventory of the claims, and required the formalization of ASTRAL-I, lean4-astral, at the commit
  of its catalog entry; it stated every claim, the Challenge and the routes of the paper's proofs.
- One sub-agent reviewed every statement against the paper before the proofs; its findings led to
  strengthened statements (the strict worst case with polytomies, the resolution of a polytomy
  according to a tree, the existence of a binary tree with a given node, the polytomy corollary of
  Theorem 3) and to documented readings (`sortBy`, the samples of Algorithm 3, the scope of the
  running time).
- Proofs: the main session proved Section 2, Theorem 1, Algorithm 1, the running times, Theorem 3, the
  facts about trees and the bridge to the Challenge's definitions; two sub-agents, each in a git
  worktree of its own, proved Algorithm 2 and then Section 3.3, and the heuristics of Section 3.2.
  The sub-agents found two helper statements false in a degenerate case (the star tree on one taxon,
  the added trees on no taxon), which received their missing hypothesis.
- One sub-agent compared the formal proofs with the paper's arguments; after it, the count of
  Algorithm 2's updates follows the paper's argument (each pair once), Theorem 2 takes the bounds of
  ASTRAL-I's steps from ASTRAL-I's supplement, and the one forced departure (the running time with
  polytomies) is documented.
- One sub-agent surveyed the literature and ASTRAL's source code, which showed that the printed
  Algorithm 2 is ASTRAL's code from before a fix of 2014 (E3). Another checked the report against the
  paper and the sources: it corrected the account of the quartet trees that Algorithm 2 misses and of
  the history of ASTRAL's similarity code, the classification of E5 (an imprecision) and of the
  hypothesis of at least one gene tree (a reading), and several citations of the literature, and it
  refuted the report's claim that neighbor joining on the expected similarity recovers the species
  tree, which a computation by the main session confirmed. A later search for work on species trees
  with polytomies found the results on trees of blobs that Section 10 of the report cites.
- The main session integrated the work, ran the audit, the route check, Comparator and Palomar's local
  checks, and wrote the documents.

Figures, from the maintainer's request (2026-12-05 22:38 CST) to the commit that completes the
report (`9a89c93`, 2026-12-06 00:25 CST), from the session's transcript:

| Measure | Value |
| --- | --- |
| Elapsed time | 1.8 hours, unattended: the maintainer was asleep |
| Model | Claude Opus 5.5 (`claude-opus-5-5`), for the main session and every sub-agent |
| Sub-agents | 7 launched by the main session, at most 3 at once, 2 resumed; 1.8 hours of work, 564 tool calls |
| Main session | 370 tool calls |
| Tokens, main session | 0.57M output, 1.16M input, 178M cache reads |
| Tokens, sub-agents | 0.70M output, 2.06M input, 88M cache reads |
| Cost | not tracked |

## Completion and publication (2026-12-06)

In the morning the maintainer asked to finish the work and to publish it: to create the repository,
push it with the commits of this round in the hub, the paper library and the catalogue of open
questions, and run Palomar's preflight.

- The main session proved the two steps of ASTRAL-I's Theorem 2 that Theorem 1 uses for every species
  tree whose unrooted tree is binary, where lean4-astral assumes a binary rooted species tree: the
  four-taxon comparison from the probabilities of Allman, Degnan and Rhodes (2011) for every species
  tree on four taxa, and the matching gene tree from the positive probability of every binary rooted
  gene tree. Theorems 1 and 3 assume this hypothesis, which E2 shows to be necessary, and
  lean4-allman2011 became a direct requirement.
- One sub-agent reviewed the changed statements, proofs and documents against the paper and the
  sources.
- The main session ran the audit, the route check, Comparator and Palomar's local checks again.

Figures, from the maintainer's request (2026-12-06 06:49 CST) to the commit that completes the work
(`a635e30`, 2026-12-06 07:13 CST), from the session's transcript:

| Measure | Value |
| --- | --- |
| Elapsed time | 0.4 hours, with the maintainer present |
| Model | Claude Opus 5.5 (`claude-opus-5-5`), for the main session and the sub-agent |
| Sub-agents | 1, the reviewer; 0.1 hours of work, 66 tool calls |
| Main session | 161 tool calls |
| Tokens, main session | 0.16M output, 0.54M input, 30M cache reads |
| Tokens, sub-agent | 0.05M output, 0.23M input, 9M cache reads |
| Cost | not tracked |
