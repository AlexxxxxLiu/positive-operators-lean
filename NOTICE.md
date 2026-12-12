# Sources and acknowledgements

The work25 development extends [Pedro Tradacete’s Lean formalization](https://github.com/pedrotradacete/InvariantSubspacePositiveOperators/tree/b11b1dedded21cfb798c612180bd9423eb8c4a70) of a positive operator on Lebesgue $L^2[0,1]$ without nontrivial closed invariant subspaces. The upstream snapshot recorded by the project is `b11b1dedded21cfb798c612180bd9423eb8c4a70`. The upstream [Apache 2.0 license](LICENSE) is retained.

The base development was modified to use at least three companion blocks and to preserve bipartite support. The Bipartite modules develop the involution, square and real projection-band consequences. The LJW modules add the common Lebesgue-space constructions, graded powers and formal-series proofs. AI assistance was used in developing and repairing the proofs and preparing the verification materials.

## Mathematical background

- [Anthropic, *A counterexample to the invariant subspace problem on ℓ²*](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces) provides the coupled-block construction.
- [Pedro Tradacete, *A positive operator on L²[0,1] without nontrivial closed invariant subspaces*](https://hexagonmath.org/2612.00658v1) develops the positive companion construction.
- [Jonathon Sendall, *Finite cyclic gradings of transitive quasinilpotent operators and their generated radical Banach algebras*](https://hexagonmath.org/2612.00726v1) studies cyclic gradings and sectors on Hilbert space.
- [Daidipya Mathur and Devansh Gupta, arXiv:2612.12033](https://arxiv.org/abs/2612.12033) study operators without nontrivial closed invariant subspaces on reflexive Lebesgue spaces.
- [Eva A. Gallardo-Gutiérrez and Charles Read, *Operators having no non-trivial closed invariant subspaces on ℓ¹: a step further*](https://doi.org/10.1112/plms.12194) treat polynomials and analytic germs on the sequence space.

The project depends on [Mathlib](https://github.com/leanprover-community/mathlib4) and [BanLat](https://github.com/davidmunozlahoz/banlat). Exact revision identifiers are recorded in [lake-manifest.json](lake-manifest.json).
