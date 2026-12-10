# Research

This repository is a public archive of mathematical and theoretical computer science research that I have conducted or initiated, ranging from independent work to entirely AI-generated results. Its purpose is to share these results regardless of their perceived significance or suitability for conventional academic publication. No uniform standard of correctness, originality, significance, or verification is implied. The repository contains LaTeX sources and, where available, Lean formalizations.

- ###### Kritzinger's Greedy Sequence

  An investigation of the discrepancy conjectures posed by Kritzinger in his [2022 paper](https://arxiv.org/abs/2109.06298), also studied by [Steinerberger](https://arxiv.org/abs/2207.08043). The manuscript establishes logarithmic star discrepancy bounds and additional estimates for integrated and finite-$L^p$ discrepancy. I selected the problem; GPT-6.2 Astra developed the proofs, manuscript, and accompanying Lean 4 formalization.

- ###### Interpoint Distance Variance

  A geometric optimization problem posed in a [2021 Math Stack Exchange question](https://math.stackexchange.com/questions/4224464/) and included in [Steinerberger's collection of open problems](https://faculty.washington.edu/steinerb/openproblems.pdf). The first manuscript addresses the planar case, while the second investigates optimal shapes in arbitrary Euclidean dimensions, their asymptotic behavior, and the corresponding problem in hyperbolic space. I suggested several geometric constructions; GPT-6.2 Sol developed the proofs and manuscripts.

- ###### Optimal Shift Encoding for Binary Tries

  An independently encountered optimization problem previously studied by [Gupta et al. (2007)](https://doi.org/10.1016/j.tcs.2007.07.042) and [Alanko et al. (2025)](https://arxiv.org/abs/2504.10703). The paper presents an explicit $O(nK)$-time, $O(n)$-space algorithm for finding an optimal circular additive shift, together with bounds on the gap between optimal and average shifted trie sizes. Sung-Hwan Kim independently developed a different algorithm attaining the same time complexity in a more general setting, mentioned but not presented in the latter publication. I developed the algorithm and its mathematical foundations; GPT-5.6 Sol contributed substantially to the optimal-versus-average analysis and exposition. Versions 2 and 3 are included; the paper is also available on [Zenodo](https://doi.org/10.5281/zenodo.22731820).

- ###### Convergence of Sequences of Subspace Symmetrizations up to Rotations

  A solution and generalization of Open Problem 6.2 from [Bianchi, Burchard, Gronchi and Volčič (2012)](https://arxiv.org/abs/1206.2041), concerning convergence in shape under arbitrary sequences of Steiner symmetrizations. A partial resolution for convex bodies was independently obtained by [Jacopo Ulivelli (2026)](https://arxiv.org/abs/2611.21167). I developed the original proof; GPT-6.2 Sol substantially simplified it, established additional results, and assisted with the exposition. Versions 1 and 2 are included; the paper is also available on [Zenodo](https://doi.org/10.5281/zenodo.24390590).

- ###### Arnold's Five-Cosine Problem

  An investigation of Arnold's questions on the level curves of a planar quasiperiodic potential formed by the sum of five cosines, recorded in [Zorich's 1999 survey (§1.5, Problem 2)](https://webusers.imj-prg.fr/~anton.zorich/Papers/zorich_how_do.pdf) and related to work by [Maltsev (2023)](https://arxiv.org/abs/2309.01475) and [Maltsev (2025)](https://arxiv.org/abs/2505.07657). The manuscript claims that every connected component of every level set of the zero-phase potential is compact, while regular levels contain closed curves of arbitrarily large diameter and length as their level values approach a critical value. I selected the problem; GPT-6.2 developed the proofs and manuscript. The results have not been independently verified.
