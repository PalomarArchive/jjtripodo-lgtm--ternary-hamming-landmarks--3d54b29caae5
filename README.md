# Linear-size two-thirds resolving sets in ternary Hamming graphs

John Tripodo, 18 December 2026.

For a nonempty set of distinct landmarks in the ternary Hamming cube, call it saturated if every distinct endpoint pair has different distances to at least two thirds of the landmarks. The main result gives saturated sets of size at most Kd for all positive dimensions d, and for d ≥ 2 every saturated set S satisfies |S| ≥ 2d+1+(3/5)log₂|S|. The universal upper-bound constant is enormous; this is an asymptotic existence theorem, not a practical construction.

## Formal proof and scope

The original independently replayed proof sources are preserved in this repository, with Lean 4.31.0-rc1 and Mathlib pinned. The combined statement is `Campaign.GlobalHamming.manuscript_two_sided` in `HammingPublication.lean`; see `HammingPublicationAudit.lean` and the archived axiom transcript `AXIOMS.txt`. The latter lists only propext, Classical.choice and Quot.sound. `HammingManuscriptCorollaries.lean` includes the displayed dimension-only lower bound and the dimension-one result. The fractional-support corollary in the manuscript is a written argument.

Build with the pinned toolchain, using `lake exe cache get` and `lake build`. To inspect the main axiom dependencies, run `lake env lean --trust=0 HammingPublicationAudit.lean`. The source release retains the historical checked proof; its repository packaging has not been replayed on the historical toolchain in the current environment. Migration to Palomar’s current toolchain and Comparator verification remain pending. No Palomar registration is claimed.

## Provenance and licence

The mathematics, Lean proof and manuscript were produced primarily with AI research agents under the direction of John Tripodo. Independent machine checks are reported, without any claim of human mathematical checking or understanding. Lean source code is licensed under Apache-2.0.
