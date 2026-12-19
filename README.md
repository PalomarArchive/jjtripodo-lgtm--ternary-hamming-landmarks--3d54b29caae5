# Linear-size two-thirds resolving sets in ternary Hamming graphs

John Tripodo, 18 December 2026.

For a nonempty set of distinct landmarks in the ternary Hamming cube, call it saturated if every distinct endpoint pair has different distances to at least two thirds of the landmarks. The main result gives saturated sets of size at most Kd for all positive dimensions d, and for d ≥ 2 every saturated set S satisfies |S| ≥ 2d+1+(3/5)log₂|S|. The universal upper-bound constant is enormous; this is an asymptotic existence theorem, not a practical construction.

The manuscript was submitted to Hexagon as 2612.04080. The proof and manuscript were produced primarily with AI agents under John Tripodo's direction. Independent machine checking is reported, without any claim of human mathematical checking or understanding.

## Formal proof

Lean 4.35.0 / Mathlib v4.35.0 pinned. The selected theorem is `Campaign.GlobalHamming.manuscript_two_sided` in `HammingPublication.lean`. `Challenge.lean` independently states the exact headline and definitions without importing the proof; its placeholder is intentional and is not imported by the solution. `Solution.lean` imports the actual proof. `HammingPublicationAudit.lean` prints the axiom dependencies. `HammingManuscriptCorollaries.lean` contains the dimension-only logarithmic bound and the dimension-one result. The fractional-support corollary is a written argument.

Use `lake exe cache get` and `lake build` to reproduce; run `lake env lean --trust=0 HammingPublicationAudit.lean` to inspect axiom dependencies. See `comparator.json` and `formalization.yaml` for exact registration scope. The historical proof is retained at commit df04e47e19774dde100cfc12b4ec51a207a5ee6a (Lean 4.31.0-rc1); this release migrates it to the supported current toolchain. No external registry acceptance is claimed.

Lean sources licensed under Apache-2.0.
