# Fuglede's conjecture for three prime squares

Author: 鼠田源五郎. The accompanying full manuscript and original Lean proof-source release are [Zenodo v4, DOI 10.5281/zenodo.25660455](https://doi.org/10.5281/zenodo.25660455).

For every triple of distinct primes (including 2), every nonempty subset of the cyclic group of order p²q²r² admits an ordinary Fourier spectrum if and only if it tiles by translations. The result has no restriction on cardinality or relative prime sizes. It does not assert arbitrary exponents.

This standalone verification candidate is a module-format migration of the exact transitive local source dependency closure of the original Batch79 proof. The original integrated Lean build succeeded with only the standard axioms. All original proof bodies were retained; legacy imports were converted to Lean's module system with public imports and exposed sections where needed. `MODULE_MIGRATION.json` lists the migrated files. `Challenge.lean` gives the literal theorem using only Mathlib definitions. `Solution.lean` bridges this statement to the original actual theorem `PaqBRC.SquareBatch79C2.cyclic_spectral_iff_tiles79`. `Challenge.lean` has a deliberate placeholder as PALOMAR requires to compare the statement. The solution and its substantive proof closure contain no placeholder proofs. The migrated snapshot is to be independently checked, and no previous Palomar passage is claimed.

## Reproduce locally

Lean 4.35.0; pinned Mathlib and dependencies in `lake-manifest.json`. `lake exe cache get`, then `lake build Solution`. Use the Palomar Comparator configuration to check the independent challenge against the solution and the permitted standard axioms.

The original mathematical exposition uses exact digit reductions, Fourier projections, true common-complement lifts, and cyclotomic coefficients. The reverse direction uses the CRT and CM construction. See the preprint for the full proof, mathematical sources, and correspondence with the formalized branch tree. This proof and formalization were developed with substantial AI assistance under the author's direction. The source snapshot is CC-BY-4.0; existing vendored third-party files retain their original notices and licence (in particular the UyarCyclic Apache-2.0 code).
