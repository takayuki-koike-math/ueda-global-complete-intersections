# Ueda theory and global complete intersections

This repository contains a Lean 4 formalization in progress. It is private during development. The manuscript, research notes and build caches are kept separately.

## Mathematical status

The principal target is Proposition 4.1. The proof of the uniform estimate in [MetricEstimate](lean/MetricEstimate.lean) is conditional. Its hypotheses include analytic and geometric realizations of the twisted complexes and of the forms on tubes.

- [PatchRule](lean/PatchRule.lean) derives the residue of the local generator with the differential of the defining equation in the first slot.
- [MetricExponential](lean/MetricExponential.lean) gives local smooth normal coordinates over a uniform disk. [MetricSides](lean/MetricSides.lean) identifies the two Stokes boundaries.
- [MetricTubes](lean/MetricTubes.lean) and [MetricCircle](lean/MetricCircle.lean) specify the data required for the integral comparisons.
- [NormalCover](lean/UniformOriented.lean) constructs finitely many positive normal panels with a uniform radius. [MetricOrientation](lean/MetricOrientation.lean) controls the polar Jacobian on each panel.
- [CompactField](lean/CompactField.lean) builds a local field on a compact piece given the first normal jet and the horizontal velocities. [MovingIntegral](lean/MovingIntegral.lean) proves signed integral limits for the local pole coefficients.
- Global comparison of the panels, the integral formulas for the ambient forms and the realization of the twisted family remain open.
- [Audit](Audit.lean) lists the compiled modules and the declarations checked for axioms.

## Checking the proofs

Use the Lean version in `lean-toolchain` and Python 3.10 or later. The verifier uses prebuilt dependencies. Provide the directories containing their compiled module trees in `LEAN_PATH`, including the transitive packages of mathlib. It makes no downloads.

| Library | Reference version |
| --- | --- |
| [ANNS and Oka](https://github.com/takayuki-koike-math/anns-lean/tree/db020a5a968b6ebe8f1978a375ecc6f6dd8630af) | v0.67.0 |
| [SiegelMajorant and UedaTypeLinearization](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects) | Round 84 |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) | ANNS dependency revision |

Run `python3 verify.py --check` to check the source inventory and audit list without Lean. Run `python3 verify.py` to compile the modules serially in dependency order and check every axiom report. The build goes to `.build/`. The optional `LEAN` environment variable selects the Lean executable. This is a source checkpoint with a separate dependency setup. A self-contained Lake distribution is still pending.

The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`. It is a consistency check on the proof files. In particular, conditional results retain all mathematical hypotheses shown in their statements.
