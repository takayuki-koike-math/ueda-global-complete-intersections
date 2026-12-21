# Ueda-type linearization of global complete intersections in compact Kähler manifolds

This repository contains supplementary Lean 4 code for the manuscript *Ueda-type linearization of global complete intersections in compact Kähler manifolds* by Takayuki Koike and Masakazu Takakura. The manuscript is the primary reference for the mathematics.

OpenAI Codex generated the Lean code from the manuscript and the author's guidance. ChatGPT and Codex helped prepare the documentation. The checks below concern the formal statements. Their correspondence with the manuscript requires mathematical review.

## From the manuscript to the code

**Proposition 4.1.** A meromorphic section in a flat frame has a Laurent principal part $P_j$ and a constant term $h_j$. When the differences on overlaps vanish to first order along the divisor, the estimate is

$$
\|h\|_{\mathcal U}\le C\,\|P\|_{\mathcal U\times S^1_\rho}
$$

with the same $C$ and $\rho$ for every nontrivial unitary flat line bundle and every positive pole order. The [Lean theorem](lean/Proposition41Framed.lean) proves the estimate in parallel frames on the fixed adapted cover. [Mathematical inputs](#mathematical-inputs) · [Manuscript mapping](MANUSCRIPT_MAPPING.md) · [日本語の案内](FORMALIZATION_INDEX_JA.md)

| Manuscript | What the code establishes | Lean source |
| --- | --- | --- |
| §4, Laurent expansion | Normal division recovers the coefficients and the positive-order remainder from the holomorphic numerator. | [LaurentDivideChart](lean/LaurentDivideChart.lean) · [LaurentDivideSections](lean/LaurentDivideSections.lean) |
| Lemma 4.3 | Cotangent coordinates transform by the complex Jacobian and restrict by the derivative of the inclusion. | [CotangentFiber](lean/CotangentFiber.lean) · [ProductFormRead](lean/ProductFormRead.lean) |
| Step 1, twisted forms | The smooth bundle of forms, its local Gram integrals, both differentials and the two wedge actions determine the local systems. | [FrameCoordinates](lean/FrameCoordinates.lean) · [LocalOperatorsFromForms](lean/LocalOperatorsFromForms.lean) |
| Step 2, regularization | The order-one overlap bound gives a holomorphic difference quotient. The given local equation becomes a transverse coordinate. | [AmbientQuotient](lean/AmbientQuotient.lean) · [IdealSubmersion](lean/IdealSubmersion.lean) · [DivisorGerm](lean/DivisorGerm.lean) |
| Step 3, contradiction | Stokes' theorem and the residue pairing compare the two limits on a fixed tube. | [AxisFormLimits](lean/AxisFormLimits.lean) · [CompactStokes](lean/CompactStokes.lean) |
| Proposition 4.1 | The proof chooses a single pair of constants for all framed meromorphic data and respects the prescribed radius cap. | [Proposition41Framed](lean/Proposition41Framed.lean) |

After compiling the modules, add their output directory to `LEAN_PATH` and inspect the assumptions of the theorem with

```lean
import Proposition41Framed

#check KT3.LaurentFamily.proposition_4_1
#print axioms KT3.LaurentFamily.proposition_4_1
```

The theorem chooses $C>0$ and $0<\rho\leq\rho_0$ before quantifying over [parallel frames and local sections](lean/FramedSections.lean). The [suprema](lean/ProductSupremum.lean) allow infinity on open sets. If the principal part has finite norm, the theorem also gives finiteness and the real-valued inequality for the constant term.

## Mathematical inputs

The proof uses the elliptic estimates, regularity and orthogonal decomposition of [ANNS](https://github.com/takayuki-koike-math/anns-lean) Chapter I §8, the Dolbeault complex and integral pairings of Chapter III, and the Riemann extension theorem in the Oka library.

The proof constructs the [induced Kähler metric](lean/InducedMetric.lean), cotangent formulas and [twisted Dolbeault operators](lean/LocalOperatorsFromForms.lean). It uses the adapted charts, ideal frames and their extensions from the local setup. The normal bundle and the nonextension condition are expressed in Čech coordinates. The [proof map](MANUSCRIPT_MAPPING.md) records the precise scope and the remaining comparisons with the intrinsic bundle formulation.

## Reproducing the checks

Use Python 3.10 or later. The following command checks the source hashes and audit list without downloading dependencies.

```sh
python3 verify.py --check
```

To compile the sources, use Linux or WSL and Lean `4.37.0-rc1` as specified in [lean-toolchain](lean-toolchain). Set `LEAN_PATH` to the prebuilt module trees of the libraries below and their transitive dependencies. The verifier expects those libraries to be installed separately.

| Library | Reference version |
| --- | --- |
| [ANNS and Oka](https://github.com/takayuki-koike-math/anns-lean/tree/db020a5a968b6ebe8f1978a375ecc6f6dd8630af) | v0.67.0 |
| [SiegelMajorant and UedaTypeLinearization](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects) | Round 84 |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) | ANNS dependency revision |

```sh
python3 verify.py
```

The [verifier](verify.py) compiles in dependency order and checks every declaration listed in [Audit.lean](Audit.lean). The optional `LEAN` environment variable selects the executable. The latest incremental check loaded **619 modules** and verified **1,905 axiom reports**. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Manuscript checksums

These SHA-256 digests identify the v5 files used for this checkpoint. The manuscript files are kept separately.

| File | SHA-256 |
| --- | --- |
| Manuscript PDF | `b73723186094e6724cbe7315349a5e4b68ab93c3a05f7671b0a865ee60cf62f8` |
| TeX source | `1878d157377d354cf2c440fb2194a30f2647ec379ddc0f9fdd38f4005eca4715` |

## Funding

The manuscript acknowledges support for Takayuki Koike from JSPS KAKENHI Grant Number JP23K03119 and for Masakazu Takakura from JST SPRING, Japan Grant Number JPMJSP2156.

The Lean formalization also acknowledges support from MEXT Supporting Pioneering Research through AI for 1,000 Discovery challenges Program (SPReAD) Japan Grant Number JPMXP1726263378.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses.
