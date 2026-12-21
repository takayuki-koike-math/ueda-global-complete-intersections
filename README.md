# Ueda-type linearization of global complete intersections in compact Kähler manifolds

This repository contains supplementary Lean 4 code for the manuscript *Ueda-type linearization of global complete intersections in compact Kähler manifolds* by Takayuki Koike and Masakazu Takakura. The manuscript is the primary reference for the mathematics. The repository is private while the formalization is in progress.

OpenAI Codex generated the Lean code from the manuscript and the author's guidance. ChatGPT and Codex helped prepare the documentation. The checks below concern the formal statements. Their correspondence with the manuscript requires mathematical review.

## From the manuscript to the code

**The current target is Proposition 4.1.** A meromorphic section in a flat frame has a Laurent principal part $P_j$ and a constant term $h_j$. When the differences on overlaps vanish to first order along the divisor, the goal is an estimate

$$
\|h\|_{\mathcal U}\le C\,\|P\|_{\mathcal U\times S^1_\rho}
$$

with the same $C$ and $\rho$ for every nontrivial unitary flat line bundle and every positive pole order. The [current theorem](lean/AllSections.lean) establishes the bound **conditionally** for all flat cocycles and meromorphic data in the formal model. [Remaining mathematical inputs](#mathematical-inputs) · [Manuscript mapping](MANUSCRIPT_MAPPING.md) · [日本語の案内](FORMALIZATION_INDEX_JA.md)

| Manuscript | What the code establishes | Lean source |
| --- | --- | --- |
| §4, Laurent expansion | Normal division recovers the coefficients and the positive-order remainder from the holomorphic numerator. | [LaurentDivideChart](lean/LaurentDivideChart.lean) · [LaurentDivideSections](lean/LaurentDivideSections.lean) |
| Step 1, twisted forms | Local frames identify smooth sections with bundle-valued forms and determine the metric and the integral pairing. | [SobolevForms](lean/SobolevForms.lean) · [SobolevMatchMetric](lean/SobolevMatchMetric.lean) |
| Step 2, regularization | The order-one overlap bound gives a holomorphic difference quotient. The given local equation becomes a transverse coordinate. | [AmbientQuotient](lean/AmbientQuotient.lean) · [IdealSubmersion](lean/IdealSubmersion.lean) · [DivisorGerm](lean/DivisorGerm.lean) |
| Step 3, contradiction | Stokes' theorem and the residue pairing compare the two limits on a fixed tube. | [AxisFormLimits](lean/AxisFormLimits.lean) · [CompactStokes](lean/CompactStokes.lean) |
| Proposition 4.1 | The conditional estimate combines these steps for a family of Laurent coefficients. | [AllSections](lean/AllSections.lean) |

After compiling the modules, add their output directory to `LEAN_PATH` and inspect the assumptions of the theorem with

```lean
import AllSections

#check KT3.LaurentFamily.uniform_all_sections
#print axioms KT3.LaurentFamily.uniform_all_sections
```

For the precise quantifiers, [`ProductCover.Bound`](lean/ProductInput.lean) takes the two constants as parameters. A datum then specifies a cocycle of nonzero class, a positive pole cap and local meromorphic sections. The premise `CircleBound` permits any nonnegative upper bound on the principal parts on the circle.

## Mathematical inputs

The proof uses the elliptic estimates, regularity and orthogonal decomposition of [ANNS](https://github.com/takayuki-koike-math/anns-lean) Chapter I §8, the Dolbeault complex and integral pairings of Chapter III, and the Riemann extension theorem in the Oka library.

The theorem retains the manuscript’s nonextension condition. It constructs the [family of all local data](lean/ProductFamily.lean) from [meromorphic sections](lean/ProductInput.lean) in adapted charts. This includes the common transverse radii and the identification of the Laurent coefficients. The proof still assumes the geometric realization of the charts and ideal frames, the cotangent formulas, the bundle frames and the local operator formulas. The [proof map](MANUSCRIPT_MAPPING.md) distinguishes these hypotheses from the constructions already checked.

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

The [verifier](verify.py) compiles in dependency order and checks every declaration listed in [Audit.lean](Audit.lean). The optional `LEAN` environment variable selects the executable. The latest incremental check loaded **576 modules** and verified **1,801 axiom reports**. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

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
