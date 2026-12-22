# Ueda-type linearization of global complete intersections in compact Kähler manifolds

This repository contains supplementary Lean 4 code for Takayuki Koike and Masakazu Takakura’s preprint *Ueda-type linearization of global complete intersections in compact Kähler manifolds* ([arXiv:2612.34962](https://arxiv.org/abs/2612.34962)). The paper is the primary reference for the mathematical statements and proofs.

The Lean formalization follows the main proof strategy of the paper. Takayuki Koike discussed the argument and the background results it uses with ChatGPT and Codex. OpenAI Codex generated the Lean code from the completed manuscript and Koike’s guidance. ChatGPT helped prepare the documentation. When this supplement was prepared, Koike could not yet read Lean code independently and relied on reports from ChatGPT and Codex about their checks of the formal statements and proofs.

## From the manuscript to the code

**Theorem 1.1** concerns a smooth connected complete intersection $Y$ of positive dimension in a connected compact Kähler manifold $X$. The defining sections of a single line bundle $L$ vanish transversely along $Y$. If $L|_Y$ is unitary flat and the pair $(Y,X)$ has infinite type, then $L$ is unitary flat on a neighborhood of $Y$.

The Lean statements of Theorem 1.1 and Corollaries 1.2 and 1.3 take the geometric data as inputs. **They require no additional background theorem as an argument.** For instance, the proof of Theorem 1.1 supplies the hypersurface assertion used in Proposition 3.1.

[All numbered statements](MANUSCRIPT_MAPPING.md#numbered-statements) · [Proofs and hypotheses](MANUSCRIPT_MAPPING.md) · [Reproducing the checks](#reproducing-the-checks) · [日本語の案内](FORMALIZATION_INDEX_JA.md)

| Paper | Conclusion or construction | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | Unitary flatness near the complete intersection, with codimension deduced from transversality. | [`KT3.CI.main_linearization_of_transverse`](lean/CINormalFormula.lean) |
| Corollary 1.2 | The divisor line of a smooth hypersurface is unitary flat near the hypersurface. | [`KT3.CI.corollary_1_2`](lean/Corollary12.lean) |
| Corollary 1.3 | The anticanonical bundle of the blow-up is semipositive for every point of the given transverse intersection curve. | [`KT3.CI.corollary_1_3_of_curve`](lean/Corollary13Curve.lean) |
| Corollary 1.3, choice of members | The numerical hypotheses give a nonempty open dense family of tuples in the complex topology. | [`KT3.CI.corollary_1_3_complete`](lean/Corollary13Complete.lean) |
| Corollary 5.1 | The metric has semipositive curvature everywhere and is flat near the common zero set. | [`KT3.CI.main_semipositive`](lean/MainSemipositive.lean) |

For Corollary 1.3, the two entries separate the choice of general members from the assertion for **every** point of the resulting curve. The second entry also chooses a blow-up chart at that point.

To read the statements in Lean, open [Inspect.lean](Inspect.lean) after building the project. For example, the following commands display the hypotheses of Theorem 1.1 and the axioms used by its proof.

```lean
import CINormalFormula

#check KT3.CI.main_linearization_of_transverse
#print axioms KT3.CI.main_linearization_of_transverse
```

## How the proof is organized

1. [Formal corrections](lean/Lemma24Ambient.lean) in §2 give a unique family of coefficients when the restricted line is non-torsion. Each order of infinite type may use a different cover.
2. [Proposition 3.1](lean/CanonicalReduction.lean) reduces the problem to Corollary 1.2, stated using the canonical divisor section. In the non-torsion case, convergence on [compact slices](lean/SliceCompact.lean) gives a common convergence radius in all normal directions. The [torsion case](lean/K2Torsion.lean) uses a normalized inverse.
3. [Proposition 4.1](lean/Proposition41Geometric.lean) bounds the constant terms of local meromorphic sections by their principal parts. The constants are uniform in the nontrivial flat coefficient line and the pole order. [The convergence argument](lean/Section4InfiniteType.lean) uses this estimate when no positive power of the normal line extends. [The extending-power case](MANUSCRIPT_MAPPING.md#the-extending-power-case) is proved separately.
4. [Section 5](lean/MainSemipositive.lean) constructs a semipositive metric. For the del Pezzo application, [Lemma 5.2 and Proposition 5.3](lean/DPFlagResults.lean) give the vanishing and global generation used in the torsion case.

The [manuscript mapping](MANUSCRIPT_MAPPING.md) explains the conventions for infinite type and the normal bundle, how cited results enter the proof, and where the Lean argument differs from the exposition. The supplement formalizes the results needed here. It does not cover the full scope of each reference.

## Reproducing the checks

Use Linux or WSL with Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) selects Lean `4.37.0-rc1`. The [Lake manifest](lake-manifest.json) fixes the revisions of [ANNS and Oka](https://github.com/takayuki-koike-math/anns-lean/tree/db020a5a968b6ebe8f1978a375ecc6f6dd8630af), [SiegelMajorant and UedaTypeLinearization](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/93f9337745c16a3e8a3b735a3163d0e5160443fc/LeanProjects) and mathlib.

```sh
git clone https://github.com/takayuki-koike-math/ueda-global-complete-intersections.git
cd ueda-global-complete-intersections
python3 verify.py --check
export LEAN_NUM_THREADS=4
lake exe cache get
lake build PaperImports
lake env python3 verify.py -j 2 --output .build/lean
lake env sh -c 'LEAN_PATH="$PWD/.build/lean:$LEAN_PATH" lean Inspect.lean'
```

- **Check the source files.** `--check` verifies the hashes, imports and audit list offline. It does not run Lean.
- **Build the dependencies.** The cache supplies mathlib. Lake compiles the dependencies listed in [PaperImports.lean](PaperImports.lean). This first build can take several hours. On a machine with limited memory, reduce `LEAN_NUM_THREADS` and use `-j 1`.
- **Verify the paper.** [verify.py](verify.py) compiles all 1,367 project modules in dependency order, then runs the 4,160 axiom checks in [Audit.lean](Audit.lean). The last command prints types and sample axiom reports. For another clean run, choose a new output directory or omit `--output` to use a temporary directory.

A successful verification ends with `Verified 1367 modules and 4160 axiom reports.` The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit concerns the formal statements. Comparing those statements with the paper requires mathematical judgment.

## Funding

The manuscript acknowledges support for Takayuki Koike from JSPS KAKENHI Grant Number JP23K03119 and for Masakazu Takakura from JST SPRING, Japan Grant Number JPMJSP2156.

The Lean formalization also acknowledges support from MEXT Supporting Pioneering Research through AI for 1,000 Discovery challenges Program (SPReAD) Japan Grant Number JPMXP1726263378.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses.
