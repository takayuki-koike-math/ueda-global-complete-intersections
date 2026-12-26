# Ueda-type linearization of global complete intersections in compact Kähler manifolds

This repository contains supplementary Lean 4 code for Takayuki Koike and Masakazu Takakura’s preprint *Ueda-type linearization of global complete intersections in compact Kähler manifolds* ([arXiv:2612.34962](https://arxiv.org/abs/2612.34962)). The paper is the primary reference for the mathematical statements and proofs.

The Lean formalization follows the main proof strategy of the paper. Takayuki Koike discussed the argument and the background results it uses with ChatGPT and Codex. OpenAI Codex generated the Lean code from the completed manuscript and Koike’s guidance. ChatGPT helped prepare the documentation. When this supplement was prepared, Koike could not yet read Lean code independently and relied on reports from ChatGPT and Codex about their checks of the formal statements and proofs.

## From the manuscript to the code

**Theorem 1.1.** Let $X$ be a connected compact Kähler manifold and $L$ a holomorphic line bundle on $X$. Suppose that the common zero set $Y$ of $r>0$ global holomorphic sections of $L$ is smooth, connected and of positive dimension, and that the sections vanish transversely along $Y$. If $L|_Y$ is unitary flat and $(Y,X)$ has infinite type, then $L$ is unitary flat on a neighborhood of $Y$.

The Lean statements of Theorem 1.1 and Corollaries 1.2 and 1.3 take the geometric data as inputs. **They require no additional background theorem as an argument.** For instance, [the argument in Section 4](MANUSCRIPT_MAPPING.md#theorem-dependencies) supplies the hypersurface assertion used in Proposition 3.1.

[All numbered statements](MANUSCRIPT_MAPPING.md#numbered-statements) · [Proofs and hypotheses](MANUSCRIPT_MAPPING.md) · [Reproducing the checks](#reproducing-the-checks) · [日本語の案内](FORMALIZATION_INDEX_JA.md)

| Paper | Conclusion under the paper’s hypotheses | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | Unitary flatness near the complete intersection, with codimension deduced from transversality. | [`KT3.CI.main_linearization_of_transverse`](lean/CINormalFormula.lean) |
| Corollary 1.2 | For a smooth closed hypersurface of infinite type with unitary flat normal line, the divisor line is unitary flat near the hypersurface. | [`KT3.CI.corollary_1_2`](lean/Corollary12.lean) |
| Corollary 1.3 | The anticanonical bundle of the blow-up is semipositive for every point of the given transverse intersection curve. | [`KT3.CI.corollary_1_3_of_curve`](lean/Corollary13Curve.lean) |
| Corollary 1.3, choice of members | The numerical hypotheses give a nonempty open dense family of tuples in the complex topology. | [`KT3.CI.corollary_1_3_complete`](lean/Corollary13Complete.lean) |
| Corollary 5.1 | The metric has semipositive curvature everywhere and is flat near the common zero set. | [`KT3.CI.main_semipositive`](lean/MainSemipositive.lean) |

**Corollary 1.3** starts with a smooth projective variety of dimension $n\ge 2$ and an ample line bundle $F$ with $K^{-1}\cong F^{\otimes(n-1)}$ and top self-intersection one. The first entry takes a transverse intersection of $n-1$ members, a point on it and blow-up coordinates. The second also chooses general members and the coordinates. Both give semipositivity for **every** point of the curve.

To read the statements in Lean, open [Inspect.lean](Inspect.lean) after building the project. For example, the following commands display the hypotheses of Theorem 1.1 and the axioms used by its proof.

```lean
import CINormalFormula

#check KT3.CI.main_linearization_of_transverse
#print axioms KT3.CI.main_linearization_of_transverse
```

## How the proof is organized

1. For a pair of infinite type with $L|_Y$ non-torsion, [Lemma 2.4](lean/Lemma24Ambient.lean) gives unique formal inverse coefficients on a fixed adapted cover. The systems witnessing infinite type may use a different cover at each order.
2. [Proposition 3.1](lean/CanonicalReduction.lean) reduces the problem to Corollary 1.2, stated using the canonical divisor section. In the [Lean proofs](MANUSCRIPT_MAPPING.md#theorem-dependencies), Section 4 supplies the required hypersurface result. Theorem 1.1 and Corollary 1.2 both use it, and neither invokes the other. In the non-torsion case, convergence on [compact slices](lean/SliceCompact.lean) gives a common polydisc of convergence in the original normal variables. The [torsion case](lean/K2Torsion.lean) uses a normalized inverse.
3. When no positive power of the normal line extends to a unitary flat line on $X$, [Proposition 4.1](lean/Proposition41Geometric.lean) bounds the constant terms of local meromorphic sections by their principal parts. Their differences in parallel frames must vanish to at least first order along $Y$. The bound is uniform in the nontrivial unitary flat coefficient line and the pole order. [The convergence proof](lean/Section4InfiniteType.lean) uses this estimate. [The extending-power case](MANUSCRIPT_MAPPING.md#the-extending-power-case) is treated separately.
4. [Section 5](lean/MainSemipositive.lean) constructs a semipositive metric. For the del Pezzo application, [Lemma 5.2 and Proposition 5.3](lean/DPFlagResults.lean) give the vanishing and global generation used in the torsion case.

The [manuscript mapping](MANUSCRIPT_MAPPING.md) explains the conventions for infinite type and the normal bundle, how cited results enter the proof, and where the Lean argument differs from the exposition. The supplement formalizes the results needed here. It does not cover the full scope of each reference.

## Reproducing the checks

Use Linux or WSL with Git, Python 3.10 or later and [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) selects Lean `4.37.0-rc1`. The [only direct Lake dependency](lakefile.toml) is [ANNS v0.89.0](https://github.com/takayuki-koike-math/anns-lean/tree/113fc6c5c06e11cce6272a2432dfe3c3284423e9) at `113fc6c5c06e11cce6272a2432dfe3c3284423e9`. The [manifest](lake-manifest.json) also pins mathlib.

ANNS supplies Oka, [the shared modules from the singular-curve project](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/docs/UEDA_SOURCES.md) and [Siegel's majorant estimate](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterII/Siegel/GeneralMajorantConvergence.lean). There is no need to install a second copy of these libraries. The [nine-point blowup example](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/docs/papers/nine/NinePoint.lean) uses this paper's results in a separate application. The ANNS library and the proofs here do not import that example.

```sh
git clone https://github.com/takayuki-koike-math/ueda-global-complete-intersections.git
cd ueda-global-complete-intersections
python3 verify.py --check
export LEAN_NUM_THREADS=4
lake exe cache get
lake build PaperImports
LEAN_NUM_THREADS=1 lake env python3 verify.py -j 2 --output .build/lean
lake env sh -c 'LEAN_PATH="$PWD/.build/lean:$LEAN_PATH" lean Inspect.lean'
```

- **Check the source files.** `--check` checks the ANNS pin in the manifest, source hashes, imports and audit list offline. It checks for import cycles and verifies that the modules proving Theorem 1.1 and Corollary 1.2 do not import each other, even indirectly. It does not run Lean.
- **Build the dependencies.** The cache supplies mathlib. Lake compiles the dependencies listed in [PaperImports.lean](PaperImports.lean). This first build can take several hours. On a machine with limited memory, reduce `LEAN_NUM_THREADS` and use `-j 1`.
- **Check the Lean proofs.** [verify.py](verify.py) compiles all 1,367 project modules in dependency order, then runs the 4,160 axiom checks in [Audit.lean](Audit.lean). The reports are saved in `.build/audit.log`. The last command prints types and sample axiom reports. For another clean run, choose a new output directory or omit `--output` to use a temporary directory.

**Checks with ANNS v0.89.0.** Using the compiled dependencies, we rebuilt all 1,367 paper modules and ran the 4,160 axiom checks. Each report used only the standard axioms listed below or none. The public declaration types matched the previous build. We also checked the proof dependencies of Theorem 1.1 and Corollary 1.2. Both use `KT3.CI.non_torsion_extension` and neither uses the other. The [nine-point example](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/docs/papers/nine/NinePoint.lean) compiled separately against the rebuilt modules.

A successful run ends with `Verified 1367 modules and 4160 axiom reports.` The verifier treats warnings in the paper modules as errors. When moving from the previous dependency set, use a fresh checkout so that Lean cannot load modules built against the old libraries.

The audit allows only `propext`, `Classical.choice` and `Quot.sound`. It checks the axioms used by the listed declarations. To judge how the formal statements correspond to the paper, compare their hypotheses and conclusions in [Inspect.lean](Inspect.lean) with the [numbered statements](MANUSCRIPT_MAPPING.md#numbered-statements).

## Funding

The manuscript acknowledges support for Takayuki Koike from JSPS KAKENHI Grant Number JP23K03119 and for Masakazu Takakura from JST SPRING, Japan Grant Number JPMJSP2156.

The Lean formalization also acknowledges support from MEXT Supporting Pioneering Research through AI for 1,000 Discovery challenges Program (SPReAD) Japan Grant Number JPMXP1726263378.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses.
