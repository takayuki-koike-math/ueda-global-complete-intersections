# Ueda-type linearization of global complete intersections in compact Kähler manifolds

This repository contains supplementary Lean 4 code for [*Ueda-type linearization of global complete intersections in compact Kähler manifolds*](https://arxiv.org/abs/2612.34962) by Takayuki Koike and Masakazu Takakura. The preprint [arXiv:2612.34962v1](https://arxiv.org/abs/2612.34962v1) is the primary reference for the mathematics.

OpenAI Codex generated the Lean code from the manuscript and the author's guidance. ChatGPT and Codex helped prepare the documentation. The checks below concern the formal statements. Their correspondence with the manuscript requires mathematical review.

## Main theorem

[**KT3.CI.main_linearization**](lean/MainLinearization.lean) proves unitary flatness of the original line bundle on an open neighborhood of the common zero set. The companion theorem `main_linearization_inside` chooses that neighborhood inside any prescribed one.

The [transverse sections](lean/CITransverse.lean) vanish along the closed submanifold $Y$, and [NoOtherZeros](lean/SliceZero.lean) imposes the converse inclusion. [main_linearization_of_transverse](lean/V6Normal.lean) derives the codimension from these conditions. The same module identifies the holomorphic normal bundle with the direct sum of the restricted lines. The proof takes [infinite type](lean/CIFrames.lean) at every positive order and unitary flatness of the restricted line as hypotheses. It proves the [hypersurface assertion used for the slices](lean/CLPTExtension.lean) internally.

```lean
import MainLinearization

#check KT3.CI.main_linearization
#print axioms KT3.CI.main_linearization
```

## Semipositivity and applications

[**Corollary 5.1**](lean/MainSemipositive.lean) follows from the same assumptions as the main theorem. The metric has positive semidefinite Chern curvature everywhere and vanishing curvature on a neighborhood of the common zero set.

[**Corollary 1.3**](lean/Corollary13Complete.lean) starts with the degree-one del Pezzo polarization in any dimension $n\ge 2$. It gives a nonempty open dense family of tuples in the product of $n-1$ copies of the complete linear system, in the complex topology. For every point $q$ of the resulting curve it constructs a smooth Hermitian metric with semipositive Chern curvature on the anticanonical bundle of the point blow-up. [The version for a given transverse curve](lean/Corollary13Curve.lean) applies directly to the curve in the statement.

[**Choosing the members in §2.1**](MANUSCRIPT_MAPPING.md#geometric-inputs-to-the-del-pezzo-application). The proof derives [the unique base point and smoothness of every fundamental divisor there](lean/DPTAll.lean), the smooth degree-one case of [Kuznetsov and Prokhorov, Proposition 2.2(ii)](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=9385&wshow=paper). The [threefold calculation](lean/DPTThreefold.lean) uses linear growth after the first two equations. The [argument in arbitrary dimension](lean/DPTInduction.lean) proves injectivity of multiplication modulo all preceding equations. [Lemma 5.2 and Proposition 5.3](lean/DPFlagResults.lean) supply vanishing and global generation in the torsion case.

## From the manuscript to the code

**Proposition 4.1.** A meromorphic section in a flat frame has a Laurent principal part $P_j$ and a constant term $h_j$. When the differences on overlaps vanish to first order along the divisor, the estimate is

$$
\|h\|_{\mathcal U}\le C\,\|P\|_{\mathcal U\times S^1_\rho}
$$

with the same $C$ and $\rho$ for every nontrivial unitary flat line bundle and every positive pole order. The [fixed-cover theorem](lean/Proposition41Geometric.lean) applies to the adapted coordinates of §2.3. The [intrinsic theorem](lean/Proposition41Intrinsic.lean) constructs such a cover from the geometric hypotheses, supplies flat extensions and parallel frames, and proves the estimate on that cover.

**Lemma 2.4.** The [ambient theorem](lean/Lemma24Ambient.lean) starts with transverse global sections of a line bundle whose restriction to $Y$ is unitary flat. It chooses a finite product cover in any prescribed neighborhood of $Y$. The cover and the flat frames witnessing [infinite type](lean/CIFrames.lean) may vary with the order. The [transfer theorem](lean/CIAmbientTransfer.lean) preserves the prescribed jets on every mixed overlap.

If the restricted line is non-torsion, there is a unique family of holomorphic coefficients for the inverse series. For every $m\ge0$, the inverse of the truncation through degree $m+1$ exists on [open subsets of the chosen products](lean/CISelectedJets.lean) and glues modulo $\mathcal I_Y^{m+2}$. The coefficients extend across the closures of the base patches. This statement holds in every positive codimension.

**Proposition 3.1.** [The reduction in every positive codimension](lean/Proposition31Complete.lean) assumes the hypersurface corollary. For a non-torsion restriction, [the slice argument](lean/Section3Linearization.lean) uses inverse germs on [compact slices](lean/SliceCompact.lean) to prove convergence in all normal variables. For a finite-order restriction, [a normalized inverse](lean/K2Torsion.lean) gives the local equations used in Section 2, where the manuscript cites [K2, Theorem 1.1(ii)](https://arxiv.org/pdf/1606.01837). The proof treats the common scalar transitions of this complete intersection. The [unitary frames](lean/LinearGluing.lean) give flatness on a neighborhood of $Y$ inside any prescribed neighborhood.

**Hypersurface case.** [Section 4](lean/LinearSectionFour.lean) treats nonextension and [finite order](lean/K2Hypersurface.lean) covers a torsion normal line. When a positive power of a non-torsion normal line extends, the manuscript invokes [CLPT, Theorem 4.4](https://arxiv.org/pdf/1512.06623#page=16). [The Lean proof](lean/CLPTExtension.lean) derives the consequence needed here using small flat twists, lifting and local roots. [Proof and scope](MANUSCRIPT_MAPPING.md#the-extending-power-case).

**Application in §§4.1 and 4.3.** In the hypersurface case, [the combined theorem](lean/Section4InfiniteType.lean) chooses the cover and a positive radius using Proposition 4.1. Assuming infinite type on that cover, it constructs the unique coefficients, proves absolute and uniform convergence, and obtains [holomorphic defining functions](lean/CorrectionDefining.lean) satisfying $t_{jk}u_k=u_j$ on the smaller overlaps. The solution [realizes every finite jet](lean/JetRealization.lean).

[Mathematical inputs](#mathematical-inputs) · [Manuscript mapping](MANUSCRIPT_MAPPING.md) · [日本語の案内](FORMALIZATION_INDEX_JA.md)

| Manuscript | What the code establishes | Lean source |
| --- | --- | --- |
| Corollary 1.2 | The closed embedding supplies the divisor line and the transverse defining section. | [corollary_1_2](lean/V6Hypersurface.lean) |
| §2.1, Example 2.1 | Blowing up a point of the curve off the eight exceptional curves gives nine distinct plane centers. The corrected line is anticanonical. | [example_2_1](lean/V6Surface.lean) |
| §2.2, Lemma 2.2 | One smooth unit frame gives both operator formulas. The small parameter is unique and tends to zero in the fixed metric. | [lemma_2_2](lean/V6Lemma22.lean) · [Picard topology](lean/V6Picard.lean) · [operators](lean/V6Gauge.lean) |
| Definition 2.3 | The largest attainable order exists precisely in the finite case. On a curve in a compact Kähler surface, Corollary 1.2 excludes class $\gamma$ under its hypotheses. | [definition_2_3](lean/V6FiniteType.lean) · [curve_classes](lean/V6CurveClasses.lean) |
| §2.3, any codimension | Transverse global sections give products with a common radius. The line frames match the flat structure on the base. | [CISelection](lean/CISelection.lean) · [CICommonRatio](lean/CICommonRatio.lean) |
| §2.3, hypersurface coordinates | Flat conormal frames lift to defining functions. Each becomes the last coordinate of an adapted holomorphic chart. | [FlatIdeal](lean/FlatIdeal.lean) · [IdealWindow](lean/IdealWindow.lean) · [FlatIdealConormal](lean/FlatIdealConormal.lean) |
| §2.3, cover and radii | A finite inner cover yields products extending past their closures, unitary phases on overlaps and common radii. | [Coordinates23](lean/Coordinates23.lean) · [IdealProductClosure](lean/IdealProductClosure.lean) · [IdealOverlapRadii](lean/IdealOverlapRadii.lean) |
| §2, normal line | The holomorphic tangent quotient is isomorphic to the restriction of the dual ideal line. Its class is the normalized Čech class. | [IntrinsicNormal](lean/IntrinsicNormal.lean) · [NormalCharacter](lean/NormalCharacter.lean) |
| §2, flat extension | A continuous retraction pulls back the locally constant class. A flat holomorphic line realizes the resulting class on the union. | [FlatLineExtension](lean/FlatLineExtension.lean) · [ProductFlatLift](lean/ProductFlatLift.lean) |
| §2.4, Ueda class | The degree $\mu+1$ term in the conormal frame represents the class. Its vanishing is equivalent to the prescribed single correction. | [representative](lean/V6Ueda.lean) · [sign](lean/V6InverseClass.lean) · [correction](lean/V6UedaStep.lean) |
| Lemma 3.2 | Regular directions form an open dense set. The first section cuts out $Y$ simply on the connected compact slice. | [SliceLocusDirections](lean/SliceLocusDirections.lean) · [SliceCompact](lean/SliceCompact.lean) |
| Proposition 3.1, restriction | One formal system restricts to all regular slices and preserves the gluing order. | [SliceSolutions](lean/SliceSolutions.lean) · [SliceIdentification](lean/SliceIdentification.lean) |
| Lemma 3.3 | Convergent germs in each direction give a common exponential bound and normal convergence. | [lemma_3_3](lean/V6Baire.lean) · [SliceGrowth](lean/SliceGrowth.lean) · [SliceConvergence](lean/SliceConvergence.lean) |
| §2 and Proposition 3.1, finite order | Normalize coefficients at a point in the trivial powers, bound all powers with one constant and construct the analytic inverse. | [K2Formal](lean/K2Formal.lean) · [K2Estimate](lean/K2Estimate.lean) · [K2Growth](lean/K2Growth.lean) · [K2Torsion](lean/K2Torsion.lean) |
| Proposition 3.1, linearization | The two inverse identities hold with varying base point. The unitary frames give the original sections their corrected coordinates. | [LinearHypersurface](lean/LinearHypersurface.lean) · [LinearInverse](lean/LinearInverse.lean) · [Proposition31Complete](lean/Proposition31Complete.lean) |
| §4, hypersurface corollary | Under nonextension, infinite type on varying covers gives flatness of the divisor line near the hypersurface. | [LinearProduct](lean/LinearProduct.lean) · [LinearDivisor](lean/LinearDivisor.lean) · [LinearSectionFour](lean/LinearSectionFour.lean) |
| §4.1, principal parts | The vanishing obstruction gives the correction and Proposition 4.1 bounds it for nontrivial coefficients. | [solve_estimate](lean/V6PrincipalEstimate.lean) |
| §4, pole sheaf | In a tensor frame the section has a holomorphic numerator. The order-one overlap relation is equivalent to vanishing of the numerator difference to order at least $\nu+1$. | [ProductPoleFrame](lean/ProductPoleFrame.lean) · [ProductPoleOverlap](lean/ProductPoleOverlap.lean) |
| §4, Laurent expansion | Normal division recovers the coefficients and the positive-order remainder from the holomorphic numerator. | [LaurentDivideChart](lean/LaurentDivideChart.lean) · [LaurentDivideSections](lean/LaurentDivideSections.lean) |
| Lemma 4.3 | Cotangent coordinates transform by the complex Jacobian and restrict by the derivative of the inclusion. | [CotangentFiber](lean/CotangentFiber.lean) · [ProductFormRead](lean/ProductFormRead.lean) |
| Step 1, twisted forms | The smooth bundle of forms, its local Gram integrals, both differentials and the two wedge actions determine the local systems. | [FrameCoordinates](lean/FrameCoordinates.lean) · [LocalOperatorsFromForms](lean/LocalOperatorsFromForms.lean) |
| §4.2, Step 1 | The Green operator depends smoothly on the parameter at every Sobolev order on a common neighborhood. | [green_4_1](lean/V6Green.lean) |
| Step 2, regularization | The order-one overlap bound gives a holomorphic difference quotient. The given local equation becomes a transverse coordinate. | [AmbientQuotient](lean/AmbientQuotient.lean) · [IdealSubmersion](lean/IdealSubmersion.lean) · [DivisorGerm](lean/DivisorGerm.lean) |
| Step 3, contradiction | Stokes' theorem and the residue pairing compare the two limits on a fixed tube. | [AxisFormLimits](lean/AxisFormLimits.lean) · [CompactStokes](lean/CompactStokes.lean) |
| Proposition 4.1 | The proof chooses a single pair of constants for all framed meromorphic data and respects the prescribed radius cap. | [Proposition41Intrinsic](lean/Proposition41Intrinsic.lean) · [Proposition41Geometric](lean/Proposition41Geometric.lean) |
| §§4.1 and 4.3, coefficient estimates | One majorant bounds every coefficient, including the first two explicit estimates. | [Section41Fixed](lean/Section41Fixed.lean) · [CorrectionBounds](lean/CorrectionBounds.lean) |
| §4.3, convergence and gluing | The series converges uniformly on a common closed disk. The inverse functions give generators of the ideal on one neighborhood of the hypersurface. | [Section41Intrinsic](lean/Section41Intrinsic.lean) · [CorrectionDefining](lean/CorrectionDefining.lean) |
| §5, flag | Multiplication and restriction give the short exact sequences for every integral power on the transformed flag. | [upper_flag_exact](lean/V6Flag.lean) |

After compiling the modules, add their output directory to `LEAN_PATH` and inspect the hypotheses and the order of the quantifiers with

```lean
import Lemma24Ambient
import MainLinearization
import Section4InfiniteType
import Corollary13Complete
import V6Parallel
import V6UedaStep
import V6Surface
import V6CurveClasses
import V6Flag
import V6PrincipalEstimate
import V6Green
import V6Normal
import V6Hypersurface
import V6Baire

#check KT3.CI.main_linearization_of_transverse
#check KT3.CI.Normal.normal_formula
#check KT3.CI.corollary_1_2
#check KT3.CI.lemma_2_2
#check KT3.CI.example_2_1
#check KT3.CI.definition_2_3
#check KT3.CI.curve_classes
#check KT3.CI.no_class_gamma
#check KT3.CI.Ueda.ueda_value
#check KT3.CI.Ueda.inverse_class
#check KT3.CI.Ueda.single_correction
#check KT3.CI.Principal.solve_estimate
#check KT3.LaurentFamily.green_4_1
#check KT3.CI.DP.Cut.flag_sequence
#check KT3.CI.DP.Down.upper_flag_exact
#check KT3.CI.lemma_3_3

#check KT3.CI.DP.Hilbert.all_cuts
#check KT3.CI.DP.Hilbert.point_of_numbers
#check KT3.CI.corollary_1_3_complete
#print axioms KT3.CI.corollary_1_3_complete

#check KT3.CI.coordinates_2_3
#check KT3.CI.Cover.ambient_transfer
#check KT3.CI.lemma_2_4_ambient
#print KT3.CI.InfiniteType
#print KT3.CI.Selection.AmbientConclusion
#print axioms KT3.CI.lemma_2_4_ambient
#check KT3.VectorJet.lemma_2_4_ideal_extended
#check KT3.SerreRestriction.StepTwo.ProductCover.lemma_2_4_hypersurface
#check KT3.LaurentFamily.section_4_from_infinite_type
#print KT3.VectorJet.IdealInfinite
#print KT3.VectorJet.IdealStages

#check KT3.CI.compact_slices
#check KT3.CI.section_3_slices
#print KT3.CI.Hypersurface
#print KT3.CI.Selection.ScalarInput
#print KT3.CI.Selection.Converges
#print KT3.CI.HypersurfaceAssertion
#check KT3.CI.proposition_3_1_nontorsion
#print KT3.CI.Selection.Realizes
#print KT3.CI.Cover.Linearized
#print KT3.CI.FlatOn
#check KT3.CI.Selection.torsion_realization
#print KT3.CI.TorsionDivisorInput
#check KT3.CI.torsion_divisor_input
#check KT3.CI.linearization_finite_order
#check KT3.CI.proposition_3_1_complete
#check KT3.CI.hypersurface_nonextension
#check KT3.CI.hypersurface_finite_order
#print KT3.CI.NonTorsionExtensionAssertion
#check KT3.CI.linearization_of_nontorsion_extension
#check KT3.CI.non_torsion_extension
#check KT3.CI.hypersurface_assertion
#check KT3.CI.main_linearization_inside
#print axioms KT3.CI.non_torsion_extension
#print axioms KT3.CI.hypersurface_assertion
#print axioms KT3.CI.torsion_divisor_input
#print axioms KT3.CI.proposition_3_1_complete
#print axioms KT3.CI.linearization_of_nontorsion_extension

#check KT3.LocalChoice.coordinates_2_3
#check KT3.LaurentFamily.proposition_4_1_geometric
#check KT3.LaurentFamily.proposition_4_1_intrinsic
#check KT3.LaurentFamily.section_4_1_intrinsic
#print KT3.SerreRestriction.StepTwo.ProductCover.FiniteSystem
#print KT3.LaurentFamily.BundleEstimate
#print axioms KT3.LaurentFamily.proposition_4_1_intrinsic
#print axioms KT3.LaurentFamily.section_4_1_intrinsic
```

Proposition 4.1 chooses $C>0$ and $0<\rho\leq\rho_0$ before quantifying over [flat lines, parallel frames and local sections](lean/ProductPoleSections.lean). The [suprema](lean/ProductSupremum.lean) allow infinity on open sets. If the principal part has finite norm, the theorem also gives finiteness and the real-valued inequality for the constant term.

## Mathematical inputs

The proof uses the elliptic estimates, regularity and orthogonal decomposition of [ANNS](https://github.com/takayuki-koike-math/anns-lean) Chapter I §8, the Dolbeault complex and integral pairings of Chapter III, and the Riemann extension theorem in the Oka library.

The proof constructs the [induced Kähler metric](lean/InducedMetric.lean), cotangent formulas and [twisted Dolbeault operators](lean/LocalOperatorsFromForms.lean). The hypersurface has positive complex dimension. The intrinsic version of Proposition 4.1 takes a closed embedding, a Kähler metric on the connected compact ambient manifold, flatness of the normal line and the nonextension hypothesis. The [local construction](lean/Coordinates23.lean) already works without the nonextension hypothesis. The nonextension hypothesis concerns holomorphic isomorphisms of the geometric normal line's positive powers with restrictions of flat lines. [NormalCharacter](lean/NormalCharacter.lean) proves its equivalence to the exclusion in Čech cohomology. The [proof map](MANUSCRIPT_MAPPING.md) also describes the construction inside an arbitrarily small prescribed neighborhood.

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

The [verifier](verify.py) compiles in dependency order and checks every declaration listed in [Audit.lean](Audit.lean). The optional `LEAN` environment variable selects the executable. The build covers **1,366 project modules** against the prebuilt libraries above. It reuses unchanged modules from a clean build and recompiles changes and their dependents. The combined audit verified **4,158 axiom reports**. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Manuscript checksums

The TeX source in the [arXiv v1 submission](https://arxiv.org/src/2612.34962v1) matches the local v6 source byte for byte. The PDFs come from separate builds. The files themselves are kept outside this repository.

| File | SHA-256 |
| --- | --- |
| [arXiv v1 PDF](https://arxiv.org/pdf/2612.34962v1) | `d9bed3b211d3ef219c54aae54f1138ef535f5223cc07cd710f542e167c5631fb` |
| Local v6 PDF | `09ca0092a13f115e5fdf182c3734a3118a3c493c2ef21db94e98c23a8920a57d` |
| TeX source | `da22eafc6827a1e310b2a5dbec7edcbfe4c43a0025accbc49458ab0436631a2e` |

## Funding

The manuscript acknowledges support for Takayuki Koike from JSPS KAKENHI Grant Number JP23K03119 and for Masakazu Takakura from JST SPRING, Japan Grant Number JPMJSP2156.

The Lean formalization also acknowledges support from MEXT Supporting Pioneering Research through AI for 1,000 Discovery challenges Program (SPReAD) Japan Grant Number JPMXP1726263378.

## License

The original Lean and Python source files in this repository are licensed under the [Apache License, Version 2.0](LICENSE). External dependencies retain their respective licenses.
