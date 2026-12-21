# Ueda theory and global complete intersections

This repository contains a Lean 4 formalization in progress. It is private during development. The manuscript, research notes and build caches are kept separately.

## Mathematical status

The principal target is Proposition 4.1. The conditional theorem [uniform_of_native_equations](lean/NativeGermEstimate.lean) uses the ANNS Dolbeault complex with its integral pairings. It constructs local potentials on coordinate balls, the tube atlas from fixed holomorphic data and the two zero-order adjoints. It applies the [previous convergence argument](lean/AxisEstimate.lean) through the [Stokes and Serre comparison](lean/CompactStokes.lean).

- [PatchRule](lean/PatchRule.lean) derives the residue of the local generator with the differential of the defining equation in the first slot.
- [MetricExponential](lean/MetricExponential.lean) gives local smooth normal coordinates over a uniform disk. [MetricSides](lean/MetricSides.lean) identifies the two Stokes boundaries.
- [MetricTubes](lean/MetricTubes.lean) and [MetricCircle](lean/MetricCircle.lean) specify the data required for the integral comparisons.
- [NormalCover](lean/UniformOriented.lean) constructs finitely many positive normal panels with a uniform radius. [MetricOrientation](lean/MetricOrientation.lean) controls the polar Jacobian on each panel.
- [ComplexSlope](lean/ComplexSlope.lean) and [SlopeNonzero](lean/SlopeNonzero.lean) prove that the first normal derivative of a local equation is complex-linear and nonzero. [LinearCover](lean/LinearCover.lean) supplies real-linear frames, and [NormalCocycle](lean/NormalCocycle.lean) computes their unitary transitions.
- [PanelEvaluation](lean/PanelEvaluation.lean) derives the horizontal and angular vectors with the volume normalization. [PanelSphere](lean/PanelSphere.lean) parametrizes the metric boundary using disjoint measurable pieces of compact panels. [PanelOneForm](lean/PanelOneForm.lean) gives the signed limits with the Hodge volume on the base.
- [MetricBoundaryLimits](lean/MetricBoundaryLimits.lean) combines the two signed limits for a common geometric choice of charts, partition and radius.
- [PanelCurrents](lean/PanelCurrents.lean) identifies the intrinsic boundary currents for both orientations. [PanelStokes](lean/PanelStokes.lean) evaluates them on the polar forms and applies Stokes. [PanelCancel](lean/PanelCancel.lean) gives cancellation on a common test.
- [PanelSheafResidue](lean/PanelSheafResidue.lean) identifies the exterior center with the pairing of the sheaf residue. [PanelExteriorBulk](lean/PanelExteriorBulk.lean) computes the corresponding volume integral on the complement of the tube. [PanelTranspose](lean/PanelTranspose.lean) proves that the connecting map is the Serre transpose of restriction multiplied by $(-2\pi i)(-1)^q$. [PanelNormalization](lean/PanelNormalization.lean) constructs normalized residue representatives.
- [PanelProjectedTest](lean/PanelProjectedTest.lean) and [PanelMixedLimit](lean/PanelMixedLimit.lean) handle the projected test at the zero section, including vanishing of the holomorphic term. [PanelStepThree](lean/PanelStepThree.lean) derives the contradiction given the fixed-radius input. [PanelTubeData](lean/PanelTubeData.lean) derives that input from regularized forms and a coefficient model.
- [ProjectionMixed](lean/ProjectionMixed.lean) constructs the real-linear connection form by pullback and cutoff and proves its restriction at the zero section. [ProjectedFamily](lean/ProjectedFamily.lean) constructs parallel frames on a common ball. [StepTwoWeights](lean/StepTwoWeights.lean) supplies a partition and local balls for small tubes.
- [PoleTwistedNumerator](lean/PoleTwistedNumerator.lean) and [PoleNumeratorDegree](lean/PoleNumeratorDegree.lean) derive the covariant equation and full holomorphic degree of the actual local numerator. [RotatedParallel](lean/RotatedParallel.lean) uses the normalized Laurent coefficients.
- [PointedFrames](lean/PointedFrames.lean) propagates an initial phase match across a connected overlap. [RegularizedGluing](lean/RegularizedGluing.lean) extends the derivative comparison by density. [RegularizedCutoff](lean/RegularizedCutoff.lean) constructs tests preserving the boundary germ of the primitive and the germ of its regularized derivative throughout the closed tube.
- [RotatedSequence](lean/RotatedSequence.lean) uses the same subsequence and twisted representatives as the analytic argument. [ParallelPatchLimits](lean/ParallelPatchLimits.lean) and [ParallelFamily](lean/ParallelFamily.lean) prove local convergence results.
- [ScalarDegreeSign](lean/ScalarDegreeSign.lean) tracks the sign of the degree-one comparison. [LinearTurns](lean/LinearTurns.lean) extends real potentials from a basis. [PhaseAlignment](lean/PhaseAlignment.lean) normalizes the sequence over a connected cover. [AxisFrames](lean/AxisFrames.lean) proves overlap agreement from the differential equation on connected slices.
- [OpenWindows](lean/OpenWindows.lean) constructs the compact sets used for the estimates from open charts and transverse coordinates. [PoleCompactLimit](lean/PoleCompactLimit.lean) obtains uniform convergence of numerators from point evaluations. [NativeAxis](lean/NativeAxis.lean) applies this to the ANNS form topology.
- [AxisFormLimits](lean/AxisFormLimits.lean) treats the boundary primitive away from the pole and the regularized derivative on the closed tube. [BoundaryLimit](lean/BoundaryLimit.lean) and [BulkLimit](lean/BulkLimit.lean) pass from these local estimates to the two integrals at fixed radius.
- [RealPotentialAdmissible](lean/RealPotentialAdmissible.lean) produces real primitives by integration in a convex chart. [DescentMixed](lean/DescentMixed.lean) verifies both the Čech and Dolbeault equations. [AxisConnection](lean/AxisConnection.lean) identifies the pulled-back connection on the divisor.
- [NormalRay](lean/NormalRay.lean) and [NormalCylinder](lean/NormalCylinder.lean) give a neighborhood basis compatible with radial contraction. [BandFrame](lean/BandFrame.lean), [BandAtlas](lean/BandAtlas.lean) and [BandSupply](lean/BandSupply.lean) assemble charts on a common neighborhood from [fixed local data](lean/LaurentGerm.lean).
- [StarWedgeAdjoint](lean/StarWedgeAdjoint.lean) constructs the smooth adjoint of left wedge by a scalar (0,1)-form in every admissible bidegree. [NativePairings](lean/NativePairings.lean) and [NativeTwist](lean/NativeTwist.lean) apply it to the three stages of the ANNS complex. [AnnsElliptic](lean/AnnsElliptic.lean) uses elliptic regularity and orthogonal decomposition from ANNS I §8.
- Remaining inputs include a finite cover with convex coordinate images, the holomorphic germs of the equations and overlap quotients, cotangent charts and the assumption excluding flat extensions. The analytic inputs include the identification of middle-degree forms with smooth bundle sections, local coordinate formulas for the twisted operators and the equality of the Sobolev and integral pairings.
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
