import EmbeddingEstimate
import KahlerRestriction
import ResidueSegment
import ResidueStalks
import ClosedImageComparison
import CotangentCharts

/-! # Proposition 4.1: from the closed embedding to the conditional estimate. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}

/-- Here d=q+1. We use the actual pullbacks for the closed embedding on
real, circle and holomorphic cohomology. The remaining compatibility on
one-forms says that pulling back their conjugates represents the pulled-back
structure sheaf classes. -/
theorem uniform_of_kahler
    (conn : ∀ j, IsConnected (U j : Set Y))
    (hi : ClosedEmbedding.Presentation i)
    (noExt : ∀ m : ℕ, 0 < m → ∀ g,
      pullUnit i g ≠ m • Cech.classOf F.cover F.normal F.closedN)
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)
    (gy : Fundamental.Metric by') (hy : gy.Kahler)
    (res : HolOne bx →ₗ[ℂ] HolOne by')
    (compat : ∀ u, holLinear i (conjugate gx hx u) = conjugate gy hy (res u))
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.CotangentCharts i bx by' res C)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (frames : ResidueStalks.HasFrames ι p)
    (trace : ∀ y x, pairing gx (Nat.add_comm 1 (q+1))
        (ResidueCohomology.boundary (ResidueStalks.short hi frames) q ((ImageComparison.onCanonical hi by' q).symm y)) x =
      pairing gy (Nat.add_comm 1 q) y (holLinear i x))
    (D : EllipticFamily (KahlerOne.image gy res) E (Serre.Group AX (pole i bx) (q+1)))
    (R : DolbeaultRead (D.C 0) (idealLine hi bx by') (q+1+1) q)
    (charts : let r := KahlerOne.square i gx hx gy hy res compat;
      F.RegularizedRealization (HodgeGauge.gauge (realEquiv gy hy) r) r
        (ResidueCohomology.ofSequence gx gy (holLinear i) (ResidueStalks.short hi frames) (ImageComparison.onCanonical hi by' q) trace) D
        (fun ξ => R.prev.symm (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val)) :
    F.Uniform := by
  have := KahlerOne.finite gy
  exact F.uniform_of_embedding conn (pullUnit i) noExt hi gx hx gy hy
    (KahlerOne.square i gx hx gy hy res compat) (a.toFormCharts gx hx gy)
    (compareDirect i) (compare_restrict i) (pullReal i) (pull_real i) (pull_turn i)
    (ResidueStalks.short hi frames) (ImageComparison.onCanonical hi by' q) trace D R charts

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.uniform_of_kahler
