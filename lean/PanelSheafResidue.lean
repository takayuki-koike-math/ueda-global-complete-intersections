import PanelSerre

/-! # Panel integrals and the sheaf residue of a pole class -/

namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} {hi : ClosedEmbedding.Presentation i}
    {gx : Fundamental.Metric bx}
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
open ANNS LaurentFamily KT3.Normal MovingChart Set Function

namespace NormalCover
open LaurentFamily.Transverse ANNS.ChapterIII
variable [SecondCountableTopology X]
    {F : NormalCover hi gx by'} {gy : Fundamental.Metric by'}
    (u : HolOne bx)

namespace Panels
open MeasureTheory ResidueCohomology
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
variable (P : Panels F gy) [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (hy : gy.Kahler) (hx : gx.Kahler)
    (ξ : Serre.Group AX (pole i bx) q)
    (Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q)
    (hΞ : CanonicalDual.project (idealLineIso hi bx by') bx q Ξ = ξ)

include hy hΞ in
/-- Pair any representative of a pole class against an ambient holomorphic
one-form. The result only uses the sheaf residue of the class on the divisor. -/
theorem outerResidue_class :
    (∫ y, P.outerResidue Ξ.val u y ∂HodgeVolume.dV gy) =
      sign q * pairing gy (Nat.add_comm 1 q)
        (ImageComparison.onCanonical hi by' q
          (induced (ResidueStalks.Global.residue hi bx by') q ξ))
        (holLinear i (conjugate gx hx u)) := by
  let S := residueComplex hi bx by'
  have he : trace hi Ξ.val = (sign q • S.res.mapCycle q Ξ : dualCycle by').val := rfl
  rw [P.outerResidue_pairing Ξ.val u hy _ he hx,map_smul,trace_representative hi S ξ Ξ hΞ,
    map_smul,LinearMap.smul_apply,smul_eq_mul]

variable [SecondCountableTopology Y]
include hy hΞ in
theorem metric_outer_class :
    Tendsto (fun s => ∫ p, P.outerDensity Ξ.val u s p
      ∂LocalDisk.periodMeasure (HodgeVolume.dV gy)) (𝓝[>] (0:ℝ))
      (𝓝 ((SerreTube.factor * sign q) *
        pairing gy (Nat.add_comm 1 q)
          (ImageComparison.onCanonical hi by' q
            (induced (ResidueStalks.Global.residue hi bx by') q ξ))
          (holLinear i (conjugate gx hx u)))) := by
  have h := P.metric_outer Ξ.val u
  rw [P.outerResidue_class u hy hx ξ Ξ hΞ,← mul_assoc] at h
  exact h

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.outerResidue_class
#print axioms KT3.SerreRestriction.NormalCover.Panels.metric_outer_class