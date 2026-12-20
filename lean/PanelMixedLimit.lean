import PanelProjectedTest
import PanelStokesLimit
import PaperOrder

/-! # Boundary currents tested against the projection of the mixed one-form -/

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
namespace Panels
open ANNS.ChapterIII LaurentFamily.Transverse ResidueCohomology MeasureTheory
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
variable [SecondCountableTopology X] [T2Space Y]
    {F : NormalCover hi gx by'} {gy : Fundamental.Metric by'}
    (P : Panels F gy) (α : Test bx) (a : PoleForm hi bx by')
    (v : HolOne by') (hv : P.ProjectedAtZero α v) (hy : gy.Kahler)
    (θ : dualCycle by') (hθ : trace hi a = θ.val)

include hv hθ in
/-- In the transverse order the sign from commuting the one-form is
already accounted for by the test-first pairing. -/
theorem mixed_integral [my : MeasurableSpace Y] [BorelSpace Y] :
    (∫ y, P.innerResidue a (P.coeff α) (P.coeff_continuous α) y ∂HodgeVolume.dV gy) =
      testFirst gy (antiCycle gy hy v) θ := by
  have hm : my = borel Y := BorelSpace.measurable_eq
  subst my
  rw [P.mixed_density α a v hv,hθ,integral_neg,testFirst_eq,antiCycle_val]
  rfl

variable [SecondCountableTopology Y]

include hv hθ in
theorem interiorValue_mixed :
    Tendsto (P.interiorValue a α) (𝓝[>] (0:ℝ))
      (𝓝 (SerreTube.factor * testFirst gy (antiCycle gy hy v) θ)) := by
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have h := P.interiorValue_limit a α
  rw [P.mixed_integral α a v hv hy θ hθ] at h
  exact h

include hv hθ in
theorem interiorValue_mixed_normalized (h : testFirst gy (antiCycle gy hy v) θ = 1) :
    Tendsto (P.interiorValue a α) (𝓝[>] (0:ℝ)) (𝓝 SerreTube.factor) := by
  have H := P.interiorValue_mixed α a v hv hy θ hθ
  rw [h,mul_one] at H
  exact H

variable (ξ : Serre.Group AX (pole i bx) q)
    (Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q)
    (hΞ : CanonicalDual.project (idealLineIso hi bx by') bx q Ξ = ξ)

include hv hΞ in
/-- Returning to the sheaf residue contributes the sign from moving the
transverse differential past the antiholomorphic part of the pole. -/
theorem interiorValue_mixed_class :
    Tendsto (P.interiorValue Ξ.val α) (𝓝[>] (0:ℝ))
      (𝓝 (SerreTube.factor * -(sign q *
        pairing gy (Nat.add_comm 1 q)
          (ImageComparison.onCanonical hi by' q
            (induced (ResidueStalks.Global.residue hi bx by') q ξ))
          (antiClass by' (antiCycle gy hy v))))) := by
  let S := residueComplex hi bx by'
  have he : trace hi Ξ.val = (sign q • S.res.mapCycle q Ξ : dualCycle by').val := rfl
  have h := P.interiorValue_mixed α Ξ.val v hv hy _ he
  rw [testFirst_pairing,map_smul,trace_representative hi S ξ Ξ hΞ,
    map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  exact h

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.mixed_integral
#print axioms KT3.SerreRestriction.NormalCover.Panels.interiorValue_mixed
#print axioms KT3.SerreRestriction.NormalCover.Panels.interiorValue_mixed_normalized
#print axioms KT3.SerreRestriction.NormalCover.Panels.interiorValue_mixed_class