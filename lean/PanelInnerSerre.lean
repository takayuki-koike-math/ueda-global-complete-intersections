import PanelTestTrace
import PanelAnti
import PanelSheafResidue

/-! # The inner center as a pairing with the global residue -/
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

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


open LaurentFamily.Transverse ResidueCohomology
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
variable [SecondCountableTopology X] (α : Test bx) (a : PoleForm hi bx by') (u : HolOne bx)

theorem restricts_anti :
    P.Restricts (PoleChart.anti hi u by').val
      (antiForm by' (KahlerOne.sections i bx by' u)) := by
  let := bx.charted
  let := bx.real ∞
  intro y B x h L M
  let c := (centers bx).chart B.j
  have hβ : P.coeff (PoleChart.anti hi u by').val (P.C.first y) (x,0) =
      B.Q.ambientAnti (i.val.base x.val) L u := by
    change coordinate c (scalarForm (centers bx) (PoleChart.anti hi u by').val)
      (c (B.D.f (x,0))) = _
    rw [B.center_eq]
    exact PoleChart.anti_at hi u B.Q B.j h
  rw [hβ]
  exact DisplayRead.test_restrict i (B.Q.D h.2 M) (B.Q.J h.2 L) bx by' u

theorem innerResidue_anti :
    P.innerResidue a (P.coeff (PoleChart.anti hi u by').val)
      (P.coeff_continuous (PoleChart.anti hi u by').val) = fun y => -P.outerResidue a u y := by
  rw [P.innerResidue_density _ _ _ (P.restricts_anti u),P.outerResidue_density]

variable [T2Space Y] [my : MeasurableSpace Y] [BorelSpace Y]
  (v : Anti A) (hv : P.Restricts α v.val) (θ : dualCycle by') (hθ : trace hi a = θ.val)

include hv hθ in
omit [T2Space Y] in
theorem innerResidue_integral :
    (∫ y, P.innerResidue a (P.coeff α) (P.coeff_continuous α) y ∂HodgeVolume.dV gy) =
      -Serre.integral (E := line A) gy v.val θ.val := by
  have hm : my = borel Y := BorelSpace.measurable_eq
  subst my
  rw [P.innerResidue_density α a v.val hv,hθ,integral_neg]
  rfl

variable (ξ : Serre.Group AX (pole i bx) q)
    (Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q)
    (hΞ : CanonicalDual.project (idealLineIso hi bx by') bx q Ξ = ξ)

include hv hΞ in
theorem innerResidue_class :
    (∫ y, P.innerResidue Ξ.val (P.coeff α) (P.coeff_continuous α) y ∂HodgeVolume.dV gy) =
      -(sign q * pairing gy (Nat.add_comm 1 q)
        (ImageComparison.onCanonical hi by' q
          (induced (ResidueStalks.Global.residue hi bx by') q ξ))
        (antiClass by' v)) := by
  let S := residueComplex hi bx by'
  have he : trace hi Ξ.val = (sign q • S.res.mapCycle q Ξ : dualCycle by').val := rfl
  rw [P.innerResidue_integral α Ξ.val v hv _ he,integral_pairing,map_smul,
    trace_representative hi S ξ Ξ hΞ,map_smul,LinearMap.smul_apply,smul_eq_mul]

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.restricts_anti
#print axioms KT3.SerreRestriction.NormalCover.Panels.innerResidue_anti
#print axioms KT3.SerreRestriction.NormalCover.Panels.innerResidue_integral
#print axioms KT3.SerreRestriction.NormalCover.Panels.innerResidue_class
