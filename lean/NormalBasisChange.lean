import PanelEvaluation
import HermitianUnitFrame
import PairedCartesian

/-! Match the polar horizontal frame to the residue patch, including
the real determinant when their chart centers differ. -/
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



open ANNS.ChapterIII
theorem basis_unit (k : Fin F.count) (y : Y) :
    F.basis gy k y = HodgeVolume.unitFrame gy (F.point k) y := by
  funext l
  rw [HodgeVolume.unitFrame_apply,basis,Polar.baseLinear,Polar.baseVolume_apply,
    Bidegree.Frame.paired]
  dsimp only
  congr 2
  funext m
  simp only [Pi.basisFun_apply, Pi.single_apply, Function.comp_apply, Fin.ext_iff,
    finCongr_apply, Fin.val_cast]

theorem basis_change (k : Fin F.count) (Q : ResidueStalks.Patch i bx by') (y : Y)
    (hk : y ∈ F.S k) (hy : i.val.base y ∈ Q.U)
    (α : Step2Flat.Form (H (q+1)) (2*(q+1))) :
    let c := by'.coord (F.point k)
    let d := by'.coord Q.p
    let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
    α (fderiv ℝ (d ∘ c.symm) (c y) ∘ F.basis gy k y) =
      α ((Q.D hy M).scalarFrame.normalized gy) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro c d M
  rw [F.basis_unit]
  refine (HodgeVolume.unitFrame_change gy ((F.oriented k).sub hk) (Q.sourceY hy) α).trans ?_
  apply congrArg α
  unfold HodgeVolume.unitFrame DisplayRead.normalized
  simp only [HodgeVolume.pairedBase_apply]
  rfl

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.basis_unit
#print axioms KT3.SerreRestriction.NormalCover.basis_change
