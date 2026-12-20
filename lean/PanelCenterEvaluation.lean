import PanelCenterLinear
import NormalBasisChange
import FinitePanels

/-! # Reading the central horizontal vectors in the normalized residue chart -/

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
namespace Panel
variable {F : NormalCover hi gx by'} {gy : Fundamental.Metric by'}
    (B : Panel F gy) (x : B.K)

theorem center_eq : B.D.f (x,0) = i.val.base x.val := by
  rw [B.onPanel.points,F.zero]

theorem center_mem : i.val.base x.val ∈ domain B.Q B.j := by
  rw [← B.center_eq x]
  exact B.D.hm (show (x,(0:ℂ)) ∈ cylinder B.K B.r from
    ⟨trivial,mem_ball_zero_iff.mpr ((norm_zero (E := ℂ)).trans_lt B.pos)⟩)

/-- The comparison holds for every alternating form of the dimension of the
base. It applies to either order of the pole and the test one-form. -/
theorem horizontal_normalized (hm : i.val.base x.val ∈ domain B.Q B.j)
    (α : Step2Flat.Form (H (q+1+1)) (2*(q+1))) :
    let L := linear B.Q B.j (i.val.base x.val)
    let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
    α (B.D.h (x,0)) = α (B.Q.directions hm.2 L M ∘
      (B.Q.D hm.2 M).scalarFrame.normalized gy) := by
  intro L M
  let y := x.val
  have hk : y ∈ F.S B.a := B.onPanel.mem x
  let W := B.Q.directions hm.2 L M
  let c := by'.coord (F.point B.a)
  let d := by'.coord B.Q.p
  have hdir : B.D.h (x,0) = W ∘ fderiv ℝ (d ∘ c.symm) (c y) ∘ F.basis gy B.a y := by
    rw [B.onPanel.horizontal]
    funext l
    exact F.horizontal_change B.a B.Q B.j y hk hm (F.basis gy B.a y l)
  rw [hdir]
  exact F.basis_change gy B.a B.Q y hk hm.2 (α.compContinuousLinearMap W)

end Panel
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panel.center_eq
#print axioms KT3.SerreRestriction.NormalCover.Panel.center_mem
#print axioms KT3.SerreRestriction.NormalCover.Panel.horizontal_normalized