import PanelCenterEvaluation
import PanelOneForm

/-! # Restriction of the first one-form and the sign in the inner center -/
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


open LaurentFamily.Transverse
variable [SecondCountableTopology X] (α : Test bx) (a : PoleForm hi bx by')

/-- Only tangent vectors along the zero section enter this condition. -/
def Restricts (v : (line A).data.Form ⊤ 0 1) : Prop :=
  ∀ y : Y, let B := P.atBase y
           let x := P.lift y
           let h := B.center_mem x
           let L := linear B.Q B.j (i.val.base y)
           let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
           (P.coeff α (P.C.first y) (x,0)).compContinuousLinearMap
             (B.Q.directions h.2 L M) = (B.Q.D h.2 M).scalarFrame.anti v

theorem innerResidue_density (v : (line A).data.Form ⊤ 0 1) (hv : P.Restricts α v) :
    P.innerResidue a (P.coeff α) (P.coeff_continuous α) =
      fun y => -Serre.Excision.density (E := line A) gy v (trace hi a) y := by
  funext y
  let B := P.atBase y
  let x := P.lift y
  let h := B.center_mem x
  let L := linear B.Q B.j (i.val.base y)
  let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
  let W := B.Q.directions h.2 L M
  let D := (B.Q.D h.2 M).scalarFrame
  let β := P.coeff α (P.C.first y) (x,0)
  let γ := B.Q.divided hi (i.val.base x.val) L a
  have hd : γ.compContinuousLinearMap W = D.dual (trace hi a) := by
    ext w
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    unfold γ
    rw [B.Q.at_center hi h.2 L]
    exact B.Q.quotient_on_tangents hi h.2 L M a w
  have hb : β.compContinuousLinearMap W = D.anti v := hv y
  have hs : left β γ = -wedge γ β := by
    have hg : (-1 : ℝ)^(2*q+1) = -1 := by rw [pow_succ,pow_mul,neg_sq,one_pow,one_pow,one_mul]
    rw [left_eq]
    exact (congrArg (· • wedge γ β) hg).trans (neg_one_smul ℝ _)
  change left β (B.Q.divided hi (B.D.f (x,0)) (linear B.Q B.j (B.D.f (x,0))) a)
    (B.D.h (x,0)) = _
  rw [B.center_eq x]
  change left β γ (B.D.h (x,0)) = _
  refine (B.horizontal_normalized x h (left β γ)).trans ?_
  change left β γ (W ∘ D.normalized gy) = _
  rw [hs,ContinuousAlternatingMap.neg_apply]
  refine Eq.trans ?_ (congrArg Neg.neg
    ((D.normalized_apply gy _).trans (D.density gy v (trace hi a))))
  exact congrArg Neg.neg (congrArg
    (fun t : Form (H (q+1)) (2*(q+1)) => t (D.normalized gy))
    ((wedge_pullback W γ β).symm.trans (by rw [hd,hb])))

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.innerResidue_density
