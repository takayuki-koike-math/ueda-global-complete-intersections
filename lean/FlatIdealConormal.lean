import IntrinsicNormalParallel
import ANNS.ChapterIII.SerrePartnerFrame

/-! # The differentials of the defining equations as a holomorphic dual frame -/
namespace KT3.IntrinsicNormal
open CategoryTheory TopologicalSpace Filter Set Function
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame
open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation
open ANNS.ChapterIII.ComplexTangent AnalyticGeometry.Adjunction
open KT3.IdealSequence KT3.SerreRestriction KT3.LaurentFamily
open scoped Topology Classical Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))

open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.SerreRestriction.StepTwo Atlas
variable {I : Type} {O : I → Opens Y} (P : ProductCover i O (q+1))
    {N : Edges O Torus} (hn : P.Normalized N) (j k : I)

/-- Dualize the known normal frame using ANNS III.2.121. -/
def conormalFrame :
    (Line.dual (normal hi bx by')).data.Frame (O j) :=
  (Partners.evaluation (normal hi bx by').data).frame (holFrame hi bx by' P j)

def conormalSection (y : O j) : Module.Dual ℂ ((normal hi bx by').V y.val) :=
  (conormalFrame hi bx by' P j).basis y 0

theorem conormal_eq (y : Y) (hj : y ∈ O j) :
    conormalSection hi bx by' P j ⟨y,hj⟩ =
      (unitCoord hi bx by' y P j hj).toLinearMap := by
  let F := holFrame hi bx by' P j
  let B := Partners.evaluation (normal hi bx by').data
  apply (F.basis ⟨y,hj⟩).ext
  intro l
  rw [Subsingleton.elim l 0]
  change B.pair y (B.basis F ⟨y,hj⟩ 0) (F.basis ⟨y,hj⟩ 0) =
    unitCoord hi bx by' y P j hj (F.basis ⟨y,hj⟩ 0)
  rw [B.basis_pair]
  have e : F.read y (F.basis ⟨y,hj⟩ 0) 0 = 1 := by
    rw [← F.column hj 0,F.read_write hj,Pi.single_eq_same]
  rw [e]
  have h : F.basis ⟨y,hj⟩ 0 = (unitCoord hi bx by' y P j hj).symm 1 :=
    normalBasis_eq hi bx by' P j ⟨y,hj⟩ 0
  rw [h,LinearEquiv.apply_symm_apply]

theorem conormal_good : (Line.dual (normal hi bx by')).data.IsSection (O j)
    (conormalSection hi bx by' P j) :=
  (conormalFrame hi bx by' P j).sections 0

theorem conormal_project (y : Y) (hj : y ∈ O j)
    (t : X) (ht : i.val.base y ∈ (bx.coord t).source)
    (v : (TA bx).V (i.val.base y)) :
    conormalSection hi bx by' P j ⟨y,hj⟩ (project i bx by' y v) =
      grad bx t (Atlas.extend (eqn (P.frame j))) (i.val.base y)
        ((TA bx).data.read t (i.val.base y) v) := by
  rw [conormal_eq]
  exact read_project hi bx by' (P.frame j) y ((P.trace j y).mpr hj) t ht v

include hn in
theorem conormal_change (y : Y) (hj : y ∈ O j) (hk : y ∈ O k) :
    conormalSection hi bx by' P k ⟨y,hk⟩ =
      (transition N j k y)⁻¹ • conormalSection hi bx by' P j ⟨y,hj⟩ := by
  rw [conormal_eq,conormal_eq]
  apply LinearMap.ext
  intro v
  change unitCoord hi bx by' y P k hk v =
    (transition N j k y)⁻¹ * unitCoord hi bx by' y P j hj v
  rw [← hn j k y hj hk]
  exact change_coordinate hi bx by' (P.frame j) (P.frame k) y
    ((P.trace j y).mpr hj) ((P.trace k y).mpr hk) v

end
end KT3.IntrinsicNormal
#print axioms KT3.IntrinsicNormal.conormalFrame
#print axioms KT3.IntrinsicNormal.conormal_eq
#print axioms KT3.IntrinsicNormal.conormal_good
#print axioms KT3.IntrinsicNormal.conormal_project
#print axioms KT3.IntrinsicNormal.conormal_change
