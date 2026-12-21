import IntrinsicNormalDifferential
import IntrinsicNormalExact
import IntrinsicNormalQuotient

/-! # The intrinsic normal bundle and its divisor class

The fibers are quotients by the differential of the actual embedding.
The derivative of the local ideal equation gives a holomorphic quotient
map onto the restriction of the dual ideal line. -/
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

local notation "L" => divisor hi bx by'
local notation "D" => differential hi bx by'
local notation "T" => inclusionMap bx by' i.val.base

abbrev normalFiber (i : A.object ⟶ AX.object) (bx : AX.Pure (q+1+1))
    (by' : A.Pure (q+1)) (y : Y) :=
  (TA bx).V (i.val.base y) ⧸ LinearMap.range (inclusionMap bx by' i.val.base y)

abbrev project (i : A.object ⟶ AX.object) (bx : AX.Pure (q+1+1))
    (by' : A.Pure (q+1)) (y : Y) :
    (TA bx).V (i.val.base y) →ₗ[ℂ] normalFiber i bx by' y :=
  (LinearMap.range (inclusionMap bx by' i.val.base y)).mkQ

abbrev restricted := (L).data.pullObject (ResidueStalks.immersion hi).regular
abbrev ambient := (TA bx).data.pullObject (ResidueStalks.immersion hi).regular

local notation "E" => TA by'
local notation "F" => ambient hi bx
local notation "G" => restricted hi bx by'

def quotientIso (y : Y) : normalFiber i bx by' y ≃ₗ[ℂ] (restricted hi bx by').V y :=
  HolomorphicQuotient.identify E F G T D (kernel_eq hi bx by') (onto hi bx by') y

theorem quotientIso_apply (y : Y) (v : (TA bx).V (i.val.base y)) :
    quotientIso hi bx by' y (project i bx by' y v) = D y v := rfl

def normal : HolBundle.Object A 1 :=
  HolomorphicQuotient.quotient E F G T D (kernel_eq hi bx by') (onto hi bx by')

def normalIso : (normal hi bx by').data.Iso (restricted hi bx by').data :=
  HolomorphicQuotient.iso E F G T D (kernel_eq hi bx by') (onto hi bx by')

theorem normal_class :
    Line.cl (normal hi bx by') =
      AnalyticGeometry.Intersection.restrictLine i (Line.cl (Line.dual (idealLine hi bx by'))) := by
  have he : i = Atlas.morphism (ResidueStalks.immersion hi).regular := Atlas.unique (ResidueStalks.immersion hi).regular (fun _ => rfl)
  refine Eq.trans ?_ (congrArg (fun j =>
    AnalyticGeometry.Intersection.restrictLine j (Line.cl (Line.dual (idealLine hi bx by'))))
    he.symm)
  rw [pull_class]
  exact (Line.eq_iff _ _).mpr ⟨normalIso hi bx by'⟩

theorem project_holomorphic :
    ((TA bx).data.pullObject (ResidueStalks.immersion hi).regular).data.IsMap (normal hi bx by').data (project i bx by') := by
  exact HolomorphicQuotient.holomorphic E F G T D (kernel_eq hi bx by') (onto hi bx by')
    (differential_holomorphic hi bx by')

include hi in
theorem normal_sequence (y : Y) :
    Injective (T y) ∧ Function.Exact (T y) (project i bx by' y) ∧
      Surjective (project i bx by' y) := by
  exact ⟨(exact_fiber hi bx by' y).1, HolomorphicQuotient.exact_projection E F T y⟩

end
end KT3.IntrinsicNormal
#print axioms KT3.IntrinsicNormal.quotientIso_apply
#print axioms KT3.IntrinsicNormal.normal_class
#print axioms KT3.IntrinsicNormal.project_holomorphic
#print axioms KT3.IntrinsicNormal.normal_sequence
