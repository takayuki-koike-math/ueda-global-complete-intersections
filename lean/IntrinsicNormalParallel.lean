import IntrinsicNormalCoordinates

/-! # Holomorphic normal frames dual to the differentials of the defining equations -/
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

def normalSection (y : O j) : (normal hi bx by').V y.val :=
  (unitCoord hi bx by' y.val P j y.property).symm 1

theorem section_good : (normal hi bx by').data.IsSection (O j)
    (normalSection hi bx by' P j) := by
  let v := normalSection hi bx by' P j
  let L := divisor hi bx by'
  let f := (ResidueStalks.immersion hi).regular
  apply ((normal hi bx by').data.section_iff v).mpr
  intro y hy
  let l := idx hi bx by' (i.val.base y)
  let W := (charts hi bx by').U l
  let b := generator hi bx by' l
  have h : i.val.base y ∈ W := mem hi bx by' _
  have h' := (P.trace j y).mpr hy
  let c := Atlas.extend (A := AX) (W := P.W j ⊓ W)
    (coeff (P.frame j) b inf_le_left inf_le_right)
  have hc : AX.Good c (i.val.base y) := Atlas.extend_good _ ⟨h',h⟩
  apply ((restricted hi bx by').data.transport_good (quotientIso hi bx by')).mpr
  apply (pull_good L f (i := l) (y := y) h _).mpr
  apply good_pi.mpr
  intro t
  rw [Subsingleton.elim t 0]
  apply (hc.comp (f y)).congr
  filter_upwards [(O j).isOpen.eventually_mem hy,(f y).1.eventually (W.isOpen.eventually_mem h)]
    with z hz hw
  have hv : v ⟨z,hz⟩ = (coordinate hi bx by' (P.frame j) z ((P.trace j z).mpr hz)).symm 1 := rfl
  have he := change_coordinate hi bx by' (P.frame j) b z ((P.trace j z).mpr hz) hw (v ⟨z,hz⟩)
  rw [hv,LinearEquiv.apply_symm_apply, mul_one] at he
  rw [← hv] at he
  change c (i.val.base z) = L.data.read l (i.val.base z)
    (quotientIso hi bx by' z (Presentation.extend v z)) 0
  rw [Presentation.extend_eq v ⟨z,hz⟩]
  exact he.symm.trans (eval_generator hi bx by' l hw (quotientIso hi bx by' z (v ⟨z,hz⟩)))

def normalBasis (y : O j) : Module.Basis (Fin 1) ℂ ((normal hi bx by').V y.val) :=
  (Pi.basisFun ℂ (Fin 1)).map ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).trans
    (unitCoord hi bx by' y.val P j y.property).symm)

theorem normalBasis_eq (y : O j) (t : Fin 1) :
    normalBasis hi bx by' P j y t = normalSection hi bx by' P j y := by
  rw [normalBasis,Module.Basis.map_apply,Pi.basisFun_apply,LinearEquiv.trans_apply]
  change (unitCoord hi bx by' y.val P j y.property).symm ((Pi.single t 1 : H 1) default) = _
  rw [Subsingleton.elim (default : Fin 1) t,Pi.single_eq_same]
  rfl

def holFrame : (normal hi bx by').data.Frame (O j) where
  basis := normalBasis hi bx by' P j
  sections t := by
    simp only [normalBasis_eq]
    exact section_good hi bx by' P j

include hn in
theorem frame_change (y : Y) (hj : y ∈ O j) (hk : y ∈ O k) :
    (holFrame hi bx by' P k).basis ⟨y,hk⟩ 0 =
      transition N j k y • (holFrame hi bx by' P j).basis ⟨y,hj⟩ 0 := by
  change normalBasis hi bx by' P k ⟨y,hk⟩ 0 = transition N j k y •
    normalBasis hi bx by' P j ⟨y,hj⟩ 0
  rw [normalBasis_eq,normalBasis_eq]
  exact normal_frame hi bx by' y P hn hj hk

end
end KT3.IntrinsicNormal
#print axioms KT3.IntrinsicNormal.section_good
#print axioms KT3.IntrinsicNormal.holFrame
#print axioms KT3.IntrinsicNormal.frame_change
