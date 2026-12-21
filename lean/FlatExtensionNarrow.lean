import FlatExtensionProduct
import ProductExtension
import ProductCharts
import ResiduePatchCover

/-! # Shrinking the normal disks preserves the prescribed local data -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.IdealSequence KT3.Primitive KT3.ResidueStalks
open scoped Classical Topology
namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1200000

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n) {r R : ℝ} (hr : 0 < r)

def thinner (r : ℝ) (j : J) : Opens X where
  carrier := {x | x ∈ P.W j ∧ ‖normalCoord n (P.c j x)‖ < r}
  is_open' := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hc := (normalCoord n).continuous.continuousAt.comp ((P.c j).continuousAt (P.src j hx.1))
    filter_upwards [(P.W j).isOpen.mem_nhds hx.1,hc.norm.eventually (gt_mem_nhds hx.2)]
      with y hy hy' using ⟨hy,hy'⟩

theorem thinner_le (r : ℝ) (j : J) : P.thinner r j ≤ P.W j := fun _ hx => hx.1

def narrow (hr : 0 < r) : ProductCover i O n where
  W := P.thinner r
  frame j := VolumeFrame.shrink (P.frame j) (P.thinner_le r j)
  c := P.c
  d := P.d
  ambient := P.ambient
  axis := P.axis
  src j x hx := P.src j hx.1
  sub := P.sub
  trace j p := by
    refine ⟨fun hx => (P.trace j p).mp hx.1, fun hp => ⟨(P.trace j p).mpr hp,?_⟩⟩
    change ‖normalCoord n (P.z j p)‖ < r
    rw [P.on_axis hp,norm_zero]
    exact hr
  last j x hx :=
    (Patch.eqn_shrink (P.frame j) (P.thinner_le r j) hx).self_of_nhds.trans (P.last j x hx.1)
  first := P.first
  projects j x hx := P.projects j x hx.1

def narrow_extension {V : J → Set Y} (E : P.Extension V) : (P.narrow hr).Extension V where
  inner := E.inner
  larger := E.larger
  frame := E.frame
  contains := E.contains
  ambient := E.ambient
  base := E.base
  agrees j x hx hx' := (E.agrees j x hx hx'.1).trans
    (Patch.eqn_shrink (P.frame j) (P.thinner_le r j) hx').self_of_nhds.symm

theorem narrow_normalized {N : Edges O Torus} (hn : P.Normalized N) :
    (P.narrow hr).Normalized N := by
  intro j k p hj hk
  let F := P.narrow hr
  have hx : i.val.base p ∈ F.W j ⊓ F.W k := ⟨(F.trace j p).mpr hj,(F.trace k p).mpr hk⟩
  have h : F.W j ⊓ F.W k ≤ P.W j ⊓ P.W k := inf_le_inf (P.thinner_le r j) (P.thinner_le r k)
  let a : AX.Ring (P.W j ⊓ P.W k) := Descent.Frame.coeff (P.frame j) (P.frame k)
    inf_le_left inf_le_right
  let b : AX.Ring (F.W j ⊓ F.W k) := Descent.Frame.coeff (F.frame j) (F.frame k)
    inf_le_left inf_le_right
  have e : AX.object.space.presheaf.map (homOfLE h).op a = b := by
    change Descent.Frame.resR h (Descent.Frame.val (P.frame j) inf_le_left
      (Descent.Frame.vec (P.frame k) inf_le_right 1)) = _
    rw [← Descent.Frame.val_res,← Descent.Frame.vec_res,map_one]
    rfl
  refine Eq.trans ?_ (hn j k p hj hk)
  exact (Atlas.extend_eq b ⟨_,hx⟩).trans
    ((congrArg (fun t : AX.Ring (F.W j ⊓ F.W k) => t.val ⟨_,hx⟩) e.symm).trans
      (Atlas.extend_eq a ⟨_,h hx⟩).symm)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.narrow
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.narrow_extension
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.narrow_normalized
