import MixedHolomorphic

/-! # Restricting the real mixed differential form in holomorphic coordinates -/
namespace KT3.KahlerOne
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open StructureDual SerreTube
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

open ScalarSection HolBundle.Presentation Bidegree
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {q r : ℕ}
    (i : A.object ⟶ AX.object)
    (bx : AX.Pure (r+1)) (by' : A.Pure (q+1)) (w : HolOne bx)
    {p : Y} {d : X} {y : Y} (hp : y ∈ (by'.coord p).source)
    (hd : i.val.base y ∈ (bx.coord d).source)

include hp hd in
theorem holCoord_axis :
    let a := by'.coord p
    let c := bx.coord d
    FormPullback.pullback (c ∘ i.val.base ∘ a.symm)
        (holCoord bx w d) (a y) =
      holCoord by' (sections i bx by' w) p (a y) := by
  let := bx.charted
  let := by'.charted
  let a := by'.coord p
  let c := bx.coord d
  let g := c ∘ i.val.base ∘ a.symm
  have hg : AnalyticAt ℂ g (a y) :=
    ((Atlas.coordinates (by'.admitted p) (bx.admitted d) hp hd).mp
      (Atlas.regular_of_morphism i y)).2
  have hr := (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have he : g (a y) = c (i.val.base y) := by simp only [g,Function.comp_apply,a.left_inv hp]
  let A := (display by' p).val
  let B := (display bx d).val
  have hm : Presentation.Form.point (cycle by' (sections i bx by' w)).val A y 0 =
      back (LinearMap.toMatrix' (fderiv ℂ g (a y)).toLinearMap)
        (Presentation.Form.point (cycle bx w).val B (i.val.base y) 0) :=
    sections_pull i bx by' w A B y hp hd (by trivial)
  change (holCoord bx w d (g (a y))).compContinuousLinearMap (fderiv ℝ g (a y)) = _
  rw [he,hr]
  have hx := at_point bx (cycle bx w).val d hd
  have hy := at_point by' (cycle by' (sections i bx by' w)).val p hp
  change holCoord bx w d (c (i.val.base y)) = Frame.realize 1
    (Presentation.Form.point (cycle bx w).val B (i.val.base y) 0) at hx
  change holCoord by' (sections i bx by' w) p (a y) = Frame.realize 1
    (Presentation.Form.point (cycle by' (sections i bx by' w)).val A y 0) at hy
  rw [hx,hy,hm]
  ext v
  exact Frame.realize_pull (fderiv ℂ g (a y)) v _

include hp hd in
theorem mixed_axis_hol :
    letI := bx.charted
    letI := by'.charted
    let a := by'.coord p
    let c := bx.coord d
    FormPullback.pullback (c ∘ i.val.base ∘ a.symm)
        (coordinate c (mixed bx w)) (a y) =
      coordinate a (mixed by' (sections i bx by' w)) (a y) := by
  let := bx.charted
  let := by'.charted
  let a := by'.coord p
  let c := bx.coord d
  let g := c ∘ i.val.base ∘ a.symm
  have ht : g (a y) ∈ c.target := by
    simp only [g,Function.comp_apply,a.left_inv hp]
    exact c.map_source hd
  intro _ _
  ext v
  let u := fderiv ℝ g (a y) ∘ v
  change coordinate c (mixed bx w) (g (a y)) u = coordinate a _ (a y) v
  have h : holCoord bx w d (g (a y)) u = holCoord by' (sections i bx by' w) p (a y) v :=
    congrArg (fun t => t v) (holCoord_axis i bx by' w hp hd)
  rw [(holCoord_value w d ht u 1).2,
    (holCoord_value (sections i bx by' w) p (a.map_source hp) v 1).2,h]

end
end KT3.KahlerOne
#print axioms KT3.KahlerOne.holCoord_axis
#print axioms KT3.KahlerOne.mixed_axis_hol
