import AxisConnectionWindow
import AxisRestriction
import RealPotential

/-! # The logarithmic derivative along the divisor and the overlap condition -/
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
set_option maxHeartbeats 2500000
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

open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable [T2Space Y]
    {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))
    (m : ℕ) (gy : Fundamental.Metric by') (v : Space gy) (w : HolOne bx)

namespace StepTwo

variable {hi gx s b m gy v w} {G G' : Data J X Y}
    (L : Local hi gx s b m gy v w G) (R : Local hi gx s b m gy v w G')

variable (T : Turns s m)


variable {η : Space gy} {d : Potential O}
    (he : η = restrictForms gy (KahlerOne.sections i bx by') w + v)
    (hd : Potential.Differential gy η d) (ht : T.p = d.p)

include he in
theorem axis_connection {p y : Y} (hy : y ∈ (by'.coord p).source)
    (hx : i.val.base y ∈ (PoleChart.chosen bx L.j).source) :
    letI := bx.charted
    letI := by'.charted
    let a := by'.coord p
    let c := PoleChart.chosen bx L.j
    FormPullback.pullback (axisMap L p) (-coordinate c (mixed bx w) -
      coordinate c (Projected.connection hi gx gy v)) (a y) =
    -coordinate a (mixedSpace gy η) (a y) := by
  let := bx.charted
  let := by'.charted
  let a := by'.coord p
  let c := PoleChart.chosen bx L.j
  have hs := mixed_axis L.j hy hx w
  have hp := projected_axis hi gx L.j hy hx gy v
  have hr : mixedSpace gy (restrictForms gy (KahlerOne.sections i bx by') w) =
      mixed by' (KahlerOne.sections i bx by' w) := by
    change mixed by' (holomorphic gy ((holomorphic gy).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
  intro _ _
  rw [he,map_add,hr]
  refine Eq.trans (b := -FormPullback.pullback (axisMap L p) (coordinate c (mixed bx w)) (a y) -
    FormPullback.pullback (axisMap L p) (coordinate c (Projected.connection hi gx gy v)) (a y)) rfl ?_
  rw [show FormPullback.pullback (axisMap L p) (coordinate c (mixed bx w)) (a y) = _ from hs,
      show FormPullback.pullback (axisMap L p) (coordinate c (Projected.connection hi gx gy v))
        (a y) = _ from hp]
  change -coordinate a (mixed by' _) (a y) - coordinate a (mixedSpace gy v) (a y) =
    -(coordinate a (mixed by' (KahlerOne.sections i bx by' w)) (a y) +
      coordinate a (mixedSpace gy v) (a y))
  abel

include he hd ht in
theorem along_of_axis_slice {k : J} {y : Y} (geom : AxisSlice L k y) :
    Along L T y := by
  let := bx.charted
  let := by'.charted
  obtain ⟨p,V,hV,hc,hx,hy,hx',hy',h⟩ := geom
  let a := by'.coord p
  let c := PoleChart.chosen bx L.j
  let g := fun z => T.log L.D.k (a.symm z)
  have hv (z : H (q+1)) (hz : z ∈ V) :
      ContDiffAt ℝ ∞ g z ∧ dc g z = coordinate a (mixedSpace gy η) z := by
    obtain ⟨hz',_,ho,_⟩ := h z hz
    have hu := hd L.D.k p _ ho (a.map_target hz')
    rw [a.right_inv hz'] at hu
    unfold g Turns.log
    rw [ht]
    exact ⟨contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hu.1),hu.2⟩
  refine ⟨p,V,hV,hc,hx,hy,hx',hy',?_,fun z hz => (h z hz).2.2.2.2,
    fun z hz => (hv z hz).1.neg.contDiffWithinAt,?_⟩
  · intro z hz
    obtain ⟨hz',_,_,hi',_⟩ := h z hz
    have hs := axis_smooth L.j (a.map_target hz') hi'
    rw [a.right_inv hz'] at hs
    exact hs.contDiffWithinAt
  · intro z hz
    obtain ⟨hz',_,_,hi',_⟩ := h z hz
    have hs := axis_connection L he (a.map_target hz') hi'
    dsimp only at hs
    rw [a.right_inv hz'] at hs
    have hm : dc (-g) z = -dc g z := by
      unfold dc
      rw [((hv z hz).1.differentiableAt (by simp)).hasFDerivAt.neg.fderiv,map_neg]
    exact hm.trans (((congrArg Neg.neg (hv z hz).2).trans hs.symm))

include he hd ht in
theorem window_of_geometry {k : J} {x : X} (hw : GeometricWindow L R k x) :
    AxisWindow L R T k x := by
  obtain ⟨W,ho,hp,hx,hU,hτ,hV,y,hs,hy,hL,hR⟩ := hw
  exact ⟨W,ho,hp,hx,hU,hτ,hV,y,hs,hy,hL.mem.1,hL.mem.2,hR.mem.2,hL.same,hR.same,
    along_of_axis_slice L T he hd ht hL,along_of_axis_slice R T he hd ht hR⟩

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.axis_connection
#print axioms KT3.SerreRestriction.StepTwo.along_of_axis_slice
#print axioms KT3.SerreRestriction.StepTwo.window_of_geometry
