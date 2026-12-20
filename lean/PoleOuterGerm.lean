import PanelOuter
import TwistPoleInclusion

/-! # Germs of the exterior test form in the unitary scalar display -/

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
    [SecondCountableTopology X] [CompactSpace X] [T2Space X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
open ANNS LaurentFamily KT3.Normal MovingChart Set Function

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover
variable (Q : ResidueStalks.Patch i bx by') (j : chartIndex bx)
    {x : X} (hx : x ∈ domain Q j)

abbrev active : DisplayRead (line AX) (H (q+1+1)) x :=
  (Q.frames hi hx.2).active (linear Q j x)

/-- Change from the chosen real chart to the unitary scalar display on
the residue patch. No normal transversality is required here. -/
def adaptedChart : (active hi Q j hx).Chart (chosen bx j x) where
  φ := φ Q j
  T := T Q j
  openT := openT Q j
  center := memT Q j hx
  smooth := smooth Q j
  into := fun _ h => Q.ambientTest.val.to_domain ⟨h.2,Set.mem_univ _⟩
  value := by
    unfold φ
    rw [Function.comp_apply,(chosen bx j).left_inv hx.1]
    rfl
  linear := derivative Q j hx

variable (a : PoleForm hi bx by') (u : HolOne bx) {z : H (q+1+1)}

theorem numerator_unitary (hz : z ∈ T Q j) :
    (adaptedChart hi Q j hx).numerator (Q.poleFrame hi) (Q.frames hi hx.2).h a z =
      numerator hi Q j a z := by
  let y := (chosen bx j).symm z
  let D := active hi Q j hx
  let F := Q.frames hi hx.2
  let P := D.poleDisplay F.e F.h
  have hm : y ∈ Q.U := hz.2
  have hr : y ∈ P.val.base := ⟨hm,Set.mem_univ y⟩
  have h1 := Presentation.Form.point_change a P.val (Q.poleDisplay hi) hr hm (by trivial) 0
  have h2 := Presentation.Form.point_change a (Q.poleDisplay hi) (Q.poleDisplay hi)
    hm hm (by trivial) 0
  have h := h1.trans h2.symm
  rw [Presentation.Form.point_eq a P.val P.property hr,
    Presentation.Form.point_eq a (Q.poleDisplay hi) le_top hm] at h
  exact congrArg (fun v : Bidegree.Alg (q+1+1) =>
    (Bidegree.Frame.realize (2*(q+1)) v).compContinuousLinearMap (fderiv ℝ (φ Q j) z)) h

theorem test_unitary (hz : z ∈ T Q j) :
    (adaptedChart hi Q j hx).test (antiForm bx u) z = antiValue Q j u z := by
  let y := (chosen bx j).symm z
  have hm : y ∈ Q.U := hz.2
  have hr : y ∈ Q.ambientTest.val.base := ⟨hm,Set.mem_univ y⟩
  have he : Q.ambientTest.val.coefficient Q.ambientScalar 0 0 y = 1 := by
    let F := (ProductBundle.bundle AX 1).localFrame ()
    have h : y ∈ (ProductBundle.bundle AX 1).U () := Set.mem_univ y
    have hw : F.write y (Pi.single 0 1) = (fun _ => 1) := by
      unfold F
      rw [Presentation.write_localFrame _ h,ProductBundle.write]
      funext m
      rw [Subsingleton.elim m 0,LinearMap.id_apply,Pi.single_eq_same]
    change Q.ambientTest.val.frame.read y (F.write y (Pi.single 0 1)) 0 = 1
    rw [hw,Q.scalar_one]
  have h1 := Presentation.Form.point_change (antiForm bx u)
    Q.ambientTest.val Q.ambientScalar hr hm (by trivial) 0
  rw [Fin.sum_univ_one,he,one_smul] at h1
  have h2 := DolbeaultPull.read_change (antiForm bx u) Q.ambientScalar Q.ambientScalar hm hm
    (by trivial)
  have h : Presentation.Form.point (antiForm bx u) Q.ambientTest.val y 0 =
      Presentation.Form.point (antiForm bx u) Q.ambientScalar y 0 := h1.trans h2.symm
  rw [Presentation.Form.point_eq _ Q.ambientTest.val Q.ambientTest.property hr,
    Presentation.Form.point_eq _ Q.ambientScalar le_top hm] at h
  exact congrArg (fun v : Bidegree.Alg (q+1+1) =>
    (Bidegree.Frame.realize 1 v).compContinuousLinearMap (fderiv ℝ (φ Q j) z)) h

variable [CompactSpace Y] [ConnectedSpace Y] {s : ℝ}

/-- Equality on an open neighbourhood in the integration chart, even at
a point of the boundary of the closed exterior. -/
theorem outer_germ (hs : 0 < s) (hρ : s ≤ radius hi gx by' x) :
    letI := bx.charted
    letI := bx.real ∞
    let D := active hi Q j hx
    let F := Q.frames hi hx.2
    let C := adaptedChart hi Q j hx
    coordinate (chosen bx j) (scalarForm (centers bx) (outer hi gx a u hs).val)
      =ᶠ[𝓝 (chosen bx j x)] fun z =>
        wedge ((D.equation (eqn Q.a) (C.φ z))⁻¹ • C.numerator F.e F.h a z)
          (C.test (antiForm bx u) z) := by
  let := bx.charted
  let := bx.real ∞
  intro D F C
  filter_upwards [extension_germ hi gx a hs Q j hx hρ,anti_germ hi u Q j hx,
    (openT Q j).mem_nhds (memT Q j hx)] with z he ht hz
  have hd : D.equation (eqn Q.a) (C.φ z) = denom Q j z :=
    congrArg (Atlas.extend (eqn Q.a)) ((bx.coord Q.q).left_inv (Q.sourceX hz.2))
  exact (outer_coordinate hi gx a u hs j z).trans
    (congrArg₂ wedge he ht |>.trans (by
      rw [hd]
      exact congrArg₂ wedge (congrArg ((denom Q j z)⁻¹ • ·)
        (numerator_unitary hi Q j hx a hz).symm) (test_unitary hi Q j hx u hz).symm))

end PoleChart
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.PoleChart.adaptedChart
#print axioms KT3.SerreRestriction.PoleChart.numerator_unitary
#print axioms KT3.SerreRestriction.PoleChart.test_unitary
#print axioms KT3.SerreRestriction.PoleChart.outer_germ