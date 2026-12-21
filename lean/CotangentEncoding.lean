import KahlerPullback

/-! # Fiberwise description of the degree-zero Dolbeault comparison -/
namespace KT3.Covectors
open CategoryTheory TopologicalSpace Filter Topology
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Bidegree
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : TopCat.{0}} {A : Atlas X} {n : ℕ} (b : A.Pure n)

open KT3.KahlerOne

abbrev bundle := Tangent.valued b 1 (Line.trivial A)
def iso := Tangent.omegaTrivial b 1 ≪≫ Tangent.omegaOne b
def fiber (x : X) := (bundle b).data.fiberIso (Tangent.cotangent b).data (iso b) x
def enc := Tangent.omegaEncoding b 1 (Line.trivial A)
def liftSection (u : HolOne b) :=
  (Tangent.cotangent b).data.mapHol (bundle b).data (iso b).inv ⊤ u

theorem cycle_point (u : HolOne b) (a : (Forms A).Display) {x : X} (hx : x ∈ a.base) :
    Presentation.Form.point (cycle b u).val a x 0 =
      (enc b).read a x ((fiber b x).symm (u.val ⟨x,trivial⟩)) 0 := by
  let e := ANNS.NonnegativeCohomology.zeroEquiv ((Forms A).dbar ⊤ 1)
    (fun _ w => (Forms A).dbar_square w)
  let t := (enc b).kernelEquiv ⊤ (liftSection b u)
  change Presentation.Form.point (e (e.symm t)).val a x 0 = _
  rw [e.apply_symm_apply]
  exact (enc b).toForm_apply (liftSection b u) a hx (by trivial) 0

end
end KT3.Covectors
#print axioms KT3.Covectors.cycle_point
