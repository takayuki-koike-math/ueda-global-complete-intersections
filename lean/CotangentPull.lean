import CotangentFiber
import ProductCotangent

/-! # Actual cotangent readers and pullback under the hypersurface inclusion -/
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
variable (c : OpenPartialHomeomorph X (H n)) (hc : A.Admits ⟨n,c⟩)

def two (z u w : H n) : (Forms A).Form ⊤ 2 0 →ₗ[ℂ] ℂ where
  toFun t := Frame.realize 2 (Presentation.Form.point t (display c hc) (c.symm z) 0) ![u,w]
  map_add' t s := by
    rw [Presentation.Form.point_add,map_add,ContinuousAlternatingMap.add_apply]
  map_smul' a t := by
    rw [Presentation.Form.point_smul,map_smul,ContinuousAlternatingMap.smul_apply]
    rfl

def atSection (x : X) : HolOne b →ₗ[ℂ] H n →L[ℂ] ℂ where
  toFun t := reader b c hc x (t.val ⟨x,trivial⟩)
  map_add' _ _ := map_add (reader b c hc x) _ _
  map_smul' _ _ := map_smul (reader b c hc x) _ _

variable {Y : TopCat.{0}} {AY : Atlas Y} {m : ℕ} (d : OpenPartialHomeomorph Y (H m))
    (hd : AY.Admits ⟨m,d⟩) (by' : AY.Pure m) (i : AY.object ⟶ A.object)

theorem pull (v : HolOne b) {p : Y} (hp : p ∈ d.source) (hi : i.val.base p ∈ c.source) :
    atSection by' d hd p (sections i b by' v) =
      (atSection b c hc (i.val.base p) v).comp
        (fderiv ℂ (c ∘ i.val.base ∘ d.symm) (d p)) := by
  change reader by' d hd p ((sections i b by' v).val ⟨p,trivial⟩) =
    (reader b c hc _ (v.val ⟨i.val.base p,trivial⟩)).comp _
  rw [value by' d hd _ hp,value b c hc v hi]
  exact read_pull (Presentation.Form.point_degree _ (display c hc) hi (by trivial) 0)
    (Presentation.Form.point_degree _ (display d hd) hp (by trivial) 0) _
    (sections_pull i b by' v (display d hd) (display c hc) p hp hi (by trivial))

end
end KT3.Covectors
#print axioms KT3.Covectors.two
#print axioms KT3.Covectors.pull
