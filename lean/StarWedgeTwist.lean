import StarWedgeAdjoint
import TwistedWedge

/-! # Restriction of the metric wedge adjoint to the twisted polar complex -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge ComplexTangent
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.AntiParameter
noncomputable section
open CanonicalDual StarWedge
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n r : ℕ}
    {B : HolBundle.Object A r} {V : Type} [AddCommGroup V] [Module ℂ V]
    {b : A.Pure n} (T : AntiParameter B V) (g : Fundamental.Metric b)
    (h : (dualPresentation B).Metric)
    (q : ℕ) (a : V) (y : (dualPresentation B).Form ⊤ n (q+1)) (hq : q+1 ≤ n)

include hq in
theorem exists_adjoint [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] :
    ∃ x : (dualPresentation B).Form ⊤ n q, ∀ u : (dualPresentation B).Form ⊤ n q,
      l2 g h ((dualPresentation B).asMixed ⊤ n (q+1) y)
        ((dualPresentation B).asMixed ⊤ n (q+1) (T.wedge n q a u)) =
      l2 g h ((dualPresentation B).asMixed ⊤ n q x) ((dualPresentation B).asMixed ⊤ n q u) := by
  exact ANNS.ChapterIII.StarWedge.exists_adjoint g h (T.form a) (T.typed a) y le_rfl hq

end
end KT3.AntiParameter
#print axioms KT3.AntiParameter.exists_adjoint
