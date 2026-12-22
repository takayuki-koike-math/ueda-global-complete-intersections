import DPEllipticTrace
import ANNS.ChapterIII.SerreMetricExistence

/-! # A degree-zero line on a compact connected curve is unitary flat

Integration detects the top Dolbeault class. Its vanishing yields a
global primitive of the curvature, and the real scalar ∂∂̄ lemma gives
a single potential for the adjusted local frames.
-/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open AnalyticGeometry
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
open HolBundle.Presentation Dolbeault ScalarForms ScalarForms.Smooth Hodge
open CurveIndex

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) (L : HolBundle.Object A 1)

theorem degree_zero_flat (h : algebraicDegree b (Line.cl L) = 0) :
    SpaceBundle.Flat.definition_2_123 A.object L.sheaf 1 := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  let k := L.data.metric_exists.some
  have ht : Curve.mass g (Flatness.curvature k) = 0 := by
    rw [Curve.mass_degree g L k,h,Int.cast_zero]
  obtain ⟨u,hu⟩ := Curve.primitive_of_mass g ht
  have he : Exact (Flatness.curvature k) := by
    refine (exact_iff _).mpr ⟨u,0,form_excess b (Or.inl (by decide)) _,map_zero _,?_⟩
    rw [map_zero,add_zero,hu]
  obtain ⟨f,hr,hf⟩ := lemma_2_125_real g g.kahler_curve he (Flatness.curvature_real k)
  choose d hd hb hw using Flatness.adjusted_frames k f hr hf
  exact Flatness.flat_of_equal k d hd hb fun i j x hi hj => (hw i x hi).trans (hw j x hj).symm

end
end KT3.CI.DP
#print axioms KT3.CI.DP.degree_zero_flat
