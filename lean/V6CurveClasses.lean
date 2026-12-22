import V6Hypersurface
import V6FiniteType

/-! # Introduction. Exclusion of class (γ) after Corollary 1.2 -/
open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle ComplexTangent AnalyticGeometry
open KT3.IdealSequence KT3.LaurentFamily
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section

variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (2)) (by' : A.Pure (1))


open Hypersurface AnalyticGeometry.Potentials.FlatLines AnalyticGeometry.Cartier.Pullback

/-- In the setting of the introduction the normal bundle is unitary flat. -/
def ClassAlpha : Prop := FiniteType i (equations hi bx by')

def ClassBeta : Prop := HypersurfaceInfiniteType hi bx by' ∧
  ∃ V : Opens X, (∀ p, i.val.base p ∈ V) ∧ FlatOn (divisorLine hi bx by').sheaf V

def ClassGamma : Prop := HypersurfaceInfiniteType hi bx by' ∧ ¬ ClassBeta hi bx by'

variable [CompactSpace X] [ConnectedSpace X] [ConnectedSpace Y]
    (g : Fundamental.Metric bx) (hk : g.Kahler)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal hi bx by').sheaf 1)

include g hk flat in
theorem no_class_gamma : ¬ ClassGamma hi bx by' := by
  rintro ⟨h,hn⟩
  exact hn ⟨h,corollary_1_2 hi bx by' g hk flat h⟩

include g hk flat in
theorem curve_classes :
    (ClassAlpha hi bx by' ↔ ¬ HypersurfaceInfiniteType hi bx by') ∧
    (ClassBeta hi bx by' ↔ HypersurfaceInfiniteType hi bx by') ∧
    ¬ ClassGamma hi bx by' := by
  have hM := (divisorLine hi bx by').rank
  have hm := FramePullback.invertible (ringed i) hM
  have hf : SpaceBundle.Flat.definition_2_123 A.object
      (FlatIdeal.pull i (divisorLine hi bx by').sheaf) 1 := by
    have hn : Line.cl (IntrinsicNormal.normal hi bx by') =
        Intersection.restrictLine i (lineClass _ hM) := IntrinsicNormal.normal_class hi bx by'
    rw [← sheaf_image_iff (R := A.object) hm,← Intersection.restrict_apply i hM,← hn]
    exact (sheaf_image_iff (R := A.object) (IntrinsicNormal.normal hi bx by').rank).mpr flat
  exact ⟨(definition_2_3 hi bx by' hM hf (canonical_transverse hi bx by')).1,
    ⟨fun h => h.1,fun h => ⟨h,corollary_1_2 hi bx by' g hk flat h⟩⟩,
    no_class_gamma hi bx by' g hk flat⟩

end
end KT3.CI

#print axioms KT3.CI.no_class_gamma
#print axioms KT3.CI.curve_classes
