import SliceZero

/-! # The unitary flat line on the hypersurface

Restriction through the slice and direct restriction give the same
Picard class on Y. ANNS III.2.130 characterizes flatness by membership
in the image of the unitary character map.
-/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section

open Descent AnalyticGeometry AnalyticGeometry.Cartier.Pullback
variable {X Y Z : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {B : Atlas Z}
    {i : A.object ⟶ AX.object} {a : A.object ⟶ B.object} {b : B.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace}

theorem pull_iso (hM : Modules.Invertible M) (e : a ≫ b = i) :
    Nonempty (FlatIdeal.pull a (FlatIdeal.pull b M) ≅ FlatIdeal.pull i M) := by
  apply (class_eq_iff (FramePullback.invertible (ringed a)
    (FramePullback.invertible (ringed b) hM)) (FramePullback.invertible (ringed i) hM)).mp
  have he := pull_class hM e
  rw [Intersection.restrict_apply a,Intersection.restrict_apply i] at he
  exact he

theorem pull_flat_iff (hM : Modules.Invertible M) (e : a ≫ b = i) :
    SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull a (FlatIdeal.pull b M)) 1 ↔
      SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1 := by
  have ha := FramePullback.invertible (ringed a) (FramePullback.invertible (ringed b) hM)
  have hi := FramePullback.invertible (ringed i) hM
  rw [← sheaf_image_iff (R := A.object) ha,← sheaf_image_iff (R := A.object) hi,
    (class_eq_iff ha hi).mpr (pull_iso hM e)]

theorem pull_flat (hM : Modules.Invertible M) (e : a ≫ b = i)
    (hf : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1) :
    SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull a (FlatIdeal.pull b M)) 1 :=
  (pull_flat_iff hM e).mpr hf

end
end KT3.CI

#print axioms KT3.CI.pull_iso
#print axioms KT3.CI.pull_flat_iff
#print axioms KT3.CI.pull_flat
