import ANNS.ChapterIII.FlatLineCriterionSections
import ANNS.ChapterIII.ReductionRegularSet
import ANNS.ChapterIII.SerreSheafGroup
import ANNS.ChapterIII.LineBundleOperations

/-! # §5. Vanishing in degree zero for nontrivial unitary flat lines

ANNS III.2.197 concerns the same derived section group as the group
in Serre duality. The unitary character of a power is obtained via
the homomorphism to the Picard group.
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
open Potentials.FlatLines

variable (L : HolBundle.Object A 1)
    (flat : SpaceBundle.Flat.definition_2_123 A.object L.sheaf 1)

include flat in
theorem flat_power (d : ℕ) :
    SpaceBundle.Flat.definition_2_123 A.object (Line.power L d).sheaf 1 := by
  obtain ⟨u,hu⟩ := (sheaf_image_iff (R := A.object) L.rank).mpr flat
  apply (sheaf_image_iff (R := A.object) (Line.power L d).rank).mp
  refine ⟨d • u,?_⟩
  change sheafI A.object (d • u) = Line.cl (Line.power L d)
  rw [map_nsmul,Line.power_class,hu]
  rfl

include flat in
theorem flat_dual :
    SpaceBundle.Flat.definition_2_123 A.object (Line.dual L).sheaf 1 := by
  obtain ⟨u,hu⟩ := (sheaf_image_iff (R := A.object) L.rank).mpr flat
  apply (sheaf_image_iff (R := A.object) (Line.dual L).rank).mp
  refine ⟨-u,?_⟩
  change sheafI A.object (-u) = Line.cl (Line.dual L)
  rw [map_neg,Line.dual_class,hu]
  rfl

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]

include flat in
theorem flat_h0 (hn : Line.cl L ≠ 0) :
    Subsingleton (Serre.Group A L.sheaf 0) := by
  let : CompactSpace A.object.space := (inferInstance : CompactSpace X)
  let : ConnectedSpace A.object.space := (inferInstance : ConnectedSpace X)
  obtain ⟨hf,hd,hc⟩ := FlatLine.via_class (example_2_31_i A.manifold)
    (Components.manifold_reduced A.manifold) L.rank flat
  let : Module.Finite ℂ (Serre.Group A L.sheaf 0) := hf
  exact Module.finrank_zero_iff.mp (hd.resolve_right (fun e => hn (hc.mp e)))

end
end KT3.CI.DP
#print axioms KT3.CI.DP.flat_power
#print axioms KT3.CI.DP.flat_dual
#print axioms KT3.CI.DP.flat_h0
