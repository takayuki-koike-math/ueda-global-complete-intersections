import FlatIdealAdapted
import NormalCharacter

/-! # Choosing defining functions matched to flat conormal frames -/
open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.FlatIdeal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {U V W : Opens X} {O : Opens Y} {y : Y}

open AnalyticGeometry.Cartier.Pullback

variable {M : Modules.Mod AX.object.space.toRingedSpace}

open ANNS.ChapterIII.ComplexTangent Potentials.FlatLines HolBundle KT3.IdealSequence KT3.LaurentFamily
attribute [local instance] OrderedCech.has_ext
variable [CompactSpace X] [T2Space X] {q : ℕ}
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))

theorem conormal (hf : HasFlatStructure (normalLine hi bx by')) :
    SpaceBundle.Flat.definition_2_123 A.object (pull i (sheaf i)) 1 := by
  let := bx.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1+1)) X
  have he : lineClass (sheaf i) (rank_one hi bx by') = Line.cl (idealLine hi bx by') :=
    (class_eq_iff _ (idealLine hi bx by').rank).mpr ⟨idealLineIso hi bx by'⟩
  obtain ⟨u,hu⟩ := FlatPicard.character A (normalLine hi bx by') hf
  apply (sheaf_image_iff (R := A.object) (FramePullback.invertible (ringed i)
    (show Modules.Invertible (sheaf i) from rank_one hi bx by'))).mp
  refine ⟨-u,?_⟩
  rw [map_neg,hu,← Intersection.restrict_apply i (show Modules.Invertible (sheaf i) from rank_one hi bx by'),he]
  have hn : Line.cl (normalLine hi bx by') =
      Intersection.restrictLine i (Line.cl (Line.dual (idealLine hi bx by'))) :=
    IntrinsicNormal.normal_class hi bx by'
  rw [hn,Line.dual_class,map_neg,neg_neg]

/-- Along Y the ambient frames restrict to frames of a single unitary flat structure.
The ambient transitions themselves can vary off Y. -/
theorem choose (hf : HasFlatStructure (normalLine hi bx by')) :
    ∃ (G : Y → Opens X) (b : ∀ p, Frame (sheaf i) (G p)),
      (∀ p, i.val.base p ∈ G p) ∧
      ∀ p q y, i.val.base y ∈ G p → i.val.base y ∈ G q →
        ‖LinePull.coeffAt b p q (i.val.base y)‖ = 1 :=
  by
    let := bx.charted
    let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1+1)) X
    exact ambient_of_flat hi (rank_one hi bx by') (conormal hi bx by' hf)

end
end KT3.FlatIdeal
#print axioms KT3.FlatIdeal.conormal
#print axioms KT3.FlatIdeal.choose
