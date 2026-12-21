import ANNS.ChapterIII.UnitaryLineClasses
import ANNS.ChapterIII.AdjunctionPull
import ANNS.ChapterIII.UedaFlatFrames
import ANNS.ChapterII.CechBaseSingular

/-! # Naturality of the unitary character in the holomorphic Picard group -/
open CategoryTheory TopologicalSpace Opposite
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.ComplexGeometry HolBundle AnalyticGeometry
open Potentials.FlatLines OrderedCech.Comparison.BaseMap
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.FlatPicard
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}

open Cartier.Pullback

variable {f : Y → X} (hf : A.Regular AX f)

theorem unit_square :
    inclusion AX.object ≫ FramePullback.onUnits (ringed (Atlas.morphism hf)) =
      constant (Adjunction.base hf) Torus ≫ (push (Adjunction.base hf)).map
        (inclusion A.object) := by
  ext U s
  apply Line.readUnit_ext (A := A) (T := pre (Adjunction.base hf) U.unop)
  intro p
  have h1 := valAt_inclusion (R := AX.object) (U := U.unop) s
    ⟨f p.val,p.property⟩
  have h2 := valAt_inclusion (R := A.object) (U := pre (Adjunction.base hf) U.unop)
    ((constant (Adjunction.base hf) Torus).hom.app U s) p
  unfold valAt at h1 h2
  rw [Atlas.value (A := AX) (W := U.unop)] at h1
  rw [Atlas.value (A := A) (W := pre (Adjunction.base hf) U.unop)] at h2
  exact h1.trans h2.symm

theorem pull (u : Cech.Class X Torus) :
    Intersection.restrictLine (Atlas.morphism hf) (sheafI AX.object u) =
      sheafI A.object (pullConstant (Adjunction.base hf) Torus 1 u) := by
  apply (Descent.remark_3_104 _).injective
  apply (comparison (R := A.object) (hol A.object)).injective
  change globalMap (hol A.object) 1
    (Descent.remark_3_104 _ (FramePullback.picMap (ringed (Atlas.morphism hf)) _)) =
    globalMap (hol A.object) 1 (Descent.remark_3_104 _ (sheafI A.object _))
  rw [FramePullback.natural,← pullSheaf_global,sheafI_map,sheafI_map]
  exact pullSheaf_square _ _ _ _ _ (unit_square hf) _

end
end KT3.FlatPicard
#print axioms KT3.FlatPicard.unit_square
#print axioms KT3.FlatPicard.pull
