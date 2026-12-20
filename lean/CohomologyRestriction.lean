import IdealSequence
import ANNS.ChapterII.CechBaseSingular

/-! # Restriction on H¹ and change of coefficients for a complex embedding. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry.Picard
open OrderedCech.Comparison.BaseMap
open Oka.Grauert.Serre (mult)
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO

namespace KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} (i : A.object ⟶ AX.object)

abbrev base : Y ⟶ X := i.val.base

abbrev pullUnit : Cech.Class X Torus →+ Cech.Class Y Torus := pullConstant (base i) Torus 1
abbrev pullReal : Cech.Class X ℝ →+ Cech.Class Y ℝ := pullConstant (base i) ℝ 1

theorem pull_turn (x : Cech.Class X ℝ) :
    pullUnit i (onClass X turn x) = onClass Y turn (pullReal i x) := by
  refine pullSheaf_square (base i) (constant _ ℝ) (constant _ Torus)
    (change _ turn) (change _ turn) ?_ x
  ext U s
  rfl

abbrev pullHol := pullSheaf (base i) (G := O A.object) (restriction i) 1

abbrev compareDirect :=
  pullSheaf (base i) (G := O A.object) (𝟙 (direct i)) 1

theorem compare_restrict (x : Hs (O AX.object) 1) :
    compareDirect i (Sheaf.H.map (restriction i) 1 x) = pullHol i x := by
  have h := pullSheaf_square (base i) (G := O A.object) (G' := O A.object)
    (restriction i) (𝟙 (direct i)) (restriction i) (𝟙 (O A.object)) (by simp) x
  exact h.trans (OrderedCech.Comparison.map_id _)

theorem real_square :
    reals AX.object ≫ restriction i =
      constant (base i) ℝ ≫ (push (base i)).map (reals A.object) := by
  ext U s
  apply Subtype.ext
  funext y
  let c := Complex.ofRealHom.toAddMonoidHom
  let V := (Opens.map (base i)).obj U.unop
  let t := (constant (base i) ℝ).hom.app U s
  change (i.val.c.app U (constantsOn AX.object c U.unop s)).val y =
    (constantsOn A.object c V t).val y
  rw [← Atlas.value (A := A), ← Atlas.value (A := A)]
  exact (LocRingSpC.remark_3_95 i (V := U.unop) y _).trans
    ((constants_value AX.object c s _).trans (constants_value A.object c t y).symm)

theorem pull_real (x : Cech.Class X ℝ) :
    pullHol i (Sheaf.H.map (reals AX.object) 1 x) =
      Sheaf.H.map (reals A.object) 1 (pullReal i x) :=
  pullSheaf_square (base i) (constant _ ℝ) (restriction i)
    (reals AX.object) (reals A.object) (real_square i) x

abbrev times (R : LocRingSpC) (c : ℂ) : O R ⟶ O R :=
  mult (SheafOfModules.unit (structureSheaf R)) (R.scalar c)

theorem scalar_square (c : ℂ) :
    times AX.object c ≫ restriction i =
      restriction i ≫ (push (base i)).map (times A.object c) := by
  ext U s
  let t : Sections AX.object.space U.unop := s
  let w : Sections A.object.space ((Opens.map i.val.base).obj U.unop) := i.val.c.app U s
  let a := Ringed.constants AX.object.space AX.object.scalar U.unop c
  let b := Ringed.constants A.object.space A.object.scalar ((Opens.map i.val.base).obj U.unop) c
  change i.val.c.app U (a * t) = b * w
  have he : (i.val.c.app U).hom a = b := (LocRingSpC.compatible_iff _).mp i.property U.unop c
  exact (map_mul (i.val.c.app U).hom a t).trans (congrArg (fun u => u * w) he)

def holLinear : Hs (O AX.object) 1 →ₗ[ℂ] Hs (O A.object) 1 where
  __ := pullHol i
  map_smul' c x := pullSheaf_square (base i) (G := O A.object) (G' := O A.object)
    (restriction i) (restriction i) (times AX.object c) (times A.object c) (scalar_square i c) x

end
end KT3.IdealSequence
#print axioms KT3.IdealSequence.pull_turn
#print axioms KT3.IdealSequence.compare_restrict
#print axioms KT3.IdealSequence.pull_real
#print axioms KT3.IdealSequence.holLinear
