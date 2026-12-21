import ANNS.ChapterIII.UedaFlatFrames
import ANNS.ChapterIII.LineCechPull

/-! # Recovering a flat presentation from pointwise transition formulas -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open UedaEstimate UedaEstimate.Cech Descent Descent.Frame
open OrderedCech OrderedCech.Comparison
open AnalyticGeometry.Potentials.FlatLines
open scoped Classical
namespace KT3.LinePull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

attribute [local instance] OrderedCech.has_ext
variable {Y : TopCat.{0}} (A : Atlas Y) {J : Type} {O : J → Opens Y}
    {M : Modules.Mod A.object.space.toRingedSpace} (b : ∀ j, Frame M (O j))
    (cov : iSup O = ⊤) (N : Edges O Torus)

theorem presents_of_coeff (h : ∀ t : Fin 2 → J, ∀ p : meet O t,
    A.object.value (U := meet O t) p
      (coeff (b (t 0)) (b (t 1)) (T := meet O t) (fun _ hx => hx 0) (fun _ hx => hx 1)) =
        transition N (t 0) (t 1) p.val) :
    UedaEstimate.Bundle.Presents (R := A.object) b cov N := by
  funext t
  apply Line.readUnit_ext (A := A)
  intro p
  let c := coeff (b (t 0)) (b (t 1)) (T := meet O t) (fun _ hx => hx 0) (fun _ hx => hx 1)
  have hv := valAt_inclusion (R := A.object) (U := meet O t) (N t) p
  change _ = UedaEstimate.point ((N t).val p) at hv
  have he := h t p
  rw [transition,Transition.value_eq N t p] at he
  have hl := Atlas.value (A := A) (W := meet O t)
    (toUnit A.object ((inclusion A.object).hom.app (op (meet O t)) (N t))).val p
  exact hl.symm.trans (hv.trans (he.symm.trans (Atlas.value (A := A) (W := meet O t) c p)))

theorem transition_neg {i j : J} {p : Y} (hi : p ∈ O i) (hj : p ∈ O j) :
    transition (-N) i j p = (transition N i j p)⁻¹ := by
  have hp : p ∈ meet O ![i,j] := by intro k; fin_cases k <;> assumption
  have eq : Transition.value (-N) i j p = -Transition.value N i j p :=
    (Transition.value_eq (-N) ![i,j] ⟨p,hp⟩).trans
      (congrArg Neg.neg (Transition.value_eq N ![i,j] ⟨p,hp⟩).symm)
  rw [transition,transition,eq,← zero_sub,point_sub,show UedaEstimate.point 0 = 1 from rfl,one_div]

theorem class_neg (cl : Cech.Closed N) (hn : Cech.Closed (-N)) :
    Cech.classOf cov (-N) hn = -Cech.classOf cov N cl := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Cech.add_class cov (-N) N hn cl]
  unfold Cech.classOf
  have hz := (cl_zero_iff (-N+N) (by rw [neg_add_cancel,map_zero])).mpr
    ⟨0,by rw [map_zero,neg_add_cancel]⟩
  rw [hz,map_zero]

end
end KT3.LinePull
#print axioms KT3.LinePull.presents_of_coeff
#print axioms KT3.LinePull.transition_neg
#print axioms KT3.LinePull.class_neg
