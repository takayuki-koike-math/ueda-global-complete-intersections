import DPCanonical
import DPFlagPicard

/-! # The corrected line on a point blow-up and its anticanonical power -/

open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open HolBundle AnalyticGeometry
variable {X : TopCat.{0}} [T1Space X] {A : Atlas X} {p : X}
  (c : Center A p n) (b : A.Pure (n+1)) (F : HolBundle.Object A 1)

/-- The pullback twisted by the negative of the reduced exceptional divisor. -/
def corrected : HolBundle.Object c.atlas 1 :=
  Line.tensor (F.data.pullObject c.regular) (Line.dual (Radial.divisorLine c))

theorem corrected_class :
    Line.cl (corrected c F) = Intersection.restrictLine c.morphism (Line.cl F) -
      (show Picard.Classes c.atlas.object from Line.cl (Radial.divisorLine c)) := by
  unfold corrected Center.morphism
  rw [Adjunction.pull_class,Line.tensor_class,Line.dual_class,sub_eq_add_neg]

theorem anticanonical (hF : -Line.cl (Tangent.canonical b) = n • Line.cl F) :
    Line.cl (Line.dual (Tangent.canonical (c.pure b))) =
      Line.cl (Line.power (corrected c F) n) :=
  anticanonical_class c.morphism _ _ _ F (Line.cl (Radial.divisorLine c))
    (canonical c b) (corrected_class c F) hF

theorem canonical_iso :
    HolBundle.Isomorphic (Tangent.canonical (c.pure b))
      (Line.tensor ((Tangent.canonical b).data.pullObject c.regular)
        (Line.power (Radial.divisorLine c) n)) := by
  apply (Line.eq_iff _ _).mp
  rw [Line.tensor_class,Line.power_class]
  have h := canonical c b
  unfold Center.morphism at h
  rw [Adjunction.pull_class] at h
  exact h

theorem anticanonical_iso
    (hF : HolBundle.Isomorphic (Line.dual (Tangent.canonical b)) (Line.power F n)) :
    HolBundle.Isomorphic (Line.dual (Tangent.canonical (c.pure b)))
      (Line.power (corrected c F) n) := by
  apply (Line.eq_iff _ _).mp
  apply anticanonical c b F
  have he := (Line.eq_iff _ _).mpr hF
  rw [Line.dual_class,Line.power_class] at he
  exact he

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.corrected_class
#print axioms KT3.CI.DP.Blow.anticanonical
#print axioms KT3.CI.DP.Blow.canonical_iso
#print axioms KT3.CI.DP.Blow.anticanonical_iso
