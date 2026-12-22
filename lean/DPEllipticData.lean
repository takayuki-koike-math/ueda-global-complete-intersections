import ANNS.ChapterIII.CurveCanonicalTypes
import ANNS.ChapterIII.CurveDoublePoint

/-! # Curve data in §2. The canonical line of a genus-one curve and the point twist -/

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
open CurveIndex Cartier Cartier.Twist Principal
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1)

theorem elliptic_canonical (h : genus A = 1) :
    Nonempty (Tangent.omega b 1 ≅ (Line.trivial A).sheaf) := by
  have e : Line.cl (Tangent.canonical b) = Line.cl (Line.trivial A) :=
    ((genus_one_iff_canonical b).mp h).trans (Line.zero A).symm
  obtain ⟨i⟩ := (HolBundle.isomorphic_iff _ _).mp ((Line.eq_iff _ _).mp e)
  exact ⟨(Tangent.canonicalIso b).symm ≪≫ i⟩

theorem point_twist_degree (L F : HolBundle.Object A 1) (q : X)
    (d : algebraicDegree b (Line.cl F) = 1)
    (e : Line.cl L = (show Picard.Classes A.object from Line.cl F) -
      pic (pointDivisor A.manifold (A.pure_iff.mpr b) q)) :
    algebraicDegree b (Line.cl L) = 0 := by
  rw [e,map_sub,d,point_value b,sub_self]

end
end KT3.CI.DP
#print axioms KT3.CI.DP.elliptic_canonical
#print axioms KT3.CI.DP.point_twist_degree
