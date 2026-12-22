import DPPointBlowup
import DPCanonicalFormula
import DPPositive
import DelPezzo

/-! # A polarized point blow-up supplies the input for the cohomology and metric arguments -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

open AnalyticGeometry KodairaEmbedding
attribute [local instance] OrderedCech.has_ext

namespace KT3.CI.DP
noncomputable section


open CurveIndex Cartier Cartier.Twist Principal


/-- Realization of one stage of the upper flag as the point blow-up of the
corresponding lower manifold. The line is the pullback polarization
twisted by the negative reduced exceptional divisor. -/
inductive PointModel (V : Stage) (k : ℕ) : Stage → Prop
  | present [T2Space V.X] [CompactSpace V.X] (p : V.X)
      (c : PointBlowup.Center V.A p (k+1)) (b : V.A.Pure (k+2))
      (L E : HolBundle.Object c.atlas 1)
      (exc : Blow.Exceptional c E)
      (twist : Line.cl L = Intersection.restrictLine c.morphism (Line.cl V.L) -
        (show Picard.Classes c.atlas.object from Line.cl E))
      (g : Fundamental.Metric (c.pure b)) (hg : g.Kahler) :
      PointModel V k ⟨TopCat.of c.space,c.atlas,L⟩

theorem PointModel.realize {V S : Stage} {k : ℕ} (P : PointModel V k S)
    (b : V.A.Pure (k+2)) (h : V.L.data.Metric) (hp : h.IsPositive)
    (hi : -Line.cl (Tangent.canonical b) = (k+1) • Line.cl V.L) :
    ∃ D : Modification S (k+2),
      Line.cl (Line.dual (Tangent.canonical D.up)) = Line.cl (Line.power S.L (k+1)) := by
  cases P with
  | present p c b' L E exc twist g hg =>
    obtain ⟨a,ha⟩ := anticanonical_positive b V.L h hp hi
    obtain ⟨m,hm⟩ := kahler_of_positive b V.L h hp
    exact ⟨point_modification c b L a ha m hm g hg,
      anticanonical_class c.morphism (Tangent.canonical (c.pure b)) L (Tangent.canonical b)
        V.L (Line.cl E) (Blow.canonical_class c b exc) twist hi⟩

theorem Modification.reindex {S : Stage} {k l : ℕ} (D : Modification S (k+2))
    (b : S.A.Pure l) (he : k+2 = l)
    (h : Line.cl (Line.dual (Tangent.canonical D.up)) = Line.cl (Line.power S.L (k+1))) :
    Line.cl (inverseCanonical b) = Line.cl (Line.power S.L (k+1)) := by
  subst l
  exact h

end
end KT3.CI.DP
#print axioms KT3.CI.DP.PointModel.realize
#print axioms KT3.CI.DP.Modification.reindex
