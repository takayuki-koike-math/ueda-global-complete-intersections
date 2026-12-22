import DPPositiveModel
import DPCanonicalFano

/-! # The upper polarization on an ANNS point blow-up -/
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


variable (V : Stage) [T2Space V.X] [CompactSpace V.X] {k : ℕ}
    {p : V.X} (c : PointBlowup.Center V.A p (k+1))

abbrev pointStage : Stage := ⟨TopCat.of c.space,c.atlas,Blow.corrected c V.L⟩

theorem PointModel.of_center (b : V.A.Pure (k+2)) (g : Fundamental.Metric (c.pure b))
    (hg : g.Kahler) : PointModel V k (pointStage V c) :=
  PointModel.present p c b _ _ (Blow.Radial.presentation c) (Blow.corrected_class c V.L) g hg

end
end KT3.CI.DP
#print axioms KT3.CI.DP.PointModel.of_center
