import DPDegreeDensity
import ANNS.ChapterIII.CurvePullClass
import ANNS.ChapterIII.ChernNaturality

/-! # §5. The restricted curvature represents the class of the lower polarization -/
open CategoryTheory Set Function Filter TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open AnalyticGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Degree
noncomputable section

open Bidegree Bidegree.WithFrame
open HolBundle.Presentation
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open Bidegree.WithFrame.Connection CurrentDR CurrentDR.Pairing ChernProduct

variable {S T : Stage} {n : ℕ} (C : Cut S T n)
    [T2Space S.X] [SecondCountableTopology S.X]
    [T2Space T.X]

def restricted (g : T.L.data.Metric) : (line S.A).ClosedReal ⊤ 2 :=
  (line T.A).pullCycle (F := projection C) (line S.A) (project_hol C) ⊤ 2 (cycle ⟨T.L,g⟩)

variable [CompactSpace S.X] [CompactSpace T.X]

theorem restricted_class (g : T.L.data.Metric) (h : S.L.data.Metric) :
    (line S.A).drClass ⊤ 2 (restricted C g) = cl (A := S.A) ⟨S.L,h⟩ := by
  let P := T.L.data.pullObject (project_hol C)
  let t := P.data.metric_exists.some
  have he := CurveMass.square (F := projection C) P.data (project_hol C) (g.chernCocycle ⊤)
  have hu := g.proposition_2_22_natural (F := projection C) (project_hol C) t
  have hv : Line.cl P = Line.cl S.L := by
    have hmap : Atlas.morphism (project_hol C) = C.i := by
      apply Functions.morphism_ext
      exact projected_map C
    exact (Adjunction.pull_class T.L (project_hol C)).symm.trans
      ((congrArg (fun f : S.A.object ⟶ T.A.object =>
        Intersection.restrictLine f (Line.cl T.L)) hmap).trans C.line)
  exact he.trans ((congrArg (P.data.pullDR (F := 𝟙 S.X) (line S.A)
    (Atlas.identity S.A) ⊤ 2) hu).trans
      (cl_congr (example_2_31_i S.A.manifold) ⟨P,t⟩ ⟨S.L,h⟩ (congrArg _ hv)))

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.restricted_class
