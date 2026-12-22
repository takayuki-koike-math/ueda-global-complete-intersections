import DPDegreeWeight

/-! # §5. Pulling the differential form back to the actual lower manifold -/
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

open HolBundle.Presentation
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open MeasureTheory HolBundle.Presentation Bidegree.WithFrame Bidegree.WithFrame.Connection
open CurrentDR CurrentDR.Pairing ChernProduct CurveMass DivisorMetric
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Source
open AnalyticGeometry.Integration.Restriction HodgeVolume Atlas.Paired
open ANNS.OrientedAtlasIntegral

variable {S T : Stage} {n : ℕ} (C : Cut S T n)
    [T2Space S.X] [SecondCountableTopology S.X]
    [T2Space T.X] [SecondCountableTopology T.X]

abbrev projection : S.X ⟶ T.X := projected (source C)

omit [T2Space T.X] [SecondCountableTopology T.X] in
theorem projected_map : (projection C) = C.i.val.base :=
  congrArg (fun f : S.A.object ⟶ T.A.object => f.val.base) (source_map C)

omit [T2Space T.X] [SecondCountableTopology T.X] in
theorem project_hol : S.A.Regular T.A (projection C) := by
  rw [projected_map]
  exact Atlas.regular_of_morphism C.i

def pull {k : ℕ} (v : (line T.A).RealForms ⊤ k) : (line S.A).RealForms ⊤ k :=
  (line T.A).pullReal (F := (projection C))
    (line S.A) (project_hol C) ⊤ k v

variable (v : (line T.A).RealForms ⊤ (n*2))

theorem density (y : S.X) {z : Model n} (hz : z ∈ (coord (chartDim C.small) y).target) :
    (source C).density T.A.manifold (chartDim C.large) (chartDim C.small) (windows C)
      (ambientForm C.large (windows C) v) y z =
    2^n * Bidegree.density n
      (coeff (baseChart_admitted C.small y) (pull C v) (Atlas.Paired.join n z)) := by
  let b := chartDim C.small
  let u := Atlas.Paired.join n z
  let t := (b.coord y).symm u
  let F : S.X ⟶ T.X := projected (source C)
  have ht : t ∈ (b.coord y).source := (b.coord y).map_target hz.2
  have hq := (chartDim C.large).mem (F t)
  rw [density_pull C.large (windows C) (source C) b v y hz]
  have hr := pullReal_at (F := F) (line T.A) (line S.A) (project_hol C)
    v (full (baseChart_admitted C.small y)) (full (baseChart_admitted C.large (F t)))
    (y := t) ht hq (show F t ∈ (⊤ : Opens T.X) from trivial)
  rw [← coeff_at (baseChart_admitted C.small y) _ ht,
    ← coeff_at (x := F t) (baseChart_admitted C.large (F t)) v hq] at hr
  have he : coeff (baseChart_admitted C.small y) (pull C v) u =
      coeff (b.admitted y) (pulled (source C) v) u := by
    refine Eq.trans ?_ (pulled_coeff C.large (source C) b v y (F t) (z := u) hz.2 hq).symm
    change coeff (baseChart_admitted C.small y) (pull C v) ((b.coord y) ((b.coord y).symm u)) =
      Bidegree.back (Jacobian.hol ((source C).viewC T.A.manifold
        (chartDim C.large) b y (F t)) ((b.coord y) ((b.coord y).symm u))) _ at hr
    rw [(b.coord y).right_inv (show u ∈ (b.coord y).target from hz.2)] at hr
    exact hr
  rw [he]

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.projected_map
#print axioms KT3.CI.DP.Degree.density
