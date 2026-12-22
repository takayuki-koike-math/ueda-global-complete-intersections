import ANNS.ChapterIII.CurveCurvatureMass
import ANNS.ChapterIII.UnitaryLineCriterion
import ANNS.ChapterIII.HodgeStokes

/-! # The integral on the scalar top degree and its value on curvature -/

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
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
open HolBundle.Presentation Dolbeault ScalarForms ScalarForms.Smooth Hodge
open ANNS.NonnegativeCohomology MeasureTheory
open AnalyticGeometry.CurveIndex
open scoped ContDiff

namespace Curve
variable {p q : ℕ} {b : A.Pure 1} (g : Fundamental.Metric b)

def scalarBase (v : Sections A ⊤ p q) : ChernProduct.ScalarForm A where
  val j := coeff j.val le_top v
  change a c _ _ h := by
    have e := congrFun (Form.change v (standard a) (standard c) le_top le_top h) 0
    rw [standard_form a c] at e
    exact e

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem mass_integrable (v : Sections A ⊤ p q) :
    Integrable (Hodge.value g (scalarBase v)) (HodgeVolume.dV g) :=
  Carried.integrable g (fun _ _ _ h => (h trivial).elim) isCompact_univ

def mass : Sections A ⊤ 1 1 →ₗ[ℂ] ℂ where
  toFun v := Hodge.integral g (scalarBase v)
  map_add' u v := by
    rw [Hodge.integral,Hodge.integral,Hodge.integral,← integral_add
      (mass_integrable g u) (mass_integrable g v)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    obtain ⟨a,ha⟩ := (line A).displays_cover y
    simp only [Hodge.value_eq g _ ⟨a,le_top⟩ ha,localDensity,quotient,scalarBase,
      map_add,add_div]
  map_smul' c v := by
    rw [Hodge.integral,Hodge.integral,RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    obtain ⟨a,ha⟩ := (line A).displays_cover y
    simp only [Hodge.value_eq g _ ⟨a,le_top⟩ ha,localDensity,quotient,scalarBase,
      map_smul,smul_eq_mul,mul_div_assoc]

theorem mass_exact (u : Sections A ⊤ 1 0) : mass g (anti u) = 0 :=
  stokes_part g .anti (scalarBase u) (fun _ _ _ h => (h trivial).elim) isCompact_univ

variable [SecondCountableTopology X] [ConnectedSpace X]

theorem mass_degree (L : HolBundle.Object A 1) (h : L.data.Metric) :
    mass g (Flatness.curvature h) = (algebraicDegree b (Line.cl L) : ℂ) := by
  have e : scalarBase (Flatness.curvature h) = ChernProduct.curvature h :=
    ChernProduct.forms_ext fun a => Flatness.curvature_coeff h a
  change Hodge.integral g (scalarBase _) = _
  rw [e]
  exact CurveMass.integral_degree g L h

end Curve
end
end KT3.CI.DP
#print axioms KT3.CI.DP.Curve.mass
#print axioms KT3.CI.DP.Curve.mass_exact
#print axioms KT3.CI.DP.Curve.mass_degree
