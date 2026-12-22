import DPEllipticIntegral
import ANNS.ChapterIII.ExcessDolbeault
import ANNS.ChapterIII.HodgeDiamondBoundary
import ANNS.ChapterIII.KahlerCurve
import ANNS.ChapterIII.AtlasContractible

/-! # The top Dolbeault class is detected by integration on a compact curve -/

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

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev topClass (b : A.Pure 1) (w : Sections A ⊤ 1 1) : Dol (line A) 1 1 :=
  classOf ((line A).dbar ⊤ 1) (fun _ z => (line A).dbar_square z) 1
    ⟨w,LinearMap.mem_ker.mpr (form_excess b (Or.inr (by decide)) _)⟩

def integralTrace : Dol (line A) 1 1 →ₗ[ℂ] ℂ := by
  let δ := (line A).dbar ⊤ 1
  have sq : ∀ n y, δ (n+1) (δ n y) = 0 := fun _ y => (line A).dbar_square y
  refine (boundaries δ sq 1).liftQ ((mass g).comp (cycles δ 1).subtype) ?_
  rintro _ ⟨v,rfl⟩
  exact mass_exact g v

theorem integralTrace_top (w : Sections A ⊤ 1 1) :
    integralTrace g (topClass b w) = mass g w := rfl

variable [SecondCountableTopology X] [ConnectedSpace X]

theorem trace_nonzero : ∃ z, integralTrace g z ≠ 0 := by
  obtain ⟨u,hu⟩ := CurveIndex.surjective b 1
  obtain ⟨D,rfl⟩ := onto_divisors b u
  let L := DivisorMetric.divisorBundle D
  let h := L.data.metric_exists.some
  have hl : algebraicDegree b (Line.cl L) = 1 :=
    (congrArg (algebraicDegree b) (lineOf_bundle A D).symm).trans hu
  refine ⟨topClass b (Flatness.curvature h),?_⟩
  rw [integralTrace_top,mass_degree g L h,hl,Int.cast_one]
  exact one_ne_zero

theorem primitive_of_mass {w : Sections A ⊤ 1 1} (h : mass g w = 0) :
    ∃ v : Sections A ⊤ 1 0, anti v = w := by
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have d : Module.finrank ℂ (Dol (line A) 1 1) = 1 := DeRham.number_top g g.kahler_curve
  obtain ⟨z,hz⟩ := trace_nonzero g
  have hw : topClass b w = 0 := by
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one d
      (show z ≠ 0 from fun he => hz (he ▸ map_zero _)) (topClass b w)
    have ht : integralTrace g (topClass b w) = 0 := h
    rw [← hc,map_smul,smul_eq_zero] at ht
    rw [← hc,ht.resolve_right hz,zero_smul]
  let δ := (line A).dbar ⊤ 1
  have sq : ∀ n y, δ (n+1) (δ n y) = 0 := fun _ y => (line A).dbar_square y
  let z' : cycles δ 1 := ⟨w,LinearMap.mem_ker.mpr (form_excess b (Or.inr (by decide)) _)⟩
  change (boundaries δ sq 1).mkQ z' = 0 at hw
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hw
  obtain ⟨v,hv⟩ := hw
  exact ⟨v,congrArg Subtype.val hv⟩

end Curve
end
end KT3.CI.DP
#print axioms KT3.CI.DP.Curve.integralTrace
#print axioms KT3.CI.DP.Curve.integralTrace_top
#print axioms KT3.CI.DP.Curve.trace_nonzero
#print axioms KT3.CI.DP.Curve.primitive_of_mass
