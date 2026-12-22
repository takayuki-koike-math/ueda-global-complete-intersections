import CLPTAtlas
import CLPTPhase
import CLPTComparison
import CLPTConclusion

/-! # The non-torsion hypersurface with an extending positive power

This discharges the extension case cited at the beginning of Section 4
in the transverse-section setting used in Proposition 3.1. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO

namespace KT3.CI.CLPT
noncomputable section

open KahlerOne LaurentFamily SerreRestriction SerreRestriction.StepTwo
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    [CompactSpace X]
    {A : Atlas Y} {AX : Atlas X} {i : A.object ⟶ AX.object}
    {q : ℕ} {bx : AX.Pure (q+1+1)}
    (hi : ClosedEmbedding.Presentation i) (by' : A.Pure (q+1))
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)

    [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem phase_transport (a : Space gx) {E : HolBundle.Object AX 1}
    {W : X → Opens X} (cov : iSup W = ⊤)
    (P : Potential W) (hp : Potential.Differential gx a P)
    (D : ∀ j, Duo E (idealLine hi bx by') (W j))
    (h : Compatible D (fun j x => Complex.exp (HodgeGauge.factor * (P.p j x : ℂ)))) :
    Transport E (parameter hi by' gx hx) q ⟨a,Submodule.mem_top⟩ := by
  let g : X → X → ℂ := fun j x => Complex.exp (HodgeGauge.factor * (P.p j x : ℂ))
  have ng : ∀ j x, x ∈ W j → g j x ≠ 0 := fun _ _ _ => Complex.exp_ne_zero _
  have sm : ∀ j, (D j).Smooth (g j) := fun j => phase_smooth gx a P hp j (D j) le_rfl
  have hd : Derivative D g (parameter hi by' gx hx) ⟨a,Submodule.mem_top⟩ sm := by
    intro j
    exact phase_dbar hi by' gx hx a P hp j (D j) le_rfl
  exact transport_of_duo D cov (g := g) h ng sm hd q

theorem gauge_transport (a : Space gx) : GaugeTransport hi by' gx hx a := by
  obtain ⟨W,cov,_,P,hp,D,_,h⟩ := compatible_atlas hi by' gx hx a
  let F := FlatPicard.realize AX (gauge gx hx a)
  exact ⟨BundleLine hi bx by' F,⟨bundleIso hi bx by' F⟩,
    phase_transport hi by' gx hx a cov P hp D h⟩

end
end KT3.CI.CLPT

namespace KT3.CI

theorem non_torsion_extension : NonTorsionExtensionAssertion := by
  intro Z Y _ _ _ _ _ B A a q ha bs by' g hk flat N t hN tr hz hinf nt m hm F hF h
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  exact CLPT.of_gauges ha by' g hk flat hN tr hz hinf nt m hm F hF h
    (CLPT.gauge_transport ha by' g hk)

theorem hypersurface_assertion : HypersurfaceAssertion :=
  hypersurface_of_nontorsion_extension non_torsion_extension

end KT3.CI
#print axioms KT3.CI.CLPT.phase_transport
#print axioms KT3.CI.CLPT.gauge_transport
#print axioms KT3.CI.non_torsion_extension
#print axioms KT3.CI.hypersurface_assertion
