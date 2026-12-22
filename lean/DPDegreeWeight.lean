import DPDegreeCurrent

/-! # §5. Chart measures in the atlas of the original source

The integration source uses the atlas reconstructed from the locally ringed
space. Its paired real charts are admitted in the original atlas. Compute
their weighted integrals using the original Hermitian volume. -/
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

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    [T2Space X] [SecondCountableTopology X] {p k : ℕ}
    {b : A.Pure p} (G : Fundamental.Metric b) (v : (line A).RealForms ⊤ k)

theorem weight (y : X) (w : X → ℝ) (hw : Continuous w)
    (hs : tsupport w ⊆ (coord (chartDim b) y).source)
    (ρ : Model p → ℂ) (hρ : ∀ z ∈ (coord (chartDim b) y).target,ρ z =
      2^p * Bidegree.density p (coeff (baseChart_admitted b y) v (Atlas.Paired.join p z))) :
    chartIntegral (coord (chartDim b) y) MeasureTheory.volume ρ w =
    ∫ x,w x • Hodge.value G ((line A).asBase v) x ∂dV G := by
  let f := Hodge.value G ((line A).asBase v)
  let c := (chartDim b).coord y
  have hf : Continuous (fun x => w x • f x) := hw.smul (Hodge.value_continuous G _)
  rw [Atlas.Paired.source] at hs
  have hz (x : X) (hx : x ∉ c.source) : w x • f x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),zero_smul]
  have he : MeasurableEmbedding (Atlas.Paired.join p) :=
    (Atlas.Paired.join p).toHomeomorph.measurableEmbedding
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_source G (baseChart_admitted b y) hf.stronglyMeasurable,
    ← (paired_lebesgue p).setIntegral_preimage_emb he,chartIntegral,Atlas.Paired.target]
  apply setIntegral_congr_fun (c.open_target.measurableSet.preimage he.measurable)
  intro z h
  have ht : z ∈ (coord (chartDim b) y).target := by rwa [Atlas.Paired.target]
  have h' : Atlas.Paired.join p z ∈ (full (baseChart_admitted b y)).domain :=
    ⟨h,c.map_target h⟩
  dsimp only
  rw [hρ _ ht,mul_smul_comm]
  have eq := Hodge.cancel_volume G ((line A).asBase v) ⟨full (baseChart_admitted b y),le_top⟩ h'
  exact congrArg (w ((coord (chartDim b) y).symm z) • ·) eq.symm

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.weight
