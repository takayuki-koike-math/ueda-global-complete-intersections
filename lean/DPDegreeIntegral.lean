import DPDegreeDensity

/-! # §5. The divisor integral is the integral of the restricted Chern product -/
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

variable [CompactSpace S.X] [MeasurableSpace S.X] [BorelSpace S.X]
    (G : Fundamental.Metric C.small)

theorem source_integral (v : (line T.A).RealForms ⊤ (n*2)) :
    (source C).value T.A.manifold (chartDim C.large) (chartDim C.small) (windows C)
      (ambientForm C.large (windows C) v) ⟨univ,isCompact_univ (X := S.X)⟩ =
      Hodge.integral G ((line S.A).asBase (pull C v)) := by
  let s := source C
  let b : s.smooth.chart.atlas.Pure n := chartDim C.small
  let _ := s.smooth.hausdorff
  let _ := charted b
  let L : Compacts s.domain.space := ⟨univ,isCompact_univ (X := S.X)⟩
  obtain ⟨w,_⟩ := s.positive_weights b L
  let α := (line S.A).asBase (pull C v)
  have h (i : w.Index) : Integrable (fun x : S.X => w.weight i x • Hodge.value G α x) (dV G) :=
    ((show Continuous (fun x : S.X => w.weight i x) from
      (w.weight i).property.continuous).smul (Hodge.value_continuous G α)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_univ (X := S.X)) (fun _ h => (h trivial).elim))
  rw [s.value_sum T.A.manifold (chartDim C.large) b (windows C)
    (ambientForm C.large (windows C) v) L w (fun _ _ _ h => (h trivial).elim)]
  trans ∑ i : w.Index,∫ x : S.X,w.weight i x • Hodge.value G α x ∂dV G
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact weight G (pull C v) (w.chart i) (w.weight i)
      (w.weight i).property.continuous (w.subordinate i) _
      (fun _ hz => density C v _ hz)
  rw [← integral_finsetSum _ (fun i _ => h i)]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  change ∑ i : w.Index,w.weight i x • Hodge.value G α x = Hodge.value G α x
  rw [← Finset.sum_smul,w.sum_eq_one x (show x ∈ L from trivial),one_smul]

variable [ConnectedSpace S.X] [CompactSpace T.X] [MeasurableSpace T.X] [BorelSpace T.X]

theorem cut_integral (H : Fundamental.Metric C.large) (g : T.L.data.Metric) :
    topNumber H (fun _ => ⟨T.L,g⟩) =
      Hodge.integral G ((line S.A).asBase (pull C
        (productCycle (List.ofFn (fun _ : Fin n => (⟨T.L,g⟩ : Factor T.A))) List.length_ofFn).val)) :=
  (top_divisor C H g).trans ((on_source C _).trans (source_integral C G _))

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.source_integral
#print axioms KT3.CI.DP.Degree.cut_integral
