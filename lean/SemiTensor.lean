import MainSemipositive
import ANNS.ChapterIII.KodairaMetricTransfer

/-! # Transport of the Chern matrix and the tensor power in the last line of Section 5 -/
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

namespace KT3.CI.Semi
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace} {r n : ℕ}
    {U V : Opens X} {x : X}

open KodairaEmbedding
variable {L N : HolBundle.Object AX 1} (u : L.data.Iso N.data) (h : L.data.Metric)

def transferData : HolBundle.Presentation.Metric.NormData N.data L.data.Display where
  chart := MetricTransfer.send u
  value := h.lengthSq
  cover := L.data.displays_cover
  pos d _ hx := h.lengthSq_pos d hx
  smooth := h.smooth_lengthSq
  change a b _ ha hb := by
    rw [MetricTransfer.send_change u _ _ ha hb]
    exact h.lengthSq_change a b ha

theorem transfer_curvature (b : AX.Pure n) (z : X) :
    centralCurvature (transferData u h).metric b z = centralCurvature h b z := by
  obtain ⟨a,ha⟩ := L.data.displays_cover z
  let d := MetricTransfer.send u a
  rw [curvature_in_frame N _ d.frame b (d.valid ha),curvature_in_frame L h a.frame b (a.valid ha)]
  apply levi_near
  filter_upwards [a.base.isOpen.eventually_mem ha] with y hy
  exact congrArg (fun t => -Real.log t) ((transferData u h).length a hy)

variable [T2Space X] [CompactSpace X]

/-- Transfer the tensor-power metric to the specified target line. -/
theorem power_to (b : AX.Pure n) (m : ℕ) (iso : Isomorphic (Line.power L m) N)
    (hn : Nonnegative b L h) (hf : FlatBy b i L h) :
    ∃ g : N.data.Metric, Nonnegative b N g ∧ FlatBy b i N g ∧
      ∀ z, centralCurvature g b z = m • centralCurvature h b z := by
  obtain ⟨v⟩ := iso
  let g := (transferData v (powerMetric L h m)).metric
  have e (z : X) : centralCurvature g b z = m • centralCurvature h b z :=
    (transfer_curvature v _ b z).trans (power_curvature L h b m z)
  refine ⟨g,?_,?_,e⟩
  · intro z
    rw [e]
    simpa only [Nat.cast_smul_eq_nsmul] using
      (hn z).smul (show (0 : ℂ) ≤ (m : ℂ) from Nat.cast_nonneg m)
  obtain ⟨V,hV,hz⟩ := hf
  refine ⟨V,hV,fun z h' => ?_⟩
  rw [e,hz z h',smul_zero]

end
end KT3.CI.Semi
#print axioms KT3.CI.Semi.transfer_curvature
#print axioms KT3.CI.Semi.power_to
