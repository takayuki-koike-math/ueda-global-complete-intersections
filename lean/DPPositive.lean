import SemiTensor
import ANNS.ChapterIII.KodairaRoot
import ANNS.ChapterIII.KodairaPullMetric
import ANNS.ChapterIII.CurvatureKahlerMetric

/-! # §5. Positive powers of the polarization on the unblown flag -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open Filter HolBundle.Presentation HolBundle.Presentation.Hodge
open Atlas KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
open scoped Topology

variable {X : TopCat.{0}} {A : Atlas X} {n k : ℕ}

theorem kahler_of_positive (b : A.Pure n) (F : HolBundle.Object A 1)
    (h : F.data.Metric) (hp : h.IsPositive) :
    ∃ g : Fundamental.Metric b, g.Kahler :=
  ⟨curvatureMetric h hp b,curvatureMetric_kahler h hp b⟩

/-- The metric transported through an isomorphism retains strict
    positivity, since its weights in the transported frames agree. -/
theorem transfer_positive {F L : HolBundle.Object A 1} (u : F.data.Iso L.data)
    (h : F.data.Metric) (hp : h.IsPositive) :
    (Semi.transferData u h).metric.IsPositive := by
  apply (positive_iff_displays _).mpr
  apply (Presentation.Metric.positive_iff_cover _).mpr
  intro x
  obtain ⟨a,ha⟩ := F.data.displays_cover x
  let d := MetricTransfer.send u a
  refine ⟨d,ha,?_⟩
  have hh := (h.strict_iff_curvature a).mpr ((positive_iff_displays h).mp hp a) x ha
  unfold StrictPshAt StrictIn at *
  apply hh.congr
  filter_upwards [((A.chart x).e.tendsto_symm (A.mem x)).eventually
    (a.base.isOpen.eventually_mem ha)] with w hw
  exact congrArg (fun t : ℝ => (↑(-Real.log t) : WithBot ℝ))
    ((Semi.transferData u h).length a hw).symm

variable [T2Space X] [CompactSpace X]

/-- The weights in the power frames are locally multiplied by the
    exponent, preserving strict plurisubharmonicity. -/
theorem power_positive (F : HolBundle.Object A 1)
    (h : F.data.Metric) (hp : h.IsPositive) (k : ℕ) :
    (powerMetric F h (k+1)).IsPositive := by
  apply (positive_iff_displays _).mpr
  apply (Presentation.Metric.positive_iff_cover _).mpr
  intro x
  obtain ⟨a,ha⟩ := F.data.displays_cover x
  obtain ⟨d,hd,he⟩ := powerWeight F h a ha (k+1)
  refine ⟨d,hd,?_⟩
  have hh := (h.strict_iff_curvature a).mpr ((positive_iff_displays h).mp hp a) x ha
  have hs := strict_scale (weight_smooth F a h ha) hh
    (show 0 < ((k+1 : ℕ) : ℝ) by positivity)
  unfold StrictPshAt StrictIn at *
  apply hs.congr
  filter_upwards [((A.chart x).e.tendsto_symm (A.mem x)).eventually he] with w hw
  exact congrArg (fun t : ℝ => (t : WithBot ℝ)) hw.symm

theorem anticanonical_positive (b : A.Pure n) (F : HolBundle.Object A 1)
    (h : F.data.Metric) (hp : h.IsPositive)
    (he : -Line.cl (Tangent.canonical b) = (k+1) • Line.cl F) :
    ∃ m : (Line.dual (Tangent.canonical b)).data.Metric, m.IsPositive := by
  have hi : Isomorphic (Line.power F (k+1)) (Line.dual (Tangent.canonical b)) :=
    (Line.eq_iff _ _).mp (by rw [Line.power_class,Line.dual_class,he])
  obtain ⟨u⟩ := hi
  exact ⟨_,transfer_positive u _ (power_positive F h hp k)⟩

end
end KT3.CI.DP

#print axioms KT3.CI.DP.kahler_of_positive
#print axioms KT3.CI.DP.transfer_positive
#print axioms KT3.CI.DP.power_positive
#print axioms KT3.CI.DP.anticanonical_positive
