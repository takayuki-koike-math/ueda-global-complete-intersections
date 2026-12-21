import DescentCech
import MixedHolomorphic
import ANNS.ChapterIII.EvaluateDc

/-! # Constructing local scalar sections and testing their antiholomorphic derivative -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Dolbeault
open ANNS.ChapterIII.UedaEstimate.Cech
open LocalDeRham
open scoped ContDiff Classical
open AnalyticGeometry.Picard (reals)
open ANNS.ChapterIII.Kazama.Potentials
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8100
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

namespace KT3.HodgeGauge
open KT3.DolbeaultPull
noncomputable section

variable {Y : TopCat.{0}}
    {A : Atlas Y} {n : ℕ} (b : A.Pure n)
    {J : Type} {O : J → Opens Y}

open KahlerOne Bidegree Bidegree.WithFrame ComplexTangent Filter
open ScalarForms.Smooth (coeff anti coeff_anti)
open scoped Topology

variable {U : Opens Y} {f : Y → ℂ}

theorem smooth_local_scalar
    (h : ∀ y ∈ U, ContDiffAt ℝ ∞ (f ∘ (b.coord y).symm) (b.coord y y)) :
    (line A).SmoothOn U f := by
  intro a z hz
  let x := a.val.e.symm z
  have H := h x (a.property (a.val.from_domain hz))
  have ht : AnalyticAt ℂ (b.coord x ∘ a.val.e.symm) z :=
    a.val.analytic hz (Atlas.good_chart (b.admitted x) (b.mem x))
  have he : (f ∘ a.val.e.symm) =ᶠ[𝓝 z] (f ∘ (b.coord x).symm) ∘ (b.coord x ∘ a.val.e.symm) := by
    filter_upwards [(a.val.e.continuousAt_symm hz.1).eventually
      ((b.coord x).eventually_left_inverse (b.mem x))] with y hy
    exact congrArg f hy.symm
  exact ((H.comp z (ht.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq he).contDiffWithinAt

theorem local_dbar_read {v : (line A).Form U 0 0} (hv : Represents v f)
    (a : (line A).Display) {x : Y} (hx : x ∈ a.base) (hu : x ∈ U) (w : H a.dim) :
    realizeOne w (DolbeaultPull.read ((line A).dbar U 0 0 v) a x) =
      Wirtinger.Db (f ∘ a.e.symm) (a.e x) w := by
  let c := a.cut U
  let g := readZero v c (a.cut_in U)
  have hz : c.e x ∈ c.domain := c.to_domain ⟨hx,hu⟩
  have he : g.val =ᶠ[𝓝 (c.e x)] f ∘ c.e.symm :=
    (c.domain.isOpen.eventually_mem hz).mono fun _ h => hv.read c (a.cut_in U) h
  have hh := (directional_partials g hz w).2
  change realizeOne w (evaluate c.domain (c.e x) (coeff c (a.cut_in U) (anti v))) = _
  rw [coeff_anti,← read_column]
  exact hh.trans (by unfold Wirtinger.Db; rw [he.fderiv_eq]; rfl)

theorem ext_center {p q : ℕ} {v w : (line A).Form U p q}
    (h : ∀ y ∈ U, DolbeaultPull.read v (ScalarSection.display b y).val y =
      DolbeaultPull.read w (ScalarSection.display b y).val y) :
    v = w := by
  apply read_ext
  intro a y ha hy
  let c := (ScalarSection.display b y).val
  have hc : y ∈ c.base := b.mem y
  rw [read_change v a c ha hc hy,read_change w a c ha hc hy,h _ hy]

end
end KT3.HodgeGauge

#print axioms KT3.HodgeGauge.smooth_local_scalar
#print axioms KT3.HodgeGauge.local_dbar_read
#print axioms KT3.HodgeGauge.ext_center
