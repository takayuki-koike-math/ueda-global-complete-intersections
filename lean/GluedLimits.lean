import PanelProduct

/-! # Boundary limits of the selected local pole densities on the whole divisor -/

namespace KT3.Normal.LocalDisk
open MeasureTheory Set Function
noncomputable section
variable {Z E : Type} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {R : ℝ} (D : LocalDisk Z E d R) [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [CompactSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]

theorem center_integrable (hp : 0 < R) : Integrable D.center μ := by
  obtain ⟨B⟩ := D.reading (half_pos hp) (half_lt_self hp)
  rw [← B.center_eq]
  have h : Continuous B.F.patch.theta :=
    (B.F.cu.eval B.F.ch).comp (continuous_id.prodMk continuous_const)
  rw [← integrableOn_univ]
  exact h.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ

end
end KT3.Normal.LocalDisk

namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy) [MeasurableSpace Y] (μ : Measure Y)




open Function

variable [SecondCountableTopology X] [T2Space Y] [OpensMeasurableSpace Y] [IsFiniteMeasure μ]
    (a : PoleForm hi bx by') (u : HolOne bx)

def outerDensity (s : ℝ) := P.joint fun l => uncurry ((P.panel l).D.outside hi a u s)

def outerResidue := P.select fun l => ((P.panel l).D.exterior hi a u (P.panel l).pos).center

theorem outer_integral {s : ℝ} (hs : 0 < s) (hr : s < P.radius) :
    Integrable (P.outerDensity a u s) (LocalDisk.periodMeasure μ) ∧
    ∫ p, P.outerDensity a u s p ∂LocalDisk.periodMeasure μ = P.outer μ a u s := by
  have he : Topology.IsEmbedding (fun z : Y => (show X from i.val.base z)) := hi.closed.toIsEmbedding
  let : SecondCountableTopology Y := he.secondCountableTopology
  apply P.integrate_joint μ (volume.restrict (Ico (0:ℝ) (2*Real.pi)))
    (fun l => uncurry ((P.panel l).D.outside hi a u s))
  intro l
  let B := P.panel l
  let : CompactSpace B.K := isCompact_iff_compactSpace.mp B.compact
  have hl : s < B.r := hr.trans_le (P.le l)
  obtain ⟨A⟩ := (B.D.exterior hi a u B.pos).reading hs hl
  have eq : B.D.outside hi a u s = (B.D.exterior hi a u B.pos).exterior s :=
    funext fun x => funext (B.D.outside_eq hi a u B.pos hs.le hl x)
  change Integrable (uncurry (B.D.outside hi a u s)) _
  rw [eq]
  exact (A.integrable (P.part μ l) hs le_rfl).2.1

theorem outer_glued :
    Tendsto (fun s => ∫ p, P.outerDensity a u s p ∂LocalDisk.periodMeasure μ) (𝓝[>] (0:ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ y, P.outerResidue a u y ∂μ)) := by
  have eq : ∫ y, P.outerResidue a u y ∂μ = P.outerCenter μ a u := by
    apply (P.integrate_select μ
      (fun l => ((P.panel l).D.exterior hi a u (P.panel l).pos).center) ?_).2
    intro l
    let : CompactSpace (P.panel l).K := isCompact_iff_compactSpace.mp (P.panel l).compact
    exact LocalDisk.center_integrable _ _ (P.panel l).pos
  rw [eq]
  apply (P.outer_limit μ a u).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds P.pos)] with s hs hr
  exact (P.outer_integral μ a u (show 0 < s from hs) hr).2.symm

variable (β : ∀ l : Fin P.C.count, (P.panel l).K × ℂ → Form (H (q+1+1)) 1)
    (hb : ∀ l, ContinuousOn (β l) (cylinder (P.panel l).K (P.panel l).r))

def innerDensity (s : ℝ) := P.joint fun l => uncurry ((P.panel l).D.inside hi a (β l) s)

def innerResidue := P.select fun l => ((P.panel l).D.interior hi a (P.panel l).pos (β l) (hb l)).center

include hb in
theorem inner_integral {s : ℝ} (hs : 0 < s) (hr : s < P.radius) :
    Integrable (P.innerDensity a β s) (LocalDisk.periodMeasure μ) ∧
    ∫ p, P.innerDensity a β s p ∂LocalDisk.periodMeasure μ = P.inner μ a β s := by
  have he : Topology.IsEmbedding (fun z : Y => (show X from i.val.base z)) := hi.closed.toIsEmbedding
  let : SecondCountableTopology Y := he.secondCountableTopology
  apply P.integrate_joint μ (volume.restrict (Ico (0:ℝ) (2*Real.pi)))
    (fun l => uncurry ((P.panel l).D.inside hi a (β l) s))
  intro l
  let B := P.panel l
  let : CompactSpace B.K := isCompact_iff_compactSpace.mp B.compact
  have hl : s < B.r := hr.trans_le (P.le l)
  obtain ⟨A⟩ := (B.D.interior hi a B.pos (β l) (hb l)).reading hs hl
  have eq : B.D.inside hi a (β l) s = (B.D.interior hi a B.pos (β l) (hb l)).positive s :=
    funext fun x => funext (B.D.inside_eq hi a B.pos (β l) (hb l) hs.le hl x)
  change Integrable (uncurry (B.D.inside hi a (β l) s)) _
  rw [eq]
  exact (A.integrable (P.part μ l) hs le_rfl).1

theorem inner_glued :
    Tendsto (fun s => ∫ p, P.innerDensity a β s p ∂LocalDisk.periodMeasure μ) (𝓝[>] (0:ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ y, P.innerResidue a β hb y ∂μ)) := by
  have eq : ∫ y, P.innerResidue a β hb y ∂μ = P.innerCenter μ a β hb := by
    apply (P.integrate_select μ
      (fun l => ((P.panel l).D.interior hi a (P.panel l).pos (β l) (hb l)).center) ?_).2
    intro l
    let : CompactSpace (P.panel l).K := isCompact_iff_compactSpace.mp (P.panel l).compact
    exact LocalDisk.center_integrable _ _ (P.panel l).pos
  rw [eq]
  apply (P.inner_limit μ a β hb).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds P.pos)] with s hs hr
  exact (P.inner_integral μ a β hb (show 0 < s from hs) hr).2.symm

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.Normal.LocalDisk.center_integrable
#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_integral
#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_glued
#print axioms KT3.SerreRestriction.NormalCover.Panels.inner_integral
#print axioms KT3.SerreRestriction.NormalCover.Panels.inner_glued
