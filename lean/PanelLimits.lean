import FinitePanels

/-! # Adding local pole integrals over a measurable partition of the divisor -/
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

abbrev part (l : Fin P.C.count) : Measure (P.panel l).K :=
  (μ.restrict (P.C.piece l)).comap (Subtype.val : (P.panel l).K → Y)

variable [T2Space Y] [OpensMeasurableSpace Y]

theorem sum_integral (f : Y → ℂ) (hf : Integrable f μ) :
    ∑ l, (∫ x : (P.panel l).K, f x.val ∂P.part μ l) = ∫ y, f y ∂μ := by
  have H := integral_iUnion_fintype (μ := μ) (f := f)
    P.C.measurable_piece P.C.disjoint (fun _ => hf.integrableOn)
  rw [P.C.union_pieces,setIntegral_univ] at H
  rw [H]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [part,integral_subtype_comap (P.panel l).compact.measurableSet,
    Measure.restrict_restrict (P.panel l).compact.measurableSet,
    Set.inter_eq_self_of_subset_right (P.subset l)]

variable [SecondCountableTopology X] [IsFiniteMeasure μ]
    (a : PoleForm hi bx by') (u : HolOne bx)

def outer (s : ℝ) :=
  ∑ l, LocalDisk.periodIntegral (P.part μ l) ((P.panel l).D.outside hi a u) s

def outerCenter :=
  ∑ l, (∫ x, ((P.panel l).D.exterior hi a u (P.panel l).pos).center x ∂P.part μ l)

theorem outer_limit :
    Tendsto (P.outer μ a u) (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * P.outerCenter μ a u)) := by
  have he : Topology.IsEmbedding (fun z : Y => (show X from i.val.base z)) := hi.closed.toIsEmbedding
  let : SecondCountableTopology Y := he.secondCountableTopology
  unfold outerCenter
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun l _ => ?_
  let : CompactSpace (P.panel l).K := isCompact_iff_compactSpace.mp (P.panel l).compact
  exact (P.panel l).D.outside_limit hi a u (P.panel l).pos (P.part μ l)

variable (β : ∀ l : Fin P.C.count, (P.panel l).K × ℂ → Form (H (q+1+1)) 1)
    (hb : ∀ l, ContinuousOn (β l) (cylinder (P.panel l).K (P.panel l).r))

def inner (s : ℝ) :=
  ∑ l, LocalDisk.periodIntegral (P.part μ l) ((P.panel l).D.inside hi a (β l)) s

def innerCenter :=
  ∑ l, (∫ x, ((P.panel l).D.interior hi a (P.panel l).pos (β l) (hb l)).center x ∂P.part μ l)

theorem inner_limit :
    Tendsto (P.inner μ a β) (𝓝[>] (0 : ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * P.innerCenter μ a β hb)) := by
  have he : Topology.IsEmbedding (fun z : Y => (show X from i.val.base z)) := hi.closed.toIsEmbedding
  let : SecondCountableTopology Y := he.secondCountableTopology
  unfold innerCenter
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun l _ => ?_
  let : CompactSpace (P.panel l).K := isCompact_iff_compactSpace.mp (P.panel l).compact
  exact (P.panel l).D.inside_limit hi a (P.panel l).pos (β l) (hb l) (P.part μ l)

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.sum_integral
#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_limit
#print axioms KT3.SerreRestriction.NormalCover.Panels.inner_limit
