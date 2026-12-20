import PanelLimits

/-! # Gluing scalar integrals without double-counting overlaps -/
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


def select (f : ∀ l : Fin P.C.count, (P.panel l).K → ℂ) (y : Y) : ℂ :=
  f (P.C.first y) ⟨y,P.subset (P.C.first y) rfl⟩

omit [MeasurableSpace Y] in
theorem select_eq (f : ∀ l : Fin P.C.count, (P.panel l).K → ℂ)
    (l : Fin P.C.count) (x : (P.panel l).K) (hx : x.val ∈ P.C.piece l) :
    P.select f x.val = f l x := by
  obtain ⟨y,hy⟩ := x
  change P.C.first y = l at hx
  subst l
  rfl

variable [T2Space Y] [OpensMeasurableSpace Y]

theorem map_part (l : Fin P.C.count) :
    Measure.map Subtype.val (P.part μ l) = μ.restrict (P.C.piece l) := by
  rw [part,map_comap_subtypeVal (P.panel l).compact.measurableSet,
    Measure.restrict_restrict (P.panel l).compact.measurableSet,
    Set.inter_eq_self_of_subset_right (P.subset l)]

theorem select_ae (f : ∀ l : Fin P.C.count, (P.panel l).K → ℂ) (l : Fin P.C.count) :
    (P.select f ∘ Subtype.val) =ᵐ[P.part μ l] f l := by
  have h : ∀ᵐ y ∂Measure.map Subtype.val (P.part μ l), y ∈ P.C.piece l := by
    rw [P.map_part]
    exact ae_restrict_mem (P.C.measurable_piece l)
  exact (ae_of_ae_map measurable_subtypeVal.aemeasurable h).mono fun x hx => P.select_eq f l x hx

theorem integrate_select (f : ∀ l : Fin P.C.count, (P.panel l).K → ℂ)
    (hf : ∀ l, Integrable (f l) (P.part μ l)) :
    Integrable (P.select f) μ ∧
      ∫ y, P.select f y ∂μ = ∑ l, ∫ x, f l x ∂P.part μ l := by
  have hI : Integrable (P.select f) μ := by
    rw [← integrableOn_univ,← P.C.union_pieces,integrableOn_finite_iUnion]
    intro l
    rw [IntegrableOn,← P.map_part μ l,
      (MeasurableEmbedding.subtypeVal (P.panel l).compact.measurableSet).integrable_map_iff]
    exact (hf l).congr (P.select_ae μ f l).symm
  refine ⟨hI,?_⟩
  rw [← P.sum_integral μ _ hI]
  exact Finset.sum_congr rfl fun l _ => integral_congr_ae (P.select_ae μ f l)

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.map_part
#print axioms KT3.SerreRestriction.NormalCover.Panels.select_ae
#print axioms KT3.SerreRestriction.NormalCover.Panels.integrate_select
