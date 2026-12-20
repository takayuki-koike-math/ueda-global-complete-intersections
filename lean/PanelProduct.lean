import PanelPartition

/-! # Integrating the selected angular densities against a single product measure -/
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



def joint (f : ∀ l : Fin P.C.count, (P.panel l).K × ℝ → ℂ) (p : Y × ℝ) : ℂ :=
  P.select (fun l x => f l (x,p.2)) p.1

variable [T2Space Y] [OpensMeasurableSpace Y] [IsFiniteMeasure μ]
  (ν : Measure ℝ) [SFinite ν]

theorem integrate_joint (f : ∀ l : Fin P.C.count, (P.panel l).K × ℝ → ℂ)
    (hf : ∀ l, Integrable (f l) ((P.part μ l).prod ν)) :
    Integrable (P.joint f) (μ.prod ν) ∧
      ∫ p, P.joint f p ∂μ.prod ν = ∑ l, ∫ x, f l x ∂(P.part μ l).prod ν := by
  let U (l : Fin P.C.count) := P.C.piece l ×ˢ (univ : Set ℝ)
  have hU (l) : MeasurableSet (U l) := (P.C.measurable_piece l).prod MeasurableSet.univ
  have hd : Pairwise (fun a b => Disjoint (U a) (U b)) := by
    intro a b hab
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp (P.C.disjoint hab) ha.1 hb.1
  have he : (⋃ l, U l) = univ := eq_univ_of_forall fun p =>
    mem_iUnion.mpr ⟨P.C.first p.1,rfl,trivial⟩
  have aux (l : Fin P.C.count) :
      IntegrableOn (P.joint f) (U l) (μ.prod ν) ∧
      ∫ p in U l, P.joint f p ∂μ.prod ν = ∫ x, f l x ∂(P.part μ l).prod ν := by
    let r := Prod.map (Subtype.val : (P.panel l).K → Y) (id : ℝ → ℝ)
    have hr : MeasurableEmbedding r :=
      (MeasurableEmbedding.subtypeVal (P.panel l).compact.measurableSet).prodMap
        MeasurableEmbedding.id
    have hm : Measure.map r ((P.part μ l).prod ν) = (μ.prod ν).restrict (U l) := by
      unfold r
      rw [← Measure.map_prod_map _ _ measurable_subtypeVal measurable_id,
        Measure.map_id,P.map_part,Measure.restrict_prod_eq_prod_univ]
    have ha : (P.joint f ∘ r) =ᵐ[(P.part μ l).prod ν] f l := by
      have h : ∀ᵐ p ∂Measure.map r ((P.part μ l).prod ν), p ∈ U l := by
        rw [hm]
        exact ae_restrict_mem (hU l)
      exact (ae_of_ae_map hr.measurable.aemeasurable h).mono fun x hx =>
        P.select_eq (fun a y => f a (y,x.2)) l x.1 hx.1
    rw [IntegrableOn,← hm,hr.integrable_map_iff,hr.integral_map]
    exact ⟨(hf l).congr ha.symm,integral_congr_ae ha⟩
  constructor
  · rw [← integrableOn_univ,← he,integrableOn_finite_iUnion]
    exact fun l => (aux l).1
  · have h := integral_iUnion_fintype hU hd (fun l => (aux l).1)
    rw [he,setIntegral_univ] at h
    exact h.trans (Finset.sum_congr rfl fun l _ => (aux l).2)

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.integrate_joint
