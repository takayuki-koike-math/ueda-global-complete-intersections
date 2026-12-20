import BulkAtlas
import PolarCenter
import ExteriorNormalizedCharts

/-! # A criterion for the integral comparison in terms of the two atlas measures -/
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

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {ι : canonical bx ⟶ pole i bx} {p : pole i bx ⟶ ResidueStalks.image i by'}
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (S : ResidueForms hi ι p) (u : HolOne bx) (v : Anti A)
    (a : PoleForm hi bx by') (θ : dualCycle by')
    {Ω : Set X} {P : Normal.Patch Y (q+1)} {t : ℝ}


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

/-- Pointwise readings together with Euclidean transport and restriction
of the polar numerator in the central fiber. -/
def MeasuredCharts : Prop :=
  ∃ (ρ : X → ℝ) (P : Normal.Patch Y (q+1)), Continuous ρ ∧
    (∀ x, x ∉ Set.range i.val.base → 0 < ρ x) ∧ (∀ y, ρ (i.val.base y) = 0) ∧
    (∀ x, Nonempty (Center (V := line A) v.val θ.val gy P x
      (ANNS.ChapterIII.ComplexTangent.H (q+1))
      (ANNS.ChapterIII.ComplexTangent.H (q+1+1)))) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ M : Measured gx gy (outside ρ t) P t,
      (∀ x ∈ outside ρ t, ∃ K : PolarRead hi gx gy S M.charts (M.a x) (M.z x),
        K.Normalized ∧ (M.F.C.chart (M.a x)).symm (M.z x) = x ∧
          M.v x = K.D.normalized gx) ∧
      ReadsFaces hi gx gy S u a M.charts

variable {hi gx gy S u v a θ}

omit [T2Space Y] in
theorem MeasuredCharts.toNormalizedCharts (H : MeasuredCharts hi gx gy S u v a θ) :
    NormalizedCharts hi gx gy S u v a θ := by
  obtain ⟨ρ,P,hc,hp,hz,hr,he⟩ := H
  refine ⟨ρ,P,hc,hp,hz,center_density (V := line A) gy v.val θ.val
    (fun x => Classical.choice (hr x)),?_⟩
  filter_upwards [he] with t ht
  obtain ⟨M,h,hf⟩ := ht
  refine ⟨M.charts,?_,hf⟩
  intro x hx
  obtain ⟨K,hK,hx',hv⟩ := h x hx
  refine ⟨K,hK,hx',?_⟩
  funext α
  exact (congrArg α hv).trans (K.D.normalized_apply gx α)

end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.MeasuredCharts.toNormalizedCharts
