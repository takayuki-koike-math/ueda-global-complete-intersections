import PoleScalarReading
import FrechetPointForms
import ANNS.ChapterIII.DolbeaultChangeCover
import AnnsDolbeaultExact

/-! # Uniform convergence of the numerator from scalar point evaluation -/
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
    [CompactSpace X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover ANNS.ChartTangentMaps
variable (Q R : ResidueStalks.Patch i bx by') (j k : chartIndex bx)
  {x : X} {z : H (q+1+1)}


open ANNS.ChapterIII.Bidegree
variable [T2Space X] [SecondCountableTopology X]
    {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [CompleteSpace E] [FirstCountableTopology E]
    (read : E ≃ₗ[ℂ] PoleForm hi bx by')

def PointRead : Prop := ∀ x ∈ Q.U, ∀ d : Alg (q+1+1) →ₗ[ℂ] ℂ,
    Continuous (fun u => d (Presentation.Form.point (read u) (Q.poleDisplay hi) x 0))

theorem numerator_eval (a : PoleForm hi bx by') (hz : z ∈ T Q j)
    (v : Fin (2*(q+1)) → H (q+1+1)) :
    numerator hi Q j a z v = Frame.evaluate (linear Q j ((chosen bx j).symm z) ∘ v)
      (Presentation.Form.point a (Q.poleDisplay hi) ((chosen bx j).symm z) 0) := by
  have h := numerator_at hi Q j a (x := (chosen bx j).symm z)
    ⟨(chosen bx j).map_target hz.1,hz.2⟩
  rw [(chosen bx j).right_inv hz.1] at h
  rw [h,readAlt_apply]

theorem numerator_limit [T2Space E] (hr : PointRead hi Q read)
    {K : Set (H (q+1+1))} (hK : IsCompact K) (hs : K ⊆ T Q j)
    {u : ℕ → E} {σ : E} (hu : Tendsto u atTop (𝓝 σ)) :
    TendstoUniformlyOn (fun n => numerator hi Q j (read (u n)))
      (numerator hi Q j (read σ)) atTop K := by
  refine ANNS.FrechetClosedGraph.uniform_forms (fun u => numerator hi Q j (read u))
    hK ?_ ?_ ?_ ?_ hu
  · intro r
    have hn : ContDiffOn ℝ ∞ (numerator hi Q j (read r)) (T Q j) :=
      pullLocal_smooth _ _ (openT Q j) (smooth Q j)
        (fun _ h => (Q.poleDisplay hi).to_domain h.2)
    exact hn.continuousOn.mono hs
  · intro r t y hy
    apply ContinuousAlternatingMap.ext
    intro v
    rw [map_add,ContinuousAlternatingMap.add_apply,numerator_eval hi Q j _ (hs hy),
      numerator_eval hi Q j _ (hs hy),numerator_eval hi Q j _ (hs hy),
      Presentation.Form.point_add,map_add]
  · intro c r y hy
    apply ContinuousAlternatingMap.ext
    intro v
    have hc : c • r = (c : ℂ) • r := by
      rw [show (c : ℂ) = c • (1 : ℂ) by rw [Complex.real_smul,mul_one],smul_assoc,one_smul]
    rw [hc,map_smul,ContinuousAlternatingMap.smul_apply,
      numerator_eval hi Q j _ (hs hy),numerator_eval hi Q j _ (hs hy),
      Presentation.Form.point_smul,map_smul,Complex.real_smul,smul_eq_mul]
  · intro y hy v
    exact (hr _ (hs hy).2 (Frame.evaluate (linear Q j ((chosen bx j).symm y) ∘ v))).congr
      (fun _ => (numerator_eval hi Q j _ (hs hy) v).symm)

omit [CompactSpace X] in
theorem pointRead_cover
    (C : Presentation.FormTopology.Cover (dualPresentation (idealBundle hi bx by'))) :
    PointRead hi Q (C.readForm (q+1+1) q) := by
  intro x hx d
  exact C.point_continuous (q+1+1) q (Q.poleDisplay hi) hx 0 d

end PoleChart
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PoleChart.numerator_eval
#print axioms KT3.SerreRestriction.PoleChart.numerator_limit
#print axioms KT3.SerreRestriction.PoleChart.pointRead_cover
namespace KT3

open Set
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]

theorem L2Pairing.t2Space (L : L2Pairing E) (h : ∀ u, Continuous (L.pair u)) :
    T2Space E := by
  apply IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr
  have he : ({0} : Set E) = ⋂ u, {v | L.pair u v = 0} := by
    ext v
    rw [mem_singleton_iff,mem_iInter]
    exact ⟨fun hv u => by rw [hv]; exact map_zero _,
      fun hv => L.definite v (congrArg Complex.re (show L.pair v v = 0 from hv v))⟩
  rw [he]
  exact isClosed_iInter fun u => isClosed_eq (h u) continuous_const

end KT3
#print axioms KT3.L2Pairing.t2Space
