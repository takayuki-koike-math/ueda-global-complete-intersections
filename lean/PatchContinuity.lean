import PatchFaceValue

/-! # Continuity of contraction and of the moving pole coefficient -/

open CategoryTheory TopologicalSpace Opposite Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000


namespace KT3.ResidueStalks
open KT3.SerreTube KT3.DolbeaultExt KT3.SerreRestriction KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (P : Patch i bx by') {y : Y} (hy : i.val.base y ∈ P.U)
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : E ≃L[ℝ] H (q+1+1)) (M : B ≃L[ℝ] H (q+1))


open KT3.LaurentFamily.Transverse
open AnalyticGeometry.Adjunction ANNS.ScalarExteriorProduct
namespace Patch


open KT3.KahlerOne KT3.Step2Flat


open scoped ContDiff
variable {Z : Type} [TopologicalSpace Z] {s : Set Z} {k n : ℕ}
    {f : Z → X} {ℓ : Z → E ≃L[ℝ] H (q+1+1)}

omit [T2Space X] [SecondCountableTopology X] in
theorem read_continuousOn {W : X → Type} [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace (H 1) W)]
    {V : HolBundle.Presentation AX W 1}
    (a : V.Form ⊤ n k) (d : V.Display) (p : ℕ) {L : Z → E ≃L[ℝ] H d.dim}
    (hf : ContinuousOn f s) (hm : Set.MapsTo f s d.base)
    (hl : ContinuousOn (fun z => (L z).toContinuousLinearMap) s) :
    ContinuousOn (fun z => readAlt (L z) p (Presentation.Form.point a d (f z) 0)) s := by
  let b : V.Inside ⊤ := ⟨d,le_top⟩
  have hc : ContDiffOn ℝ ∞
      (fun z => Bidegree.Frame.realize p (evaluate d.domain z (a.val b 0))) d.domain :=
    Bidegree.Frame.chart_smooth (a.val b 0)
  have he : ContinuousOn (fun z => d.e (f z)) s :=
    d.e.continuousOn.comp hf (fun _ h => d.source (hm h))
  have hr := hc.continuousOn.comp he (fun _ h => d.to_domain (hm h))
  refine (((ANNS.FormPullback.compContinuousLinearMap_smooth
    (E := H d.dim) (E' := E) (F := ℂ) (p := p)).continuous.comp_continuousOn hl).clm_apply
      hr).congr ?_
  intro z hz
  exact congrArg (readAlt (L z) p) (Presentation.Form.point_eq a d b.property (hm hz) 0)

omit [T2Space X] [SecondCountableTopology X] in
theorem gradient_continuousOn : ContinuousOn P.gradient P.U := by
  intro x hx
  exact (grad_good bx (Atlas.extend_good (eqn P.a) hx)
    (show x ∈ (bx.coord P.q).source from P.sourceX hx)).continuousAt.continuousWithinAt

omit [T2Space X] [SecondCountableTopology X] in
theorem differential_continuousOn (hf : ContinuousOn f s) (hm : Set.MapsTo f s P.U)
    (hl : ContinuousOn (fun z => (ℓ z).toContinuousLinearMap) s) :
    ContinuousOn (fun z => P.differential (f z) (ℓ z)) s := by
  have hg := (ContinuousLinearMap.restrictScalarsL ℂ (H (q+1+1)) ℂ ℝ ℝ).continuous.comp_continuousOn
    (P.gradient_continuousOn.comp hf hm)
  let J := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
  refine (J.continuous.comp_continuousOn (hg.clm_comp hl)).congr ?_
  intro z _
  apply J.symm.injective
  rw [Function.comp_apply,J.symm_apply_apply]
  ext v
  exact P.differential_apply (ℓ z) v

theorem coefficient_continuousOn (a : PoleForm hi bx by') (hf : ContinuousOn f s)
    (hm : Set.MapsTo f s P.U)
    (hl : ContinuousOn (fun z => (ℓ z).toContinuousLinearMap) s) :
    ContinuousOn (fun z => P.coefficient hi (f z) (ℓ z) a) s :=
  read_continuousOn a (P.poleDisplay hi) _ (L := ℓ) hf hm hl

omit [T2Space X] [SecondCountableTopology X] in
theorem test_continuousOn (u : HolOne bx) (hf : ContinuousOn f s)
    (hm : Set.MapsTo f s P.U)
    (hl : ContinuousOn (fun z => (ℓ z).toContinuousLinearMap) s) :
    ContinuousOn (fun z => P.ambientAnti (f z) (ℓ z) u) s :=
  read_continuousOn (antiForm bx u) P.ambientScalar _ (L := ℓ) hf hm hl

end Patch
end
end KT3.ResidueStalks

#print axioms KT3.ResidueStalks.Patch.read_continuousOn
#print axioms KT3.ResidueStalks.Patch.differential_continuousOn
#print axioms KT3.ResidueStalks.Patch.coefficient_continuousOn
#print axioms KT3.ResidueStalks.Patch.test_continuousOn
