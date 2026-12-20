import PatchContinuity

/-! # Continuous test products from a moving disk in the residue chart -/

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

variable [FiniteDimensional ℝ E]

theorem inverse_continuousOn {L : Z → E ≃L[ℝ] H n}
    (hl : ContinuousOn (fun z => (L z).toContinuousLinearMap) s) :
    ContinuousOn (fun z => (L z).symm.toContinuousLinearMap) s := by
  let := FiniteDimensional.completeSpace ℝ E
  have h : ContinuousOn (fun z => (L z).toContinuousLinearMap.inverse) s := by
    intro z hz
    have hi : (L z).toContinuousLinearMap.IsInvertible := ⟨L z,rfl⟩
    have hc : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (L z).toContinuousLinearMap :=
      hi.contDiffAt_map_inverse
    exact hc.continuousAt.comp_continuousWithinAt (f := fun x => (L x).toContinuousLinearMap) (hl z hz)
  simpa only [ContinuousLinearMap.inverse_equiv] using h

omit [FiniteDimensional ℝ E] in
theorem quotient_continuousOn {w : Z → Step2Flat.Form E 1} {η : Z → Step2Flat.Form E (n+1)} {e : Z → E}
    (hw : ContinuousOn w s) (hη : ContinuousOn η s) (he : ContinuousOn e s)
    (hne : ∀ z ∈ s, oneToLinear (w z) (e z) ≠ 0) :
    ContinuousOn (fun z => normalQuotient (w z) (η z) (e z)) s := by
  let J := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
  have ha : ContinuousOn (fun z => oneToLinear (w z) (e z)) s :=
    (J.symm.continuous.comp_continuousOn hw).clm_apply he
  have hb : ContinuousOn (fun z => insertVector (η z) (e z)) s :=
    ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).continuous.comp_continuousOn
      hη).clm_apply he
  exact (ha.inv₀ hne).smul hb

theorem wedge_continuousOn {γ : Z → Step2Flat.Form E n} {β : Z → Step2Flat.Form E k}
    (hg : ContinuousOn γ s) (hb : ContinuousOn β s) :
    ContinuousOn (fun z => wedge (γ z) (β z)) s :=
  (wedgeRealCLM.continuous.comp_continuousOn hg).clm_apply hb

theorem left_continuousOn {β : Z → Step2Flat.Form E 1} {γ : Z → Step2Flat.Form E k}
    (hb : ContinuousOn β s) (hg : ContinuousOn γ s) :
    ContinuousOn (fun z => left (β z) (γ z)) s :=
  (continuousOn_const (c := (-1:ℝ)^k)).smul (wedge_continuousOn hg hb)

variable (a : PoleForm hi bx by') (hf : ContinuousOn f s) (hm : Set.MapsTo f s P.U)
    (hl : ContinuousOn (fun z => (ℓ z).toContinuousLinearMap) s)
    (he : ∀ z ∈ s, P.gradient (f z) P.w ≠ 0)

include hf hm hl he

theorem divided_continuousOn :
    ContinuousOn (fun z => P.divided hi (f z) (ℓ z) a) s :=
  quotient_continuousOn (P.differential_continuousOn hf hm hl)
    (P.coefficient_continuousOn hi a hf hm hl)
    ((inverse_continuousOn hl).clm_apply continuousOn_const)
    (fun z hz => P.differential_transverse (ℓ z) (he z hz))

theorem exterior_continuousOn (u : HolOne bx) :
    ContinuousOn (fun z => wedge (P.divided hi (f z) (ℓ z) a)
      (P.ambientAnti (f z) (ℓ z) u)) s :=
  wedge_continuousOn (P.divided_continuousOn hi a hf hm hl he) (P.test_continuousOn u hf hm hl)

theorem interior_continuousOn {β : Z → Step2Flat.Form E 1} (hb : ContinuousOn β s) :
    ContinuousOn (fun z => left (β z) (P.divided hi (f z) (ℓ z) a)) s :=
  left_continuousOn hb (P.divided_continuousOn hi a hf hm hl he)

end Patch
end
end KT3.ResidueStalks

#print axioms KT3.ResidueStalks.Patch.inverse_continuousOn
#print axioms KT3.ResidueStalks.Patch.quotient_continuousOn
#print axioms KT3.ResidueStalks.Patch.divided_continuousOn
#print axioms KT3.ResidueStalks.Patch.exterior_continuousOn
#print axioms KT3.ResidueStalks.Patch.interior_continuousOn
