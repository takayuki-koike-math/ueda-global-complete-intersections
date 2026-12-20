import GlobalSerre

/-! # Step 1, with the residue taken on the chosen smooth pole representative -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

open SerreRestriction ResidueCohomology
open ResidueStalks (includePole)
open ResidueStalks.Global (residue adapted exact_sequence)

variable (S : GlobalComplex hi bx by')


variable (reading : ReadsPole hi gx hx gy hy S)

omit [PreconnectedSpace X] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem trace_representative (ξ : Serre.Group AX (pole i bx) q)
    (Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q)
    (hΞ : CanonicalDual.project (idealLineIso hi bx by') bx q Ξ = ξ) :
    CanonicalDual.project (iso A) by' q (S.res.mapCycle q Ξ) =
      (ImageComparison.onCanonical hi by' q) (induced (residue hi bx by') q ξ) := by
  subst ξ
  exact S.project_res hi q Ξ

include reading in
theorem step_one_pole
    {v : Space gy} (hv : v ∈ (KahlerOne.image gy (KahlerOne.sections i bx by'))ᗮ)
    (hu : ‖v‖ = 1) :
    ∃ ξ : Serre.Group AX (pole i bx) q,
      ∀ Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q,
        CanonicalDual.project (idealLineIso hi bx by') bx q Ξ = ξ →
        testFirst gy (antiCycle gy hy (holomorphic gy v)) (S.res.mapCycle q Ξ) = 1 ∧
        ∀ θ : dualCycle by', CanonicalDual.project (iso A) by' q θ =
            CanonicalDual.project (iso A) by' q (S.res.mapCycle q Ξ) →
          testFirst gy (antiCycle gy hy (holomorphic gy v)) θ = 1 := by
  obtain ⟨ξ,hξ⟩ := global_normalized_residue hi gx hx gy hy S reading hv hu
  have h : antiClass by' (antiCycle gy hy (holomorphic gy v)) = hodge gy hy v :=
    (dol_eq _ by').trans (conjugate_class gy hy _).symm
  refine ⟨ξ,fun Ξ hΞ => ?_⟩
  have hr := trace_representative hi S ξ Ξ hΞ
  exact ⟨hξ _ _ h hr,fun θ hθ => hξ _ θ h (hθ.trans hr)⟩

include reading in
theorem step_one_form
    {v : Space gy} (hv : v ∈ (KahlerOne.image gy (KahlerOne.sections i bx by'))ᗮ)
    (hu : ‖v‖ = 1) :
    ∃ Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q,
      ∃ θ : dualCycle by', S.res.onOpen q ⊤ Ξ.val = θ.val ∧
        testFirst gy (antiCycle gy hy (holomorphic gy v)) θ = 1 := by
  obtain ⟨ξ,hξ⟩ := step_one_pole hi gx hx gy hy S reading hv hu
  obtain ⟨Ξ,hΞ⟩ := CanonicalDual.onto (idealLineIso hi bx by') bx q ξ
  exact ⟨Ξ, S.res.mapCycle q Ξ,rfl,(hξ Ξ hΞ).1⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.trace_representative
#print axioms KT3.LaurentFamily.step_one_pole
#print axioms KT3.LaurentFamily.step_one_form
