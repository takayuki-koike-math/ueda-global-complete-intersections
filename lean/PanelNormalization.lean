import PanelTranspose

/-! # Normalized pole representatives without a tube hypothesis -/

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
  [SecondCountableTopology Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  (F : LaurentFamily A U Q)
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}


variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

open SerreRestriction ResidueCohomology
open ResidueStalks (includePole)
open ResidueStalks.Global (residue adapted exact_sequence)


namespace Transverse

def metricTraceDuality := normalOrder (i := i) q (metricCohomologyDuality hi gx hx gy hy)

include hx in
theorem metric_trace_project (Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q) :
    CanonicalDual.project (iso A) by' q (traceCycle (bx := bx) (by' := by') hi Ξ) =
      (metricTraceDuality hi gx hx gy hy).residue
        (CanonicalDual.project (idealLineIso hi bx by') bx q Ξ) := by
  rw [traceCycle,map_smul,trace_representative hi (residueComplex hi bx by') _ Ξ rfl]
  rfl

variable [MeasurableSpace Y] [BorelSpace Y]
include hx in
theorem metric_normalized_sheaf_residue
    {v : Space gy} (hv : v ∈ (KahlerOne.image gy (KahlerOne.sections i bx by'))ᗮ) (hu : ‖v‖ = 1) :
    ∃ ξ : Serre.Group AX (pole i bx) q,
      ∀ u θ, antiClass by' u = hodge gy hy v →
        CanonicalDual.project (iso A) by' q θ =
          (ImageComparison.onCanonical hi by' q) (induced (residue hi bx by') q ξ) →
        testFirst gy u θ = 1 := by
  have := KahlerOne.finite gy
  let R := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by') (KahlerOne.compat_sections i gx hx gy hy)
  let D := metricCohomologyDuality hi gx hx gy hy
  obtain ⟨ξ,hξ⟩ := R.residue_pairing D hv hu
  change -pairing gy (Nat.add_comm 1 q) ((ImageComparison.onCanonical hi by' q) (induced (residue hi bx by') q ξ)) (hodge gy hy v) = 1 at hξ
  refine ⟨ξ,?_⟩
  intro u θ hU hθ
  rw [testFirst_pairing, hU, hθ]
  exact hξ


include hx in
theorem metric_normalized_trace
    {v : Space gy} (hv : v ∈ (KahlerOne.image gy (KahlerOne.sections i bx by'))ᗮ) (hu : ‖v‖ = 1) :
    ∃ (Ξ : CanonicalDual.Cocycles (idealLine hi bx by') (q+1+1) q) (θ : dualCycle by'),
      trace (bx := bx) (by' := by') hi Ξ.val = θ.val ∧
      ∀ θ' : dualCycle by', CanonicalDual.project (iso A) by' q θ' =
        CanonicalDual.project (iso A) by' q θ →
        testFirst gy (antiCycle gy hy (holomorphic gy v)) θ' = 1 := by
  have := KahlerOne.finite gy
  let R := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by')
    (KahlerOne.compat_sections i gx hx gy hy)
  obtain ⟨ξ,hξ⟩ := R.residue_pairing (metricTraceDuality hi gx hx gy hy) hv hu
  obtain ⟨Ξ,hΞ⟩ := CanonicalDual.onto (idealLineIso hi bx by') bx q ξ
  refine ⟨Ξ,traceCycle (bx := bx) (by' := by') hi Ξ,rfl,?_⟩
  intro θ hθ
  have h : antiClass by' (antiCycle gy hy (holomorphic gy v)) = hodge gy hy v :=
    (dol_eq _ by').trans (conjugate_class gy hy _).symm
  rw [testFirst_pairing,h,hθ,metric_trace_project hi gx hx gy hy,hΞ]
  exact hξ

end Transverse
end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.Transverse.metric_trace_project
#print axioms KT3.LaurentFamily.Transverse.metric_normalized_sheaf_residue
#print axioms KT3.LaurentFamily.Transverse.metric_normalized_trace
