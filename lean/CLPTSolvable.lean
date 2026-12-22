import CLPTIdeal
import CLPTDual

/-! # Exactness near the trivial character with the full space of harmonic parameters -/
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
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO

namespace KT3.CI.CLPT
noncomputable section

open KahlerOne LaurentFamily SerreRestriction SerreRestriction.StepTwo
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ConnectedSpace Y]
    {A : Atlas Y} {AX : Atlas X} {i : A.object ⟶ AX.object}
    {q : ℕ} {bx : AX.Pure (q+1+1)}
    (hi : ClosedEmbedding.Presentation i) (by' : A.Pure (q+1))
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)
variable [MeasurableSpace X] [BorelSpace X]

abbrev parameter :=
  AntiParameter.ofKahler (idealLine hi bx by') gx hx
    ((holomorphic gx).toLinearMap.comp (⊤ : Submodule ℂ (Space gx)).subtype)

def Solvable (a : Space gx) : Prop :=
  (parameter hi by' gx hx).ExactAt q ⟨a,Submodule.mem_top⟩

theorem solvable_near
    (flat : SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal hi bx by').sheaf 1)
    (nt : ∀ d : ℕ, 0 < d → d • Line.cl (IntrinsicNormal.normal hi bx by') ≠ 0) :
    ∀ᶠ a in 𝓝 (0 : Space gx), Solvable hi by' gx hx a := by
  let := KahlerOne.finite gx
  have h := exact_dual hi gx (parameter hi by' gx hx) (ideal_zero hi by' gx hx flat nt)
  let f : Space gx → (⊤ : Submodule ℂ (Space gx)) := fun a => ⟨a,Submodule.mem_top⟩
  have hh : Continuous f := continuous_id.subtype_mk _
  have h0 : f 0 = 0 := rfl
  have ht : Tendsto f (𝓝 0) (𝓝 0) := h0 ▸ (hh.tendsto 0)
  exact ht.eventually h

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.solvable_near
