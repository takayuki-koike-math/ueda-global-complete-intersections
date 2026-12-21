import NormalPicard
import ANNS.ChapterIII.ConstantLineTransitions

/-! # Unit conormal frames determine the canonical normal cocycle -/
open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open UedaEstimate UedaEstimate.Cech
open scoped Classical Topology
namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n)

def UnitFrames : Prop := ∀ j k p, p ∈ O j → p ∈ O k → ‖P.factor j k (i.val.base p)‖ = 1

theorem parallel_of_unit (h : P.UnitFrames) : P.Parallel := by
  intro j k
  refine ⟨?_,fun p => h j k p.val p.property.1 p.property.2⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  have hp : i.val.base p.val ∈ P.W j ⊓ P.W k :=
    ⟨(P.trace j p.val).mpr p.property.1,(P.trace k p.val).mpr p.property.2⟩
  have hg : AX.Good (P.factor j k) (i.val.base p.val) :=
    Atlas.extend_good (A := AX) (W := P.W j ⊓ P.W k) _ hp
  have hv : A.Good (P.factor j k ∘ i.val.base) p.val :=
    hg.comp (Atlas.regular_of_morphism i p.val)
  have he : ∀ᶠ y in 𝓝 p.val, ‖(P.factor j k ∘ i.val.base) y‖ = 1 := by
    filter_upwards [(O j ⊓ O k).isOpen.eventually_mem p.property] with y hy
    exact h j k y hy.1 hy.2
  exact continuous_subtypeVal.continuousAt.eventually
    (HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.Flatness.near_constant hv he)

theorem unique_normalized (cov : iSup O = ⊤) (h : P.UnitFrames) :
    ∃! N : Edges O Torus, Cech.Closed N ∧ P.Normalized N := by
  obtain ⟨N,hc,hn⟩ := P.exists_normalized cov (P.parallel_of_unit h)
  exact ⟨N,⟨hc,hn⟩,fun _ h' => P.normalized_unique h'.2 hn⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.parallel_of_unit
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.unique_normalized
