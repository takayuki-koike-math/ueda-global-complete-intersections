module

public import ANNS.ChapterIII.DisplayNullTransfer
public import ANNS.ChapterIII.AnalyticPluripolar
public import ANNS.ChapterIII.PicardDolbeault

/-! # ANNS III.2.93 and III.2.112. Negligibility for the Hermitian volume -/
@[expose] public section
noncomputable section
open TopologicalSpace MeasureTheory Set
namespace ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 4900

namespace HodgeVolume
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {A : Atlas X} {n : ℕ} {b : A.Pure n} (g : Fundamental.Metric b)

theorem ae_outside_polar {Z : Set X} (hz : A.Pluripolar Z) :
    ∀ᵐ x ∂dV g, x ∉ Z := by
  let P := ProductBundle.bundle A 1
  obtain ⟨s,hc⟩ := isCompact_univ.elim_finite_subcover
    (fun a : P.Display => (a.base : Set X)) (fun a => a.base.isOpen)
    (fun x _ => mem_iUnion.mpr (P.displays_cover x))
  have ht : ∀ᵐ x ∂(dV g).restrict Set.univ, x ∉ Z := by
    apply ae_restrict_of_ae_restrict_of_subset hc
    apply (ae_restrict_biUnion_iff (μ := dV g) (fun a : P.Display => (a.base : Set X))
      s.countable_toSet (fun x => x ∉ Z)).mpr
    intro a _
    apply Hodge.display_ae g a
    exact hz.ae_outside a.admitted MeasureTheory.volume a.base
  rwa [Measure.restrict_univ] at ht

end HodgeVolume
end ANNS.ChapterIII.ComplexGeometry
#print axioms ANNS.ChapterIII.ComplexGeometry.HodgeVolume.ae_outside_polar
