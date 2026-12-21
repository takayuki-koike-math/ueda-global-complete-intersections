import NormalPicardValues
import NormalPicardAlong

/-! # The restricted dual line from the inverse transition functions -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open UedaEstimate UedaEstimate.Cech
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open AnalyticGeometry AnalyticGeometry.Cartier.Pullback Potentials.FlatLines
open scoped Classical
namespace KT3.LinePull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    (i : A.object ⟶ AX.object) {J : Type} {O : J → Opens Y} {W : J → Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    (b : ∀ j, Frame M (W j)) (trace : ∀ j p, i.val.base p ∈ W j ↔ p ∈ O j)
    (cov : iSup O = ⊤) (N : Edges O Torus)
    (hn : ∀ j k p, p ∈ O j → p ∈ O k →
      coeffAt b j k (i.val.base p) = (Cech.transition N j k p)⁻¹)

include hn in
theorem inverse_presents :
    UedaEstimate.Bundle.Presents (R := A.object) (frames i b trace) cov (-N) := by
  apply presents_of_coeff
  intro t p
  rw [transition_neg N (p.property 0) (p.property 1)]
  exact (restricted_coeff i b trace (t 0) (t 1) (meet O t)
    (fun _ hp => hp 0) (fun _ hp => hp 1) p).trans
      (hn _ _ p.val (p.property 0) (p.property 1))

include hn trace cov in
theorem closed_of_inverse : Cech.Closed N := by
  have h := (inverse_presents i b trace cov N hn).closed
  unfold Cech.Closed at *
  rw [map_neg,neg_eq_zero] at h
  exact h

include hn trace in
theorem dual_class (hM : Modules.Invertible M) (cl : Cech.Closed N) :
    sheafI A.object (Cech.classOf cov N cl) =
      -Intersection.restrictLine i (lineClass M hM) := by
  have hp := inverse_presents i b trace cov N hn
  have he := UedaEstimate.Bundle.presentation_picard (R := A.object) (frames i b trace)
    cov hp (FramePullback.invertible (ringed i) hM)
  have e := (congrArg (sheafI A.object) (class_neg cov N cl hp.closed)).trans
    (map_neg (sheafI A.object) _)
  exact neg_eq_iff_eq_neg.mp (e.symm.trans (he.trans (Intersection.restrict_apply i hM).symm))

end
end KT3.LinePull
#print axioms KT3.LinePull.inverse_presents
#print axioms KT3.LinePull.closed_of_inverse
#print axioms KT3.LinePull.dual_class
