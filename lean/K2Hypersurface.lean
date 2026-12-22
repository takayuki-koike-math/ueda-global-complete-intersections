import Proposition31Complete

/-! # The finite-order normal line of a hypersurface -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {V W T : Opens X} {x : X}

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open KT3.IdealSequence KT3.LaurentFamily JetEquations

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace Y]
    {q : ℕ} {s : Fin 1 → Frame.sec M ⊤} {bx : AX.Pure (q+1+1)}

/-- The torsion branch for the intrinsic normal line does not require an
extension of a power or a metric on the ambient space. -/
theorem hypersurface_finite_order (hi : ClosedEmbedding.Presentation i)
    (by' : A.Pure (q+1))
    (flat : SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal hi bx by').sheaf 1)
    (hM : Modules.Invertible M) (tr : IsTransverse i bx s)
    (hz : NoOtherZeros i s) (hinf : InfiniteType i s)
    (d : ℕ) (hd : 0 < d) (ht : d • Line.cl (IntrinsicNormal.normal hi bx by') = 0) :
    FlatNear i (Line.dual (idealLine hi bx by')).sheaf := by
  have hid : lineClass (sheaf i) (rank_one hi bx by') = Line.cl (idealLine hi bx by') :=
    (class_eq_iff _ (idealLine hi bx by').rank).mpr ⟨idealLineIso hi bx by'⟩
  have he : Line.cl (Line.dual (idealLine hi bx by')) = lineClass M hM := by
    rw [Line.dual_class,← hid]
    exact (ideal_class hi by' hM tr hz).symm
  have hn : Line.cl (IntrinsicNormal.normal hi bx by') =
      Intersection.restrictLine i (lineClass M hM) := by
    rw [IntrinsicNormal.normal_class,he]
  have hm := FramePullback.invertible (ringed i) hM
  have hf : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1 := by
    rw [← sheaf_image_iff (R := A.object) hm,← Intersection.restrict_apply i hM,← hn]
    exact (sheaf_image_iff (R := A.object) (IntrinsicNormal.normal hi bx by').rank).mpr flat
  rw [hn] at ht
  obtain ⟨V,_,hv,h⟩ := linearization_finite_order (T := ⊤) by' tr hi hM hf hinf d hd ht
    (fun _ => trivial)
  exact (FlatNear.congr i (Line.dual (idealLine hi bx by')).rank hM he).mpr (h.flatNear hM hv)

end
end KT3.CI
#print axioms KT3.CI.hypersurface_finite_order
