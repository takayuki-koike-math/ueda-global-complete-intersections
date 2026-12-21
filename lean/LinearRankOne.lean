import LinearHypersurface

/-! # Proposition 3.1 in codimension one, with no restriction on torsion -/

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
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : ℕ}

open Descent Descent.Frame AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open KT3.IdealSequence KT3.LaurentFamily JetEquations

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    [ConnectedSpace X] [ConnectedSpace Y]
    {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin 1 → Frame.sec M ⊤} {bx : AX.Pure (q+1+1)}

/-- A transverse section with zero set exactly Y identifies its line with
the divisor line. Restricting this identification gives the required flat
normal bundle even when its character is torsion. -/
theorem hypersurface_rank_one (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i)
    (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s)
    (gx : Fundamental.Metric bx) (hk : gx.Kahler) (hyp : HypersurfaceAssertion) :
    FlatNear i M := by
  have hid : lineClass (sheaf i) (rank_one hi bx by') = Line.cl (idealLine hi bx by') :=
    (class_eq_iff _ (idealLine hi bx by').rank).mpr ⟨idealLineIso hi bx by'⟩
  have hd : Line.cl (Line.dual (idealLine hi bx by')) = lineClass M hM := by
    rw [Line.dual_class,← hid]
    exact (ideal_class hi by' hM tr hz).symm
  have hm := FramePullback.invertible (ringed i) hM
  have hn : Line.cl (IntrinsicNormal.normal hi bx by') =
      lineClass (FlatIdeal.pull i M) hm := by
    rw [IntrinsicNormal.normal_class,hd]
    exact Intersection.restrict_apply i hM
  have hnormal : SpaceBundle.Flat.definition_2_123 A.object
      (IntrinsicNormal.normal hi bx by').sheaf 1 := by
    rw [← sheaf_image_iff (R := A.object) (IntrinsicNormal.normal hi bx by').rank]
    change Line.cl (IntrinsicNormal.normal hi bx by') ∈ Set.range (sheafI A.object)
    rw [hn]
    exact (sheaf_image_iff (R := A.object) hm).mpr flat
  exact (FlatNear.congr i (Line.dual (idealLine hi bx by')).rank hM hd).mp
    (hyp hi bx by' gx hk hnormal hM tr hz hinf)

end
end KT3.CI
#print axioms KT3.CI.hypersurface_rank_one
