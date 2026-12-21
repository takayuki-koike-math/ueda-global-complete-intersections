import IntrinsicNormal
import SliceIdealLine
import SliceFlat

/-! # The divisor line and the intrinsic normal bundle of a simple zero -/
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
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open Descent Descent.Frame
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
open AnalyticGeometry.Cartier.Pullback Opposite
variable {Z : TopCat.{0}} {B : Atlas Z} {a : A.object ⟶ B.object}
    {b : B.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤}
    {W W' : Opens X} {z : Z}

open AnalyticGeometry KT3.IdealSequence KT3.LaurentFamily

variable [T2Space Z] [SecondCountableTopology Z] {q : ℕ}
    (ha : ClosedEmbedding.Presentation a) (bs : B.Pure (q+1+1)) (by' : A.Pure (q+1))
    (hM : Modules.Invertible M)

def LinesOn (a : A.object ⟶ B.object) (b : B.object ⟶ AX.object)
    (ha : ClosedEmbedding.Presentation a) (bs : B.Pure (q+1+1)) (by' : A.Pure (q+1))
    (M : Modules.Mod AX.object.space.toRingedSpace) : Prop :=
  Nonempty ((Line.dual (idealLine ha bs by')).sheaf ≅ FlatIdeal.pull b M) ∧
  Nonempty ((IntrinsicNormal.normal ha bs by').sheaf ≅ FlatIdeal.pull i M)

include hM in
theorem lines_on (he : a ≫ b = i)
    (h : IsTransverse a bs (pullFirst b s)) (hz : NoOtherZeros a (pullFirst b s)) :
    LinesOn (i := i) a b ha bs by' M := by
  have hm := FramePullback.invertible (ringed b) hM
  have hid : lineClass (sheaf a) (rank_one ha bs by') = Line.cl (idealLine ha bs by') :=
    (class_eq_iff _ (idealLine ha bs by').rank).mpr ⟨idealLineIso ha bs by'⟩
  have hd : Line.cl (Line.dual (idealLine ha bs by')) =
      lineClass (FlatIdeal.pull b M) hm := by
    rw [Line.dual_class,← hid]
    exact (ideal_class ha by' hm h hz).symm
  have hn : Line.cl (IntrinsicNormal.normal ha bs by') =
      lineClass (FlatIdeal.pull i M) (FramePullback.invertible (ringed i) hM) := by
    rw [IntrinsicNormal.normal_class,hd,pull_class hM he]
    exact Intersection.restrict_apply i hM
  exact ⟨(class_eq_iff _ _).mp hd,(class_eq_iff _ _).mp hn⟩

end
end KT3.CI
#print axioms KT3.CI.lines_on
