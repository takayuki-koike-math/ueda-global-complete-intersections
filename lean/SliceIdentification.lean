import SliceScalarEquations
import SliceLocusProductsCover
import SliceReduction

/-! # Identification with the unique rank-one inverse in the chosen disk charts -/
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

open JetEquations
namespace Selection
variable [T2Space Y] [ConnectedSpace Y] {T : Opens X} {q : ℕ}
    {bx : AX.Pure (q+1+(r+1))}
    (S : Selection D (q+1) T) (v : H r) (h : IsTransverse i bx D.s)
    (H' : IsSubmanifold AX (branch i D.s v)) {F : Coefficients S.base (Fin (r+1))}

theorem disk_equations (hf : S.main.Equations F) (hs : S.Restricted v h H' F) :
    (S.diskCover v h H').Equations (scalarFamily F v) :=
  S.scalar_equations (Z := TopCat.of (branch i D.s v)) (B := H'.atlas)
    (sliceLift H' i (h.mem_branch v)) H'.inclusionMap (fun _ => rfl)
    (S.diskCover v h H') rfl
    (fun j _ _ => Eventually.of_forall (S.diskCover_base v h H' j)) hf hs

theorem disk_identification [CompactSpace Y]
    (hi : ClosedEmbedding.Presentation i) (nt : NonTorsion i D.inv)
    (hf : S.main.Equations F) (hs : S.Restricted v h H' F)
    (G : Coefficients S.base (Fin 1)) :
    (S.diskCover v h H').Equations G ↔ G = scalarFamily F v := by
  have he := S.disk_equations v h H' hf hs
  refine ⟨fun hg => ?_,fun eq => eq.symm ▸ he⟩
  exact (S.diskCover v h H').equations_unique
    (sliceLift_presentation H' i (h.mem_branch v) hi) S.middle_cov
    (nt.along (Z := TopCat.of (branch i D.s v)) (B := H'.atlas)
      (sliceLift_comp H' i (h.mem_branch v))) hg he

end Selection

end
end KT3.CI
#print axioms KT3.CI.Selection.disk_equations
#print axioms KT3.CI.Selection.disk_identification
