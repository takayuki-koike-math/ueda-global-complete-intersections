import LinearScalar
import LinearFrameExact

/-! # A unitary flat line on a hypersurface neighborhood supplies the scalar input -/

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



namespace Selection
variable [T2Space X] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
    {T : Opens X} {q : ℕ} {bx : AX.Pure (q+1+(r+1))}
    (S : Selection D (q+1) T) (v : H r) (h : IsTransverse i bx D.s)
    (H' : IsSubmanifold AX (branch i D.s v))

/-- The first-order normalization, fixed-base inverse and its convergence
are consequences of flatness of the restricted line near Y. -/
theorem input_on_slice (hi : ClosedEmbedding.Presentation i) (nt : NonTorsion i D.inv)
    (hflat : FlatNear (X := TopCat.of (branch i D.s v)) (AX := H'.atlas)
      (sliceLift H' i (h.mem_branch v))
      (FlatIdeal.pull (Y := TopCat.of (branch i D.s v)) (A := H'.atlas) H'.inclusionMap D.M)) :
    S.ScalarInput v h H' := by
  have hs := sliceLift_presentation H' i (h.mem_branch v) hi
  obtain ⟨u,hu,he⟩ := (S.diskCover v h H').exact_of_flat hs hflat
  exact (S.diskCover v h H').scalar_input hs S.middle_cov
    (nt.along (Z := TopCat.of (branch i D.s v)) (B := H'.atlas)
      (sliceLift_comp H' i (h.mem_branch v))) hu he S.inside

end Selection
end
end KT3.CI
#print axioms KT3.CI.Selection.input_on_slice
