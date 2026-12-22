import DPVanishing
import DPElliptic

/-! # §5. Infinite type for a non-torsion restriction to an elliptic curve -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet KT3.JetEquations KT3.FlatPicard
namespace KT3.CI.DP
noncomputable section

open Descent Descent.Frame AnalyticGeometry.Cartier.Pullback

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r : ℕ} [NeZero r]
    {M : Modules.Mod AX.object.space.toRingedSpace}
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace Y]

/-- For a non-torsion flat restriction, elliptic Serre duality kills every
obstruction group, hence the given sections form a system of infinite type. -/
theorem infinite_elliptic (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (1+r)) (by' : A.Pure 1) (hM : Modules.Invertible M)
    (s : Fin r → Frame.sec M ⊤)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (tr : IsTransverse i bx s)
    (hK : Nonempty (Tangent.omega by' 1 ≅ (Line.trivial A).sheaf))
    (nt : NonTorsion i hM) :
    InfiniteType i s := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  let : SecondCountableTopology Y := he.toIsEmbedding.secondCountableTopology
  have hR := FramePullback.invertible (ringed i) hM
  let L := Gluing.ofModule (A := A) hR
  have hL : Line.cl L = Intersection.restrictLine i (lineClass M hM) :=
    ((class_eq_iff L.rank hR).mpr ⟨(Gluing.sectionIso (A := A) hR).symm⟩).trans
      (Intersection.restrict_apply i hM).symm
  have hf : SpaceBundle.Flat.definition_2_123 A.object L.sheaf 1 := by
    rw [← sheaf_image_iff (R := A.object) L.rank]
    change Line.cl L ∈ _
    rw [hL,Intersection.restrict_apply i hM]
    exact (sheaf_image_iff (R := A.object) hR).mpr flat
  apply infinite_of_vanishing hi bx by' hM s flat tr L hL
  intro d hd
  apply elliptic_negative by' hK L hf
  rw [hL]
  exact nt d hd

end
end KT3.CI.DP
#print axioms KT3.CI.DP.infinite_elliptic
