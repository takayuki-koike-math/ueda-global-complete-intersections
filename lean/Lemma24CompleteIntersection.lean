import CICommonRatio

/-! # Lemma 2.4 for transverse global sections of a line bundle -/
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
    {D : LineAtlas i r} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open Descent Descent.Frame AnalyticGeometry

variable {M : Modules.Mod AX.object.space.toRingedSpace} {T : Opens X}

/-- Choose the coordinates first. The flat structure is required only on Y.
The geometry uses transversality along Y, so other zero components away
from Y do not affect the statement. -/
theorem coordinates_2_3 [CompactSpace X] [T2Space X]
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (n+r)) (by' : A.Pure n)
    (hM : Modules.Invertible M) (s : Fin r → Frame.sec M ⊤)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (tr : IsTransverse i bx s) (ht : ∀ p, i.val.base p ∈ T) :
    Nonempty (Selection (LineAtlas.ofFlat hi hM s flat) n T) := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  exact select _ hi bx by' tr ht

/-- The initial cover in the type hypothesis need not agree with the chosen
products. In fact it may be different for every finite order. -/
theorem lemma_2_4 [CompactSpace X] [T2Space X] [ConnectedSpace Y] [NeZero r]
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (n+r)) (by' : A.Pure n)
    (hM : Modules.Invertible M) (s : Fin r → Frame.sec M ⊤)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (tr : IsTransverse i bx s) (ht : ∀ p, i.val.base p ∈ T) :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    ∃ S : Selection (LineAtlas.ofFlat hi hM s flat) n T,
      (∀ m : ℕ, HasType i s (m+1) ↔ ∃ u, S.main.AmbientType (m+1) u) ∧
      (InfiniteType i s ↔ S.main.AmbientInfinite) ∧
      (NonTorsion i hM → InfiniteType i s → S.Conclusion) := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  obtain ⟨S⟩ := coordinates_2_3 hi bx by' hM s flat tr ht
  exact ⟨S,S.main.type_iff hi bx by' tr S.middle_cov,
    S.main.infinite_iff hi bx by' tr S.middle_cov,S.lemma_2_4 hi bx by' tr⟩

end
end KT3.CI
#print axioms KT3.CI.coordinates_2_3
#print axioms KT3.CI.lemma_2_4
