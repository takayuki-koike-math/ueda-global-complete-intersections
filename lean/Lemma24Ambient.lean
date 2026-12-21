import CIAmbientTransfer

/-! # Intrinsic formulation on open neighborhoods in the ambient manifold -/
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


open Descent Descent.Frame AnalyticGeometry JetEquations

namespace Selection
variable [T2Space Y] {T : Opens X} (S : Selection D n T)

/-- The inverse equations on X characterize the coefficients uniquely. -/
def AmbientConclusion : Prop :=
  (∃! F, S.main.Equations F) ∧
    ∀ F, S.main.Equations F → S.Solutions F ∧ (∀ d, Extends A F d) ∧
      ∃ G, S.atlas.Equations G ∧
        F = JetEquations.restrict (SerreRestriction.StepTwo.ProductCover.base_sub S.small) G

variable [CompactSpace Y] [ConnectedSpace Y] [NeZero r]

theorem ambient_conclusion (hi : ClosedEmbedding.Presentation i)
    (nt : NonTorsion i D.inv) (h : S.Conclusion) : S.AmbientConclusion := by
  obtain ⟨⟨F,hF,u⟩,sol⟩ := h
  refine ⟨⟨F,(S.main.equations_iff hi S.middle_cov nt).mpr hF,
    fun G hG => u G (S.main.formal_of_equations hi hG)⟩,?_⟩
  intro G hG
  obtain ⟨hs,_,he,H,hH,eq⟩ := sol G (S.main.formal_of_equations hi hG)
  exact ⟨hs,he,H,(S.atlas.equations_iff hi S.outer_cov nt).mpr hH,eq⟩

end Selection

variable {M : Modules.Mod AX.object.space.toRingedSpace} {T : Opens X}

theorem lemma_2_4_ambient [CompactSpace X] [T2Space X] [ConnectedSpace Y] [NeZero r]
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (n+r)) (by' : A.Pure n)
    (hM : Modules.Invertible M) (s : Fin r → Frame.sec M ⊤)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (tr : IsTransverse i bx s) (ht : ∀ p, i.val.base p ∈ T) :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    ∃ S : Selection (LineAtlas.ofFlat hi hM s flat) n T,
      (∀ m : ℕ, HasType i s (m+1) ↔ ∃ u, S.main.AmbientType (m+1) u) ∧
      (InfiniteType i s ↔ S.main.AmbientInfinite) ∧
      (NonTorsion i hM → InfiniteType i s → S.AmbientConclusion) := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  obtain ⟨S,hs,hv,sol⟩ := lemma_2_4 hi bx by' hM s flat tr ht
  exact ⟨S,hs,hv,fun nt h => S.ambient_conclusion hi nt (sol nt h)⟩

end
end KT3.CI
#print axioms KT3.CI.Selection.ambient_conclusion
#print axioms KT3.CI.lemma_2_4_ambient
