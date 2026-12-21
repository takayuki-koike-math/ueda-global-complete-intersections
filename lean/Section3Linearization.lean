import LinearHypersurface
import LinearInverse

/-! # Proposition 3.1, from the hypersurface assertion to the actual neighborhood -/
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

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback JetEquations
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace Y]
    {q : ℕ} {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (q+1+(r+1))}
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (nt : NonTorsion i hM) (hinf : InfiniteType i s) (gx : Fundamental.Metric bx)
    (hk : gx.Kahler)

include by' tr hi hM hz flat nt hinf gx hk

/-- The construction retains the original unique formal solution, its sum,
the two inverse identities with parameters, and the new frames. -/
theorem section_3_linearization (ht : ∀ p, i.val.base p ∈ T) (hyp : HypersurfaceAssertion) :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    ∃ (S : Selection (LineAtlas.ofFlat hi hM s flat) (q+1) T)
      (F : Coefficients S.base (Fin (r+1))),
      S.main.Equations F ∧ (∀ G, S.main.Equations G → G = F) ∧ S.Solutions F ∧
      S.Converges F ∧ ∃ u, S.Realizes F u := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  obtain ⟨S,F,hf,hu,hs,hc⟩ :=
    hypersurface_convergence (by' := by') tr hi hM hz flat nt hinf gx hk ht hyp
  exact ⟨S,F,hf,hu,hs,hc,S.realize_inverse hi nt hf hc ht⟩

/-- No convergence or finite-order lifting premise remains. -/
theorem proposition_3_1_nontorsion (ht : ∀ p, i.val.base p ∈ T)
    (hyp : HypersurfaceAssertion) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  obtain ⟨S,F,_,_,_,_,u,_,_,_,hu⟩ :=
    section_3_linearization by' tr hi hM hz flat nt hinf gx hk ht hyp
  exact hu.flatOn

end
end KT3.CI
#print axioms KT3.CI.section_3_linearization
#print axioms KT3.CI.proposition_3_1_nontorsion
