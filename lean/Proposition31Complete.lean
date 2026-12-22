import Proposition31
import K2Torsion

/-! # Proposition 3.1 in all positive codimensions -/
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

/-- The specialized consequence used in Section 2. Radiality gives the
local equations for the first divisor simultaneously with all other components. -/
theorem torsion_divisor_input : TorsionDivisorInput := by
  intro X Y _ _ _ _ _ AX A i q r D T hi by' bx tr hinf S _ d hd ht
  exact S.torsion_first hi bx by' tr hinf d hd ht

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace Y]
    {q : ℕ} {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (q+1+(r+1))}
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s)

include by' tr hi hM flat hinf

/-- Direct finite-order version also covering hypersurfaces. -/
theorem linearization_finite_order (d : ℕ) (hd : 0 < d)
    (htor : d • Intersection.restrictLine i (lineClass M hM) = 0)
    (ht : ∀ p, i.val.base p ∈ T) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  let D := LineAtlas.ofFlat hi hM s flat
  obtain ⟨S⟩ := select D hi bx by' tr ht
  exact (S.torsion_flat hi bx by' tr hinf d hd htor).shrink hM ht

variable [ConnectedSpace X] (hz : NoOtherZeros i s)
    (gx : Fundamental.Metric bx) (hk : gx.Kahler) (ht : ∀ p, i.val.base p ∈ T)

include hz gx hk ht

/-- Proposition 3.1. The hypersurface assertion is the premise of the reduction. -/
theorem proposition_3_1_complete (hyp : HypersurfaceAssertion) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V :=
  proposition_3_1 by' tr hi hM hz flat hinf gx hk ht hyp torsion_divisor_input

/-- Use Section 4 on the nonextension branch of the hypersurface assertion. -/
theorem linearization_of_extending (ext : ExtendingPowerAssertion) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V :=
  linearization_of_remaining_cases by' tr hi hM hz flat hinf gx hk ht ext torsion_divisor_input

end
end KT3.CI
#print axioms KT3.CI.torsion_divisor_input
#print axioms KT3.CI.linearization_finite_order
#print axioms KT3.CI.proposition_3_1_complete
#print axioms KT3.CI.linearization_of_extending
