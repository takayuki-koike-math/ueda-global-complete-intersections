import LinearFirstDivisor
import Section3Linearization
import LinearSectionFour

/-! # Proposition 3.1 with the cited torsion input isolated -/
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

/-- The local conclusion used from the higher-codimension torsion result
in Section 2. Only the divisor of the first section is involved.
The first hyperplane, its normal transitions and finite order are supplied
by the caller. The cited existence statement remains a premise. -/
def TorsionDivisorInput : Prop :=
  ∀ {X Y : TopCat.{0}} [T2Space X] [T2Space Y] [SecondCountableTopology X]
    [CompactSpace Y] [ConnectedSpace Y] {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q r : ℕ} {D : LineAtlas i (r+2)} {T : Opens X},
    ClosedEmbedding.Presentation i → A.Pure (q+1) → ∀ bx : AX.Pure (q+1+(r+2)),
    IsTransverse i bx D.s → InfiniteType i D.s →
    ∀ S : Selection D (q+1) T, S.main.FirstFlag →
    ∀ d : ℕ, 0 < d → d • Intersection.restrictLine i (lineClass D.M D.inv) = 0 →
    FirstDivisor i D.s

theorem FlatNear.shrink (h : FlatNear i M) (hM : Modules.Invertible M)
    (ht : ∀ p, i.val.base p ∈ T) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V := by
  obtain ⟨G,f,hg,hf⟩ := h
  refine ⟨iSup G ⊓ T,inf_le_right,fun p => ⟨Opens.mem_iSup.mpr ⟨p,hg p⟩,ht p⟩,?_⟩
  exact flat_of_frames (V := iSup G ⊓ T) hM G f (fun x => Opens.mem_iSup.mp x.property.1)
    (fun p q x _ => hf p q x)

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace Y]
    {q : ℕ}

theorem torsion_linearization {s : Fin (r+2) → Frame.sec M ⊤} {bx : AX.Pure (q+1+(r+2))}
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (nt : ¬ NonTorsion i hM) (hinf : InfiniteType i s) (ht : ∀ p, i.val.base p ∈ T)
    (tor : TorsionDivisorInput) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  let D := LineAtlas.ofFlat hi hM s flat
  obtain ⟨S⟩ := select D hi bx by' tr ht
  unfold NonTorsion at nt
  push Not at nt
  obtain ⟨d,hd,htor⟩ := nt
  exact S.flat_first (tor hi by' bx tr hinf S S.main.first_flag d hd htor)

variable [ConnectedSpace X] {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (q+1+(r+1))}
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s) (gx : Fundamental.Metric bx) (hk : gx.Kahler)
    (ht : ∀ p, i.val.base p ∈ T)

include by' tr hi hM hz flat hinf gx hk ht

/-- Rank one uses exactly the stipulated hypersurface assertion. Only
rank at least two with finite order needs the Section 2 torsion input. -/
theorem proposition_3_1 (hyp : HypersurfaceAssertion) (tor : TorsionDivisorInput) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V := by
  cases r with
  | zero =>
    exact (hypersurface_rank_one by' tr hi hM hz flat hinf gx hk hyp).shrink hM ht
  | succ r =>
    by_cases nt : NonTorsion i hM
    · exact proposition_3_1_nontorsion by' tr hi hM hz flat nt hinf gx hk ht hyp
    exact torsion_linearization by' tr hi hM flat nt hinf ht tor

/-- Insert the proof from Section 4 in the nonextension case. -/
theorem linearization_of_remaining_cases
    (ext : ExtendingPowerAssertion) (tor : TorsionDivisorInput) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V :=
  proposition_3_1 by' tr hi hM hz flat hinf gx hk ht (hypersurface_of_extending ext) tor

end
end KT3.CI
#print axioms KT3.CI.FlatNear.shrink
#print axioms KT3.CI.torsion_linearization
#print axioms KT3.CI.proposition_3_1
#print axioms KT3.CI.linearization_of_remaining_cases
