import K2Hypersurface

/-! # The remaining non-torsion extension case of the hypersurface corollary -/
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

open AnalyticGeometry KT3.LaurentFamily

/-- Only the case where the intrinsic normal line has infinite order
and some positive power extends to the compact ambient manifold. -/
def NonTorsionExtensionAssertion : Prop :=
  ∀ {Z Y : TopCat.{0}} [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
    [ConnectedSpace Z] [ConnectedSpace Y] {B : Atlas Z} {A : Atlas Y}
    {a : A.object ⟶ B.object} {q : ℕ} (ha : ClosedEmbedding.Presentation a)
    (bs : B.Pure (q+1+1)) (by' : A.Pure (q+1)) (g : Fundamental.Metric bs),
    g.Kahler →
    SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal ha bs by').sheaf 1 →
    ∀ {N : Modules.Mod B.object.space.toRingedSpace} {t : Fin 1 → Frame.sec N ⊤},
    Modules.Invertible N → IsTransverse a bs t → NoOtherZeros a t → InfiniteType a t →
    (∀ d : ℕ, 0 < d → d • Line.cl (IntrinsicNormal.normal ha bs by') ≠ 0) →
    ∀ m : ℕ, 0 < m → ∀ F : HolBundle.Object B 1, HasFlatStructure F →
    Isomorphic (F.data.pullObject (ResidueStalks.immersion ha).regular)
      (Line.power (normalLine ha bs by') m) →
    FlatNear a (Line.dual (idealLine ha bs by')).sheaf

theorem extending_of_nontorsion (ext : NonTorsionExtensionAssertion) : ExtendingPowerAssertion := by
  intro Z Y _ _ _ _ _ B A a q ha bs by' g hk flat N t hN tr hz hinf m hm F hF h
  by_cases nt : ∀ d : ℕ, 0 < d → d • Line.cl (IntrinsicNormal.normal ha bs by') ≠ 0
  · exact ext ha bs by' g hk flat hN tr hz hinf nt m hm F hF h
  push Not at nt
  obtain ⟨d,hd,ht⟩ := nt
  exact hypersurface_finite_order ha by' flat hN tr hz hinf d hd ht

theorem hypersurface_of_nontorsion_extension (ext : NonTorsionExtensionAssertion) :
    HypersurfaceAssertion :=
  hypersurface_of_extending (extending_of_nontorsion ext)

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ConnectedSpace Y] {q : ℕ} {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (q+1+(r+1))}

theorem linearization_of_nontorsion_extension
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s) (gx : Fundamental.Metric bx) (hk : gx.Kahler)
    (ht : ∀ p, i.val.base p ∈ T) (ext : NonTorsionExtensionAssertion) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V :=
  proposition_3_1_complete by' tr hi hM flat hinf hz gx hk ht (hypersurface_of_nontorsion_extension ext)

end
end KT3.CI
#print axioms KT3.CI.extending_of_nontorsion
#print axioms KT3.CI.hypersurface_of_nontorsion_extension
#print axioms KT3.CI.linearization_of_nontorsion_extension
