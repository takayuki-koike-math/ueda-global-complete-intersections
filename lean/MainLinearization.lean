import CLPTExtension

/-! # Unitary flatness near a smooth global complete intersection -/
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

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ConnectedSpace Y] {q : ℕ} {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (q+1+(r+1))}

/-- The neighborhood may be required to lie inside a given open neighborhood of Y. -/
theorem main_linearization_inside
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s) (gx : Fundamental.Metric bx) (hk : gx.Kahler)
    (ht : ∀ p, i.val.base p ∈ T) :
    ∃ V : Opens X, V ≤ T ∧ (∀ p, i.val.base p ∈ V) ∧ FlatOn M V :=
  linearization_of_nontorsion_extension by' tr hi hM hz flat hinf gx hk ht non_torsion_extension

/-- Main theorem. The dimensions of Y and the normal space are q+1 and r+1.
The holomorphic line bundle is an invertible module M. Each order in
InfiniteType can use its own cover. FlatOn uses the restricted module. -/
theorem main_linearization
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s) (gx : Fundamental.Metric bx) (hk : gx.Kahler) :
    ∃ V : Opens X, (∀ p, i.val.base p ∈ V) ∧ FlatOn M V := by
  obtain ⟨V,_,hv,h⟩ := main_linearization_inside (T := ⊤) by' tr hi hM hz flat hinf gx hk
    (fun _ => trivial)
  exact ⟨V,hv,h⟩

end
end KT3.CI
#print axioms KT3.CI.main_linearization_inside
#print axioms KT3.CI.main_linearization
