import SemiFromFlat

/-! # Section 5. Semipositivity of the line of a complete intersection -/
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

open AnalyticGeometry Semi
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ConnectedSpace Y] {q : ℕ} {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (q+1+(r+1))}

/-- For any presentation of the given invertible sheaf, the same metric
is semipositive on the ambient manifold and flat near the common zero set. -/
theorem semipositive_in
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s) (gx : Fundamental.Metric bx) (hk : gx.Kahler)
    (L : HolBundle.Object AX 1) (e : M ≅ L.sheaf) :
    ∃ h : L.data.Metric, Nonnegative bx L h ∧ FlatBy bx i L h := by
  have near := (flatNear_iff i hM).mpr (main_linearization by' tr hi hM hz flat hinf gx hk)
  exact from_flat bx hi tr hz hM near L e

/-- Corollary in Section 5, with the same inputs as main_linearization. -/
theorem main_semipositive
    (by' : A.Pure (q+1)) (tr : IsTransverse i bx s)
    (hi : ClosedEmbedding.Presentation i) (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType i s) (gx : Fundamental.Metric bx) (hk : gx.Kahler) :
    ∃ L : HolBundle.Object AX 1, Nonempty (M ≅ L.sheaf) ∧
      ∃ h : L.data.Metric, Nonnegative bx L h ∧ FlatBy bx i L h := by
  let L := Gluing.ofModule (A := AX) hM
  let e : M ≅ L.sheaf := Gluing.sectionIso (A := AX) hM
  exact ⟨L,⟨e⟩,semipositive_in by' tr hi hM hz flat hinf gx hk L e⟩

end
end KT3.CI
#print axioms KT3.CI.semipositive_in
#print axioms KT3.CI.main_semipositive
