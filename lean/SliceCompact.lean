import SliceNormal
import SliceAtlasMetric
import SliceLocusDirections

/-! # The compact slices of Section 3 and inheritance of infinite type -/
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


open Descent Descent.Frame
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
open AnalyticGeometry.Cartier.Pullback Opposite
variable {Z : TopCat.{0}} {B : Atlas Z} {a : A.object ⟶ B.object}
    {b : B.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤}
    {W W' : Opens X} {z : Z}

open AnalyticGeometry JetEquations
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace Y]
    {q : ℕ} {bx : AX.Pure (q+1+(r+1))} (by' : A.Pure (q+1))
    (tr : IsTransverse i bx s) (v : H r)


/-- The hypersurface data include the actual pullback of the first section.
All pullbacks use the factorization of the given closed embedding. -/
def Hypersurface [T2Space Z] [SecondCountableTopology Z]
    (a : A.object ⟶ B.object) (b : B.object ⟶ AX.object) (bs : B.Pure (q+1+1))
    (by' : A.Pure (q+1)) (s : Fin (r+1) → Frame.sec M ⊤) (hM : Modules.Invertible M) : Prop :=
  a ≫ b = i ∧ IsTransverse a bs (pullFirst b s) ∧ NoOtherZeros a (pullFirst b s) ∧
  (∃ ha : ClosedEmbedding.Presentation a, LinesOn (i := i) a b ha bs by' M) ∧
  (SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1 ↔
    SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull a (FlatIdeal.pull b M)) 1) ∧
  (NonTorsion i hM → NonTorsion a (FramePullback.invertible (ringed b) hM)) ∧
  (∀ l, HasType i s l → HasType a (pullFirst b s) l) ∧
  (InfiniteType i s → InfiniteType a (pullFirst b s))

omit [CompactSpace X] in
theorem on_component (hi : ClosedEmbedding.Presentation i)
    (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (H' : IsSubmanifold AX (branch i s v)) (bs : H'.atlas.Pure (q+1+1)) :
    Hypersurface (Z := TopCat.of (branch i s v)) (B := H'.atlas) (i := i)
      (sliceLift H' i (tr.mem_branch v)) H'.inclusionMap bs by' s hM := by
  let a := sliceLift H' i (tr.mem_branch v)
  let b := H'.inclusionMap
  have he : a ≫ b = i := sliceLift_comp H' i (tr.mem_branch v)
  have ha := sliceLift_presentation H' i (tr.mem_branch v) hi
  have hs := tr.on_branch v H' bs
  have h0 := pullFirst_zero (Z := TopCat.of (branch i s v)) (B := H'.atlas)
    (a := a) (b := b) hM hz v (fun z => branch_subset i s v z.property)
    Subtype.val_injective (fun _ => rfl)
  refine ⟨he,hs,h0,⟨ha,?_⟩,?_,?_,?_,?_⟩
  · exact lines_on (Z := TopCat.of (branch i s v)) (B := H'.atlas)
      ha bs by' hM he hs h0
  · exact (pull_flat_iff (Z := TopCat.of (branch i s v)) (B := H'.atlas) hM he).symm
  · exact fun nt => nt.along (Z := TopCat.of (branch i s v)) (B := H'.atlas) he
  · exact fun _ h => h.along (Z := TopCat.of (branch i s v)) (B := H'.atlas) a b (fun _ => rfl)
  · exact fun h => h.along (Z := TopCat.of (branch i s v)) (B := H'.atlas) a b (fun _ => rfl)

theorem compact_slices (hi : ClosedEmbedding.Presentation i)
    (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (gx : Fundamental.Metric bx) (hk : gx.Kahler) :
    ∃ Ω : Set (H r), IsOpen Ω ∧ Ω.Nonempty ∧ Dense Ω ∧ ∀ v ∈ Ω,
      Regular bx s v ∧ (∃ h : IsSubmanifold AX (locus s v), h.atlas.Pure (q+1+1)) ∧
      IsCompact (branch i s v) ∧ IsConnected (branch i s v) ∧
      ∃ (H' : IsSubmanifold AX (branch i s v)) (bs : H'.atlas.Pure (q+1+1)),
        (sliceMetric H' bs gx).Kahler ∧
        Hypersurface (Z := TopCat.of (branch i s v)) (B := H'.atlas) (i := i)
          (sliceLift H' i (tr.mem_branch v)) H'.inclusionMap bs by' s hM := by
  obtain ⟨Ω,ho,hn,hd,hr⟩ := regular_directions hM tr hz
  refine ⟨Ω,ho,hn,hd,?_⟩
  intro v hv
  have he : q+1+(r+1) = q+1+1+r := by omega
  obtain ⟨H',bs⟩ := branch_atlas i s v hM (hr v hv) he
  exact ⟨hr v hv,locus_atlas s v hM (hr v hv) he,compact_branch i s v hM,
    tr.connected_branch v,H',bs,sliceMetric_kahler H' bs gx hk,
    on_component by' tr v hi hM hz H' bs⟩

end
end KT3.CI
#print axioms KT3.CI.on_component
#print axioms KT3.CI.compact_slices
