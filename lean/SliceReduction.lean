import SliceCompact
import SliceSolutions
import SliceLocusProductsHolomorphic

/-! # Simultaneous restriction of the fixed formal system on the compact slices -/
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


namespace Selection

variable [T2Space Y] {T : Opens X} (S : Selection D (q+1) T)
    (h : IsTransverse i bx D.s)
    (H' : IsSubmanifold AX (branch i D.s v))

/-- The same family F is used in every direction, and the orders may
have different neighborhoods. -/
abbrev Restricted (F : Coefficients S.base (Fin (r+1))) : Prop :=
  S.OnSlice (Z := TopCat.of (branch i D.s v)) (B := H'.atlas)
    (sliceLift H' i (h.mem_branch v)) H'.inclusionMap (fun _ => rfl) v F

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem restricted [CompactSpace Y] (hi : ClosedEmbedding.Presentation i)
    (hz : NoOtherZeros i D.s) (nt : NonTorsion i D.inv)
    {F : Coefficients S.base (Fin (r+1))} (hf : S.main.Equations F) (hs : S.Solutions F) :
    S.Restricted v h H' F :=
  S.onSlice (Z := TopCat.of (branch i D.s v)) (B := H'.atlas)
    (sliceLift H' i (h.mem_branch v)) H'.inclusionMap (fun _ => rfl) v hz nt
    (S.main.formal_of_equations hi hf) hs (fun z => branch_subset i D.s v z.property)
    Subtype.val_injective

end Selection

variable {T : Opens X}

/-- Quantifier order of the first part of the reduction: choose products
in X, fix the unique inverse, then vary the compact hypersurface ambient. -/
theorem directional_reduction (hi : ClosedEmbedding.Presentation i)
    (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (nt : NonTorsion i hM) (hinf : InfiniteType i s)
    (gx : Fundamental.Metric bx) (hk : gx.Kahler) (ht : ∀ p, i.val.base p ∈ T) :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    ∃ (S : Selection (LineAtlas.ofFlat hi hM s flat) (q+1) T)
      (F : Coefficients S.base (Fin (r+1))),
      S.main.Equations F ∧ (∀ G, S.main.Equations G → G = F) ∧ S.Solutions F ∧
      ∃ Ω : Set (H r), IsOpen Ω ∧ Ω.Nonempty ∧ Dense Ω ∧ ∀ v ∈ Ω,
        Regular bx s v ∧ IsCompact (branch i s v) ∧ IsConnected (branch i s v) ∧
        ∃ (H' : IsSubmanifold AX (branch i s v)) (bs : H'.atlas.Pure (q+1+1)),
          (sliceMetric H' bs gx).Kahler ∧
          Hypersurface (Z := TopCat.of (branch i s v)) (B := H'.atlas) (i := i)
            (sliceLift H' i (tr.mem_branch v)) H'.inclusionMap bs by' s hM ∧
          InfiniteType (X := TopCat.of (branch i s v)) (AX := H'.atlas)
            (sliceLift H' i (tr.mem_branch v))
            (pullFirst (Z := TopCat.of (branch i s v)) (B := H'.atlas) H'.inclusionMap s) ∧
          S.Restricted v tr H' F := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  obtain ⟨S,_,_,sol⟩ := lemma_2_4_ambient hi bx by' hM s flat tr ht
  obtain ⟨⟨F,hf,hu⟩,rest⟩ := sol nt hinf
  obtain ⟨hs,_⟩ := rest F hf
  obtain ⟨Ω,ho,hn,hd,hr⟩ := compact_slices by' tr hi hM hz gx hk
  refine ⟨S,F,hf,hu,hs,Ω,ho,hn,hd,?_⟩
  intro v hv
  obtain ⟨hr',_,hc,hy,H',bs,hk',hh⟩ := hr v hv
  exact ⟨hr',hc,hy,H',bs,hk',hh,hinf.along (Z := TopCat.of (branch i s v))
    (B := H'.atlas) _ H'.inclusionMap (fun _ => rfl),S.restricted v tr H' hi hz nt hf hs⟩

end
end KT3.CI
#print axioms KT3.CI.Selection.restricted
#print axioms KT3.CI.directional_reduction
