import LinearProduct
import LinearDivisor
import LinearRankOne
import Section4InfiniteType

/-! # The nonextension case of the hypersurface corollary and its use in Section 3 -/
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
    [ConnectedSpace Y] {q : ℕ} {s : Fin 1 → Frame.sec M ⊤} {bx : AX.Pure (q+1+1)}

/-- No prescribed cover or compatible system of jets is required as input. -/
theorem hypersurface_nonextension (hi : ClosedEmbedding.Presentation i)
    (by' : A.Pure (q+1)) (gx : Fundamental.Metric bx) (hk : gx.Kahler)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal hi bx by').sheaf 1)
    (hM : Modules.Invertible M) (tr : IsTransverse i bx s) (hz : NoOtherZeros i s)
    (hinf : InfiniteType i s) (noExt : Nonextension hi bx by') :
    FlatNear i (Line.dual (idealLine hi bx by')).sheaf := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  obtain ⟨D,N,_,hn,C,ρ,r,_,_,_,_,_,solve⟩ :=
    section_4_from_infinite_type by' hi gx hk flat noExt
  obtain ⟨f,⟨_,_,_,hdef,_⟩,_⟩ := solve (product_infinite_type D hn hi by' hM tr hz hinf)
  exact divisor_of_defining hi bx by' hdef

/-- The remaining hypersurface input in the outline of Section 4.
A positive tensor power of the geometric normal line extends as a flat line. -/
def ExtendingPowerAssertion : Prop :=
  ∀ {Z Y : TopCat.{0}} [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
    [ConnectedSpace Z] [ConnectedSpace Y] {B : Atlas Z} {A : Atlas Y}
    {a : A.object ⟶ B.object} {q : ℕ} (ha : ClosedEmbedding.Presentation a)
    (bs : B.Pure (q+1+1)) (by' : A.Pure (q+1)) (g : Fundamental.Metric bs),
    g.Kahler →
    SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal ha bs by').sheaf 1 →
    ∀ {N : Modules.Mod B.object.space.toRingedSpace} {t : Fin 1 → Frame.sec N ⊤},
    Modules.Invertible N → IsTransverse a bs t → NoOtherZeros a t → InfiniteType a t →
    ∀ m : ℕ, 0 < m → ∀ F : HolBundle.Object B 1, HasFlatStructure F →
    Isomorphic (F.data.pullObject (ResidueStalks.immersion ha).regular)
      (Line.power (normalLine ha bs by') m) →
    FlatNear a (Line.dual (idealLine ha bs by')).sheaf

theorem hypersurface_of_extending (ext : ExtendingPowerAssertion) : HypersurfaceAssertion := by
  intro Z Y _ _ _ _ _ B A a q ha bs by' g hk flat N t hN tr hz hinf
  by_cases h : Nonextension ha bs by'
  · exact hypersurface_nonextension ha by' g hk flat hN tr hz hinf h
  unfold Nonextension FlatPicard.NoExtension at h
  push Not at h
  obtain ⟨m,hm,F,hf,he⟩ := h
  exact ext ha bs by' g hk flat hN tr hz hinf m hm F hf he

end
end KT3.CI
#print axioms KT3.CI.hypersurface_nonextension
#print axioms KT3.CI.hypersurface_of_extending
