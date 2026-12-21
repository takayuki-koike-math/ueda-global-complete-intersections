import Section3Slices
import LinearScalarFlat
import LinearFrameRestriction

/-! # The hypersurface assertion implies convergence in all normal directions -/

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

open Descent Descent.Frame AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open KT3.IdealSequence KT3.LaurentFamily JetEquations

/-- The hypersurface corollary used in Proposition 3.1. The normal bundle
is the quotient by the tangent map. A transverse defining section records
infinite type, while the conclusion concerns the intrinsic divisor line. -/
def HypersurfaceAssertion : Prop :=
  ∀ {Z Y : TopCat.{0}} [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
    [ConnectedSpace Z] [ConnectedSpace Y] {B : Atlas Z} {A : Atlas Y}
    {a : A.object ⟶ B.object} {q : ℕ} (ha : ClosedEmbedding.Presentation a)
    (bs : B.Pure (q+1+1)) (by' : A.Pure (q+1)) (g : Fundamental.Metric bs),
    g.Kahler →
    SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal ha bs by').sheaf 1 →
    ∀ {N : Modules.Mod B.object.space.toRingedSpace} {t : Fin 1 → Frame.sec N ⊤},
    Modules.Invertible N → IsTransverse a bs t → NoOtherZeros a t → InfiniteType a t →
    FlatNear a (Line.dual (idealLine ha bs by')).sheaf

variable {Z : TopCat.{0}} {B : Atlas Z} {a : A.object ⟶ B.object}
    {b : B.object ⟶ AX.object} {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤} {q : ℕ} {by' : A.Pure (q+1)}
    {hM : Modules.Invertible M}

/-- Apply the corollary on the compact component, transporting flatness
along the two line isomorphisms in opposite directions. -/
theorem Hypersurface.flatNear [T2Space Z] [SecondCountableTopology Z] [CompactSpace Z]
    [ConnectedSpace Z] [ConnectedSpace Y] {bs : B.Pure (q+1+1)}
    (hs : Hypersurface (i := i) a b bs by' s hM)
    (g : Fundamental.Metric bs) (hk : g.Kahler)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (hinf : InfiniteType a (pullFirst b s)) (hyp : HypersurfaceAssertion) :
    FlatNear a (FlatIdeal.pull b M) := by
  obtain ⟨_,tr,hz,⟨ha,hd,hn⟩,_⟩ := hs
  have hm := FramePullback.invertible (ringed b) hM
  have hnormal : SpaceBundle.Flat.definition_2_123 A.object
      (IntrinsicNormal.normal ha bs by').sheaf 1 := by
    have hr := FramePullback.invertible (ringed i) hM
    have hn' := (IntrinsicNormal.normal ha bs by').rank
    rw [← sheaf_image_iff (R := A.object) hn', (class_eq_iff hn' hr).mpr hn,
      sheaf_image_iff (R := A.object) hr]
    exact flat
  exact (FlatNear.iso a (Line.dual (idealLine ha bs by')).rank hm hd).mp
    (hyp ha bs by' g hk hnormal hm tr hz hinf)

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace Y]
    {bx : AX.Pure (q+1+(r+1))} (by' : A.Pure (q+1))
    (tr : IsTransverse i bx s) {T : Opens X}

include by' tr in
/-- In the non-torsion case the hypersurface corollary gives a common
positive radius for both series on all the inner charts. -/
theorem hypersurface_convergence (hi : ClosedEmbedding.Presentation i)
    (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (nt : NonTorsion i hM) (hinf : InfiniteType i s)
    (gx : Fundamental.Metric bx) (hk : gx.Kahler) (ht : ∀ p, i.val.base p ∈ T)
    (hyp : HypersurfaceAssertion) :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    ∃ (S : Selection (LineAtlas.ofFlat hi hM s flat) (q+1) T)
      (F : Coefficients S.base (Fin (r+1))),
      S.main.Equations F ∧ (∀ G, S.main.Equations G → G = F) ∧ S.Solutions F ∧
      S.Converges F := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  obtain ⟨S,F,hf,hu,hs,Ω,_,_,_,hv,hc⟩ :=
    section_3_slices by' tr hi hM hz flat nt hinf gx hk ht
  refine ⟨S,F,hf,hu,hs,hc ?_⟩
  intro v h
  obtain ⟨_,hcompact,hconnected,H',bs,hslice,hh,hty,_⟩ := hv v h
  let : CompactSpace (branch i s v) := isCompact_iff_compactSpace.mp hcompact
  let : ConnectedSpace (branch i s v) := isConnected_iff_connectedSpace.mp hconnected
  exact ⟨H',S.input_on_slice v tr H' hi nt
    (hh.flatNear (sliceMetric H' bs gx) hslice flat hty hyp)⟩

end
end KT3.CI
#print axioms KT3.CI.Hypersurface.flatNear
#print axioms KT3.CI.hypersurface_convergence
