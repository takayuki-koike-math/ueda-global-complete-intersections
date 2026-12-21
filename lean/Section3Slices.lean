import SliceConvergence

/-! # Section 3 through the common radius, conditional only at the scalar convergence step -/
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


variable {T : Opens X}

/-- One system on X, an open dense family of compact slices, and a
conditional implication on that same family. The one-variable inputs
may have different convergence radii. -/
theorem section_3_slices (hi : ClosedEmbedding.Presentation i)
    (hM : Modules.Invertible M) (hz : NoOtherZeros i s)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (nt : NonTorsion i hM) (hinf : InfiniteType i s)
    (gx : Fundamental.Metric bx) (hk : gx.Kahler) (ht : ∀ p, i.val.base p ∈ T) :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    ∃ (S : Selection (LineAtlas.ofFlat hi hM s flat) (q+1) T)
      (F : Coefficients S.base (Fin (r+1))),
      S.main.Equations F ∧ (∀ G, S.main.Equations G → G = F) ∧ S.Solutions F ∧
      ∃ Ω : Set (H r), IsOpen Ω ∧ Ω.Nonempty ∧ Dense Ω ∧
        (∀ v ∈ Ω, Regular bx s v ∧ IsCompact (branch i s v) ∧ IsConnected (branch i s v) ∧
          ∃ (H' : IsSubmanifold AX (branch i s v)) (bs : H'.atlas.Pure (q+1+1)),
            (sliceMetric H' bs gx).Kahler ∧
            Hypersurface (Z := TopCat.of (branch i s v)) (B := H'.atlas) (i := i)
              (sliceLift H' i (tr.mem_branch v)) H'.inclusionMap bs by' s hM ∧
            InfiniteType (X := TopCat.of (branch i s v)) (AX := H'.atlas)
              (sliceLift H' i (tr.mem_branch v))
              (pullFirst (Z := TopCat.of (branch i s v)) (B := H'.atlas) H'.inclusionMap s) ∧
            S.Restricted v tr H' F ∧
            ∀ G, (S.diskCover v tr H').Equations G ↔ G = scalarFamily F v) ∧
        ((∀ v ∈ Ω, ∃ H' : IsSubmanifold AX (branch i s v), S.ScalarInput v tr H') →
          S.Converges F) := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  obtain ⟨S,F,hf,hu,hs,Ω,ho,hn,hd,hv⟩ :=
    directional_reduction by' tr hi hM hz flat nt hinf gx hk ht
  refine ⟨S,F,hf,hu,hs,Ω,ho,hn,hd,?_,?_⟩
  · intro v h
    obtain ⟨hr,hc,hy,H',bs,hm,hh,hty,heq⟩ := hv v h
    exact ⟨hr,hc,hy,H',bs,hm,hh,hty,heq,S.disk_identification v tr H' hi nt hf heq⟩
  · intro ha
    apply S.convergence_on_slices tr hi nt hf ho hn
    intro v h
    obtain ⟨H',hg⟩ := ha v h
    exact ⟨H',S.restricted v tr H' hi hz nt hf hs,hg⟩

end
end KT3.CI
#print axioms KT3.CI.section_3_slices
