import CLPTOverlap
import CLPTMatched
import CLPTMonoDivisor

/-! # The finite principal part on a hypersurface and its global lift -/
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
set_option maxHeartbeats 900000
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

open KT3.IdealSequence KT3.SerreRestriction.StepTwo
open KT3.ResidueStalks.VolumeFrame (shrink)
namespace CLPT
variable {P : ProductCover i U n} {N : Edges U Torus} {u : J → X → ℂ} {d : ℕ}

open LaurentFamily
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] {q : ℕ}

/-- Select one finite system. The cohomology group here is on the
compact ambient manifold, with a twist of the actual vanishing ideal. -/
theorem of_vanishing (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1))
    (by' : A.Pure (q+1)) (P : ProductCover i U (q+1))
    (cov : iSup U = ⊤) (cl : Cech.Closed N) (hinf : P.InfiniteIdealType N)
    (m : ℕ) (hm : 0 < m) (z : Cech.Class X Torus)
    (hc : pullUnit i z = -(m • Cech.classOf cov N cl))
    (hz : Subsingleton (Serre.Group AX (K (FlatPicard.realize AX z).sheaf (sheaf i)) 1)) :
    FlatNear i (Line.dual (idealLine hi bx by')).sheaf := by
  have hv : ∀ p : Y, ∃ j, p ∈ U j :=
    fun p => Opens.mem_iSup.mp (show p ∈ iSup U by rw [cov]; trivial)
  choose j hj using hv
  obtain ⟨W,e,hw,_,he⟩ := matched P hi cov N cl m z hc j hj
  obtain ⟨u,hu⟩ := P.type_system ((P.infinite_type_iff_ideal N).mpr hinf) m
  let D (p : Y) := Classical.choice (window hu (hj p) (e p) (hw p))
  let hI := (rank_one hi bx by').finite
  refine divisor_of_jets hi bx by' (FlatPicard.realize_flat AX z) hm hz
    (fun p => (D p).W) (fun p => (D p).base) (fun p => (D p).ideal)
    (fun p => (D p).sectionVal hI m) (fun p => (D p).center)
    (fun p => (D p).nonzero hI m) ?_
  intro c p r y hp hr
  exact (D p).overlap (D r) hI hi hu hp hr (he p r y ((D p).left hp) ((D r).left hr))

end CLPT
end
end KT3.CI
#print axioms KT3.CI.CLPT.of_vanishing
