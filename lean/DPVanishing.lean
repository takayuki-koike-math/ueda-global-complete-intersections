import DPVanishingStep
import Lemma24CompleteIntersection

/-! # §5. From the vanishing of negative powers to infinite type -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet KT3.JetEquations KT3.FlatPicard
namespace KT3.CI.DP
noncomputable section
variable {Y : TopCat.{0}} {A : Atlas Y} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {N : Edges U Torus} {j k l : J} {p : Y} {m d : ℕ}


theorem initial (D : HolomorphicCoordinates A N ι) :
    ∃ u, OfType A D.coordinates 0 u := by
  let u : System J ι Y := fun _ _ z => z
  have ht (j : J) : Tangent A (U j) (u j) := fun _ _ =>
    ⟨analyticAt_snd,rfl,hasFDerivAt_id (𝕜 := ℂ) 0⟩
  refine ⟨u,ht,?_⟩
  intro j k p hj hk
  apply (near_iff D hj hk).mp
  have h₁ := tangent_transport (i := j) D (ht k) le_rfl
  have h₂ := (ht j).mono (show U j ⊓ U k ≤ U j from inf_le_left)
  exact close_near h₁ h₂ (fun _ hy => coeff_close h₁ h₂ hy (fun _ h =>
    (Nat.not_lt_zero _ h).elim)) ⟨hj,hk⟩

theorem infinite_jets {D : HolomorphicCoordinates A N ι}
    (L : HolBundle.Object A 1) (cov : iSup U = ⊤) (hc : Coherent D)
    (hL : sheafI A.object (Cech.classOf cov N hc.closed) = Line.cl L)
    (hz : ∀ d : ℕ, 0 < d → Subsingleton (Serre.Group A (Line.power (Line.dual L) d).sheaf 1)) :
    VectorJet.Infinite A D.coordinates := by
  intro m
  induction m with
  | zero => exact initial D
  | succ m ih =>
    obtain ⟨u,hu⟩ := ih
    exact advance L cov hc hL (hz (m+1) (Nat.succ_pos m)) hu

open Descent Descent.Frame
variable {X : TopCat.{0}} {AX : Atlas X} {i : A.object ⟶ AX.object}
    {n r : ℕ} [NeZero r] {M : Modules.Mod AX.object.space.toRingedSpace}

theorem infinite_on_cover {B : LineAtlas i r} (P : Cover B n U)
    (hi : ClosedEmbedding.Presentation i) (cov : iSup U = ⊤)
    (L : HolBundle.Object A 1)
    (hL : Line.cl L = Intersection.restrictLine i (lineClass B.M B.inv))
    (hz : ∀ d : ℕ, 0 < d → Subsingleton (Serre.Group A (Line.power (Line.dual L) d).sheaf 1)) :
    InfiniteType i B.s := by
  have hh := infinite_jets L cov (P.coherent cov) ((B.cls P.g P.sub cov).trans hL.symm) hz
  have ha := (P.ambient_infinite_iff hi).mpr ((ideal_infinite_iff P.changes.hol).mpr hh)
  intro m hm
  obtain ⟨u,hu⟩ := ha m hm
  exact P.hasType cov hu

variable [CompactSpace X] [T2Space X]

/-- The chosen frames and product neighborhoods come from the transverse
sections. We require no jet data and no preliminary type hypothesis. -/
theorem infinite_of_vanishing (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (n+r)) (by' : A.Pure n) (hM : Modules.Invertible M)
    (s : Fin r → Frame.sec M ⊤)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (FlatIdeal.pull i M) 1)
    (tr : IsTransverse i bx s)
    (L : HolBundle.Object A 1)
    (hL : Line.cl L = Intersection.restrictLine i (lineClass M hM))
    (hz : ∀ d : ℕ, 0 < d → Subsingleton (Serre.Group A (Line.power (Line.dual L) d).sheaf 1)) :
    InfiniteType i s := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  obtain ⟨S⟩ := CI.coordinates_2_3 hi bx by' hM s flat tr (T := ⊤) (fun _ => trivial)
  exact infinite_on_cover S.atlas hi S.outer_cov L hL hz

end
end KT3.CI.DP
#print axioms KT3.CI.DP.initial
#print axioms KT3.CI.DP.infinite_jets
#print axioms KT3.CI.DP.infinite_on_cover
#print axioms KT3.CI.DP.infinite_of_vanishing
