import EstimateNormal
import ProductPoleSections
import FlatExtensionInside

/-! # Proposition 4.1 for flat holomorphic lines and sections of the pole sheaf -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} (by' : A.Pure (q+1)) {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)

open SerreRestriction NormalCover Laurent Leading
open Transverse
open AnalyticGeometry.Potentials.FlatLines HolBundle ANNS.ChapterIII.ComplexTangent
open StepTwo
set_option synthInstance.maxSize 65536


def BundleEstimate (P : ProductCover i U (q+1)) (cov : iSup U = ⊤) (ρ₀ : ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧
    ∀ (L : HolBundle.Object A 1), HasFlatStructure L →
    ∀ (hn : ¬ Isomorphic L (Line.trivial A)) (D : P.UnitLift cov L)
      (ν : ℕ) (hν : 0 < ν) (s : D.Sections ν) (h : D.Matches ν s),
      let F := D.framed hn ν hν s h
      Supremum.Estimate C F.datum.constantNorm (F.datum.principalNorm ρ)

variable [Fintype J]

/- For a fixed cover, all extensions, frames and pole orders use the same constants. -/
include hx in
theorem proposition_4_1_bundles
    (P : ProductCover i U (q+1))
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y)))
    (hne : ∀ j, (U j : Set Y).Nonempty)
    {V : J → Set Y} (full : ∀ p, ∃ j, p ∈ V j) (E : P.Extension V)
    (cov : iSup U = ⊤) (hp : P.UnitFrames)
    (noExt : Nonextension hi bx by')
    {ρ₀ : ℝ} (h₀ : 0 < ρ₀) :
    BundleEstimate P cov ρ₀ := by
  obtain ⟨C,ρ,hC,hρ,hle,h⟩ := estimate_normal by' hi gx hx P hc hne full E cov hp noExt h₀
  exact ⟨C,ρ,hC,hρ,hle,fun _ _ hn D ν hν s hs => h (D.framed hn ν hν s hs)⟩

/- A continuous retraction on the fixed union supplies all the extensions and frames. -/
include hx in
theorem proposition_4_1_retract
    (P : ProductCover i U (q+1))
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y)))
    (hne : ∀ j, (U j : Set Y).Nonempty)
    {V : J → Set Y} (full : ∀ p, ∃ j, p ∈ V j) (E : P.Extension V)
    (cov : iSup U = ⊤) (hp : P.UnitFrames)
    (noExt : Nonextension hi bx by')
    {R : ℝ} (hP : P.HasProducts R) (r : X → Y)
    (hr : ContinuousOn r (↑(iSup P.W) : Set X)) (hid : ∀ p, r (i.val.base p) = p)
    {ρ₀ : ℝ} (h₀ : 0 < ρ₀) :
    P.Supplies cov ∧ BundleEstimate P cov ρ₀ :=
  ⟨P.supplies_of_retraction cov hP hc hne r hr hid,
    proposition_4_1_bundles by' hi gx hx P hc hne full E cov hp noExt h₀⟩

/- Without choosing any retraction, reduce the transverse radius once before
choosing the coefficient line. The base coordinates and inner cover are unchanged. -/
include hx in
theorem proposition_4_1_tube
    (P : ProductCover i U (q+1))
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y)))
    (hne : ∀ j, (U j : Set Y).Nonempty)
    {V : J → Set Y} (full : ∀ p, ∃ j, p ∈ V j) (E : P.Extension V)
    (cov : iSup U = ⊤) (hp : P.UnitFrames)
    (noExt : Nonextension hi bx by')
    {R : ℝ} (hR : 0 < R) (hP : P.HasProducts R)
    {ρ₀ : ℝ} (h₀ : 0 < ρ₀) :
    ∃ (r : ℝ) (hr : 0 < r), r ≤ R ∧ (P.narrow hr).HasProducts r ∧
      (P.narrow hr).Supplies cov ∧ BundleEstimate (P.narrow hr) cov ρ₀ := by
  let : CompactSpace Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
    from hi.closed).compactSpace
  obtain ⟨r,hr,hle,hprod,hpar,ht,⟨E'⟩⟩ :=
    P.narrow_inside hi gx by' E hR hP cov (P.parallel_of_unit hp)
  have hu : (P.narrow hr).UnitFrames := fun j k p hj hk => (hpar j k).2 ⟨p,hj,hk⟩
  exact ⟨r,hr,hle,hprod,(P.narrow hr).supplies_of_tube cov hi gx by' hprod hc hne ht,
    proposition_4_1_bundles by' hi gx hx (P.narrow hr) hc hne full E' cov hu noExt h₀⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.proposition_4_1_bundles
#print axioms KT3.LaurentFamily.proposition_4_1_retract
#print axioms KT3.LaurentFamily.proposition_4_1_tube
