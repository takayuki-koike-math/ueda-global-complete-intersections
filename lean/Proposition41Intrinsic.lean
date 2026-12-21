import Coordinates23
import FlatIdealConormal
import Proposition41Geometric

/-! # Proposition 4.1 with the local data chosen from the geometric hypotheses -/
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


open KT3.LocalChoice

/- For each selection the metric projection supplies all the lifts, and the
same choices of coordinates work for every positive bound on the radius. -/
include hx in
theorem estimate_on_selection [T2Space Y] [CompactSpace Y]
    (noExt : Nonextension hi bx by') {T : Opens X} (D : Selection i (q+1) T)
    (ht : iSup D.W ≤ tubeDomain hi gx by') :
    D.product.Supplies D.cover ∧ ∀ ρ₀ : ℝ, 0 < ρ₀ → BundleEstimate D.product D.cover ρ₀ := by
  refine ⟨D.product.supplies_of_tube D.cover hi gx by' D.hasProducts D.convex D.inhabited ht,?_⟩
  intro ρ₀ h₀
  exact proposition_4_1_bundles by' hi gx hx D.product D.convex D.inhabited
    (V := D.V) D.full D.extension D.cover D.unitFrames noExt h₀

/- A prescribed open neighborhood may be arbitrarily small. The chosen
closed products stay in it and in the metric tube. -/
include hx in
theorem proposition_4_1_within (hf : HasFlatStructure (normalLine hi bx by'))
    (noExt : Nonextension hi bx by') (S : Opens X) (hS : ∀ y, i.val.base y ∈ S) :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    letI : CompactSpace Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).compactSpace
    ∃ D : Selection i (q+1) (S ⊓ tubeDomain hi gx by'),
      (∀ j, closure (D.W j : Set X) ⊆ (S : Set X)) ∧
      D.product.Supplies D.cover ∧
      ∃ R : ℝ, 0 < R ∧ R < D.R ∧ D.product.OverlapDiscs D.V R ∧
        ∀ ρ₀ : ℝ, 0 < ρ₀ → BundleEstimate D.product D.cover ρ₀ := by
  have closed : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := closed.toIsEmbedding.t2Space
  let : CompactSpace Y := closed.compactSpace
  have h := fun y => (show i.val.base y ∈ S ⊓ tubeDomain hi gx by' from
    ⟨hS y,mem_tubeDomain hi gx by' y⟩)
  obtain ⟨D⟩ := LocalChoice.select hi bx by' hf h
  obtain ⟨sup,est⟩ := estimate_on_selection by' hi gx hx noExt D (D.inside.trans inf_le_right)
  obtain ⟨R,_,hR,hle,hd,_⟩ := D.radii
  exact ⟨D,fun j _ hy => ((D.localData j).box.sub (D.closure_inside j hy)).2.1,
    sup,R,hR,hle,hd,est⟩

/- No atlas patches, cocycles, retractions, local equations, radii or
extension data are arguments of this theorem. D.R denotes the product
radius ρ_* of the paper. R is the smaller mixed-overlap radius. -/
include hx in
theorem proposition_4_1_intrinsic (hf : HasFlatStructure (normalLine hi bx by'))
    (noExt : Nonextension hi bx by') :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    letI : CompactSpace Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).compactSpace
    ∃ D : Selection i (q+1) (tubeDomain hi gx by'),
      D.AmbientEquations ∧ D.product.Supplies D.cover ∧
      ∃ R ρ₀ : ℝ, 0 < R ∧ R < D.R ∧ D.product.OverlapDiscs D.V R ∧
        0 < ρ₀ ∧ ρ₀ < min R ((1/2 : ℝ)*R) ∧ BundleEstimate D.product D.cover ρ₀ := by
  have closed : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := closed.toIsEmbedding.t2Space
  let : CompactSpace Y := closed.compactSpace
  obtain ⟨D,heq,_,_,_,_,R,ρ₀,hR,hle,hd,h₀,hs⟩ := coordinates_2_3 hi by' gx hf
  obtain ⟨sup,est⟩ := estimate_on_selection by' hi gx hx noExt D D.inside
  exact ⟨D,heq,sup,R,ρ₀,hR,hle,hd,h₀,hs,est ρ₀ h₀⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.estimate_on_selection
#print axioms KT3.LaurentFamily.proposition_4_1_within
#print axioms KT3.LaurentFamily.proposition_4_1_intrinsic
