import FlatExtensionRadius
import FlatExtensionTube
import NormalPicard

/-! # Uniform shrinking into the metric tube while fixing the conormal frames -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.IdealSequence KT3.Primitive KT3.ResidueStalks
open scoped Classical Topology
namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1200000

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n) {r R : ℝ} (hr : 0 < r)

theorem narrow_parallel (cov : iSup O = ⊤) (h : P.Parallel) : (P.narrow hr).Parallel := by
  obtain ⟨N,_,hn⟩ := P.exists_normalized cov h
  exact (P.narrow hr).parallel_of_normalized N (P.narrow_normalized hr hn)

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y] [Finite J]
    {q : ℕ} {bx : AX.Pure (q+1+1)} (P : ProductCover i O (q+1))
    (hi : ClosedEmbedding.Presentation i) (gx : Fundamental.Metric bx)
    (by' : A.Pure (q+1)) {V : J → Set Y} (E : P.Extension V)

include E in
theorem narrow_inside (hR : 0 < R) (hP : P.HasProducts R)
    (cov : iSup O = ⊤) (hp : P.Parallel) :
    ∃ (r : ℝ) (hr : 0 < r), r ≤ R ∧ (P.narrow hr).HasProducts r ∧
      (P.narrow hr).Parallel ∧ iSup (P.narrow hr).W ≤ tubeDomain hi gx by' ∧
      Nonempty ((P.narrow hr).Extension V) := by
  obtain ⟨ε,hε,hsub⟩ := P.common_radius E (tubeDomain hi gx by') (mem_tubeDomain hi gx by')
  have hm := lt_min hR hε
  exact ⟨min R ε,hm,min_le_left _ _,P.narrow_products hm hP (min_le_left _ _),
    P.narrow_parallel hm cov hp,hsub (min_le_right _ _),⟨P.narrow_extension hm E⟩⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.narrow_parallel
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.narrow_inside
