import CIRefine
import CIOverlapType
import JetVectorNeighborhood

/-! # The convergent inverse realizes the fixed system at every finite order -/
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


theorem transfer_inverse {ι : Type} [Fintype ι] [Nonempty ι] {V : J → Opens Y} {N : Edges V Torus}
    {B : Coordinates N ι} {b c u v : System J ι Y}
    (hv' : OfType A B m v) (ht : ∀ j, Tangent A (V j) (c j))
    (hb : ∀ j, Tangent A (V j) (b j))
    (hv'' : Inverse A V c v) (hu : Inverse A V b u)
    (he : ∀ j p, p ∈ V j → Near (b j) (c j) p m) : OfType A B m u := by
  refine OfType.transfer (v := u) hv' (fun j => (hu j).1) ?_
  intro j p hp
  have e (y : Y) (hy : y ∈ V j) : Close (v j y) (u j y) m := by
    have ht' : Tendsto (fun w : ι → ℂ => (y,w)) (𝓝 (0 : ι → ℂ)) (𝓝 (y,(0 : ι → ℂ))) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have ez := he j y hy
    unfold Near at ez
    have hcomp := ez.comp_tendsto ht'
    have ec : Close (b j y) (c j y) m := by
      unfold Close
      simpa only [Function.comp_def] using hcomp
    exact inverse_contact (j := j) (p := y) ht hb hv'' hu hy ec.symm
  exact close_near (hv'.tangent j) (hu j).1 e hp

namespace Cover
variable (P : Cover D n U) {V : J → Opens Y}
    (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y))
    {F : Coefficients U (Fin r)} {b u : System J (Fin r) Y}

theorem ofType_inverse [NeZero r] (hf : Formal A P.changes.coordinates F)
    (hb : ∀ j, Tangent A (V j) (b j)) (hu : Inverse A V b u)
    (he : ∀ j p, p ∈ V j → Near (b j) (truncated F m j) p m) :
    OfType A (P.shrink small).changes.coordinates m u := by
  let sub : ∀ j, V j ≤ U j := KT3.SerreRestriction.StepTwo.ProductCover.base_sub small
  obtain ⟨v,hv,hiv⟩ := hf.stage m
  have hv' : OfType A (P.shrink small).changes.coordinates m v := by
    refine ⟨fun j y hy => hv.tangent j y (sub j hy),?_⟩
    intro j k y hj hk
    refine (hv.glue j k y (sub j hj) (sub k hk)).congr' ?_ EventuallyEq.rfl
    filter_upwards with q
    rw [VectorJet.defect,VectorJet.defect,P.read (sub j hj) (sub k hk),
      (P.shrink small).read hj hk]
    rfl
  have hv'' : Inverse A V (truncated F m) v :=
    fun j => ⟨hv'.tangent j, fun y hy => (hiv j).2 _ (sub j hy)⟩
  have ht : ∀ j, Tangent A (V j) (truncated F m j) :=
    fun j y hy => trunc_tangent hf.hol m j y (sub j hy)
  exact transfer_inverse hv' ht hb hv'' hu he

end Cover

end
end KT3.CI
#print axioms KT3.CI.transfer_inverse
#print axioms KT3.CI.Cover.ofType_inverse
